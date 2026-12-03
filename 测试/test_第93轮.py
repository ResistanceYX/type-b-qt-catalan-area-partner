import collections
import hashlib
import itertools
import json
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from typeb.transport import global_bijection_area_audit as audit

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/global-bijection-area-audit.json"
SHA256 = "6be31de72bac2a4d0c69046db1dfa68a2e089cdebe2ca6ab0fe830ce687303c9"
BYTES = 852750


def paths_independent(n):
    answer = []
    for letters in itertools.product("NE", repeat=2 * n):
        word = "".join(letters)
        height = 0
        legal = True
        for step in word:
            height += 1 if step == "N" else -1
            if height < 0:
                legal = False
                break
        if legal:
            answer.append(word)
    return answer


def cells_independent(word):
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            cells.update((i, y) for i in range(x, capacity))
            y += 1
        else:
            x += 1
    return frozenset(cells)


def area_independent(word):
    return len(cells_independent(word))


def poset_independent(n):
    return frozenset(
        (i, j) for i in range(2 * n) for j in range(2 * n)
        if i < j and i + j <= 2 * n - 1
    )


def rowmotion_independent(cells, poset):
    below = {
        p: frozenset(q for q in poset if q[0] >= p[0] and q[1] <= p[1] and q != p)
        for p in poset
    }
    outside = poset - cells
    generators = {p for p in outside if not (below[p] & outside)}
    return frozenset(q for p in generators for q in below[p] | {p})


def promotion_independent(word):
    height = 0
    first_return = None
    for position, step in enumerate(word, 1):
        height += 1 if step == "N" else -1
        if height == 0:
            first_return = position // 2
            break
    core = list(word[1:])
    if first_return is None:
        return "".join(core) + "N"
    position = 2 * first_return - 1
    assert core[position - 1] == "E"
    core[position - 1] = "N"
    return "".join(core) + "E"


def closure_independent(word):
    return word + "".join("E" if x == "N" else "N" for x in reversed(word))


def e_before_independent(word):
    east = 0
    result = []
    for step in word:
        if step == "E":
            east += 1
        else:
            result.append(east)
    return result


def zeta_c_independent(word):
    vector = [i - east for i, east in enumerate(e_before_independent(word), 1)]
    output = []
    for i in range(len(vector), -1, -1):
        for value in vector:
            if value == -i - 1:
                output.append("E")
            elif value == -i:
                output.append("N")
        for value in reversed(vector):
            if value == i + 1:
                output.append("E")
            elif value == i:
                output.append("N")
    return "".join(output)


def zeta_b_independent(word):
    lam = e_before_independent(word)
    n = len(lam)
    if n % 4 in (0, 3):
        mu = [lam[i] - i - 1 for i in range(n)]
    else:
        mu = [lam[i] - i - 1 for i in range(n - 1)] + [n + 1 - lam[-1]]

    def plus(j, reverse=False):
        sequence = reversed(mu) if reverse else mu
        return "".join("N" if x == j else "E" if x == j + 1 else "" for x in sequence)

    def minus(j, reverse=False):
        sequence = reversed(mu) if reverse else mu
        return "".join("N" if x == -j else "E" if x == -j - 1 else "" for x in sequence)

    segments = []
    for j in range(2 * n, 0, -1):
        segments.extend([minus(j, True), plus(j)])
    segments.extend([minus(0, True), ("N" + plus(0))[:-1]])
    return "".join(segments)


def folded_half_independent(word, kind):
    zeta = zeta_b_independent if kind == "B" else zeta_c_independent
    return zeta(closure_independent(word))[:len(word)]


def joint_independent(paths, mapping):
    return collections.Counter(
        (area_independent(word), area_independent(mapping[word])) for word in paths
    )


class Round93Test(unittest.TestCase):
    def test_01_paths_area_and_marginal_negative_regression(self):
        for n in range(1, 6):
            independent = paths_independent(n)
            self.assertEqual(independent, audit.research.enumerate_paths(n))
            for word in independent:
                self.assertEqual(area_independent(word), audit.research.area(word))
        marginal = collections.Counter(area_independent(w) for w in paths_independent(2))
        gaussian = audit.research.central_gaussian_coefficients(2)
        self.assertEqual([marginal[i] for i in range(5)], [1, 2, 1, 1, 1])
        self.assertEqual(list(gaussian), [1, 1, 2, 1, 1])
        self.assertNotEqual([marginal[i] for i in range(5)], list(gaussian))

    def test_02_unique_endpoints_and_necessary_values(self):
        for n in range(1, 21):
            zero, full = "NE" * n, "N" * (2 * n)
            certificate = audit.endpoint_obstruction_certificate(n)
            self.assertEqual(certificate["necessary_partner_values"],
                             {"zero": n * n, "full": 0})
            self.assertEqual(certificate["necessary_bijection_images"],
                             {"zero": full, "full": zero})
            self.assertEqual(area_independent(zero), 0)
            self.assertEqual(area_independent(full), n * n)

    def test_03_promotion_all_powers_endpoint_obstruction(self):
        for n in range(1, 15):
            full = "N" * (2 * n)
            zero = "NE" * n
            current = full
            for _ in range(7):
                current = promotion_independent(current)
                self.assertEqual(current, full)
            self.assertEqual(promotion_independent(full), audit.pt.formula_promotion(full))
            promoted_zero = promotion_independent(zero)
            self.assertEqual(promoted_zero.count("N"), zero.count("N"))
            self.assertEqual(promoted_zero.count("E"), zero.count("E"))
            self.assertNotEqual((zero.count("N"), zero.count("E")),
                                (full.count("N"), full.count("E")))
            self.assertTrue(audit.endpoint_obstruction_certificate(n)
                            ["promotion"]["all_integer_powers_excluded"])

    def test_04_evacuation_full_path_fixed(self):
        for n in range(1, 21):
            full = "N" * (2 * n)
            self.assertEqual(audit.tr.evacuated_word(full), full)
            certificate = audit.endpoint_obstruction_certificate(n)
            self.assertTrue(certificate["evacuation"]["all_integer_powers_excluded"])

    def test_05_rowmotion_band_power_obstruction(self):
        for n in range(1, 5):
            paths = paths_independent(n)
            poset = poset_independent(n)
            lookup = {cells_independent(word): word for word in paths}
            zero, full = "NE" * n, "N" * (2 * n)
            current = {word: word for word in paths}
            compatible = []
            for exponent in range(2 * n):
                if exponent:
                    current = {
                        word: lookup[rowmotion_independent(cells_independent(current[word]), poset)]
                        for word in paths
                    }
                if current[zero] == full and current[full] == zero:
                    compatible.append(exponent)
            self.assertEqual(compatible, [1] if n == 1 else [])
        for n in range(2, 41):
            certificate = audit.endpoint_obstruction_certificate(n)["rowmotion"]
            self.assertEqual(certificate["zero_to_full_exponents_mod_order"], [2 * n - 1])
            self.assertEqual(certificate["full_image_area_at_forced_exponent"], n * n - 1)
            self.assertTrue(certificate["all_integer_powers_excluded"])

    def test_06_candidate_marginals_and_endpoint_census(self):
        records = audit.build_candidate_records(4)
        for order in records["orders"]:
            n = order["n"]
            expected_count = 2 * n + 4
            self.assertEqual(order["candidate_count"], expected_count)
            compatible = []
            for candidate in order["candidates"]:
                self.assertTrue(candidate["symmetric_area_partner_marginal"])
                terms = candidate["joint_terms"]
                marginal = collections.Counter()
                for area, partner, multiplicity in terms:
                    marginal[partner] += multiplicity
                self.assertEqual(dict(marginal), dict(candidate["area_marginal_terms"]))
                if candidate["endpoints"]["endpoint_compatible"]:
                    compatible.append(candidate["name"])
            self.assertEqual(compatible, ["rowmotion_power_1"] if n == 1 else [])

    def test_07_independent_second_order_joint_falsification(self):
        paths = paths_independent(2)
        target = collections.Counter({
            (0, 4): 1, (1, 1): 1, (1, 3): 1,
            (2, 2): 1, (3, 1): 1, (4, 0): 1,
        })
        promotion = {word: promotion_independent(word) for word in paths}
        inverse = {image: word for word, image in promotion.items()}
        self.assertNotEqual(joint_independent(paths, promotion), target)
        self.assertNotEqual(joint_independent(paths, inverse), target)
        poset = poset_independent(2)
        lookup = {cells_independent(word): word for word in paths}
        row = {
            word: lookup[rowmotion_independent(cells_independent(word), poset)]
            for word in paths
        }
        current = {word: word for word in paths}
        for exponent in range(4):
            if exponent:
                current = {word: row[current[word]] for word in paths}
            self.assertNotEqual(joint_independent(paths, current), target)

    def test_08_central_zeta_closed_form_independent(self):
        for n in range(1, 16):
            word = "N" * (2 * n - 1) + "E"
            expected = "NNEE" + "NE" * (2 * n - 2)
            for kind, zeta in (("B", zeta_b_independent), ("C", zeta_c_independent)):
                image = zeta(closure_independent(word))
                self.assertEqual(image, expected)
                if n >= 2:
                    self.assertNotEqual(image, closure_independent(image[:2 * n]))
                certificate = audit.central_zeta_closed_form(n, kind)
                self.assertEqual(certificate["zeta_image"], image)

    def test_09_uniform_folded_zeta_collisions_independent(self):
        for n in (2, 3, 4, 5, 8, 12):
            if n == 2:
                left, right, expected = "NNEE", "NENN", "NNEN"
            elif n == 3:
                left, right, expected = "NNNNEE", "NNNEEE", "NNENEN"
            else:
                left, right, expected = "N" * (2 * n), "NE" + "N" * (2 * n - 2), "NE" * n
            self.assertNotEqual(left, right)
            for kind in ("B", "C"):
                self.assertEqual(folded_half_independent(left, kind), expected)
                self.assertEqual(folded_half_independent(right, kind), expected)
                certificate = audit.folded_zeta_collision_certificate(n, kind)
                self.assertEqual(certificate["common_first_half"], expected)

    def test_10_folded_zeta_census_independent(self):
        expected_distinct = {1: 2, 2: 5, 3: 15, 4: 42, 5: 117}
        for n in range(1, 6):
            paths = paths_independent(n)
            for kind in ("B", "C"):
                images = [folded_half_independent(word, kind) for word in paths]
                self.assertEqual(len(set(images)), expected_distinct[n])
                self.assertTrue(set(images) <= set(paths))

    def test_11_construction_does_not_read_targets(self):
        with mock.patch.object(audit.research, "load_targets",
                               side_effect=AssertionError("target read during construction")):
            candidates = audit.build_candidate_records(2)
            folded = audit.build_folded_zeta_records(2, 5)
        self.assertFalse(candidates["construction_reads_target_coefficients"])
        self.assertFalse(folded["construction_reads_target_coefficients"])
        targets = {1: collections.Counter({(0, 1): 1, (1, 0): 1})}
        audited = audit.audit_against_targets(audit.build_candidate_records(1), targets)
        matches = [c["name"] for c in audited["orders"][0]["candidates"]
                   if c["target_audit"]["exact_match"]]
        self.assertEqual(matches, ["rowmotion_power_1"])

    def test_12_witness_hash_and_deterministic_verification(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        result = audit.verify_witness(WITNESS)
        self.assertEqual(result["candidate_count"], 50)
        self.assertEqual(result["sha256"], SHA256)

    def test_13_tamper_rejection_and_overwrite_protection(self):
        payload = json.loads(WITNESS.read_text())
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(WITNESS.read_bytes())
            with self.assertRaises(audit.VerificationError):
                audit.main(["--output", str(path), "--max-n", "1", "--formula-max-n", "2"])
            payload["summary"]["direct_area_pullback_subroute_closed"] = False
            path.write_text(json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n")
            with self.assertRaises(audit.VerificationError):
                audit.verify_witness(path)

    def test_14_input_validation_and_scope_flags(self):
        for n in (0, -1, 1.5, True):
            with self.assertRaises(audit.VerificationError):
                audit.endpoint_obstruction_certificate(n)
        with self.assertRaises(audit.VerificationError):
            audit.folded_zeta_collision_certificate(1, "C")
        with self.assertRaises(audit.VerificationError):
            audit.folded_zeta_image("NE", "A")
        payload = json.loads(WITNESS.read_text())
        self.assertFalse(payload["metadata"]["natural_area_partner_constructed"])
        self.assertFalse(payload["metadata"]["original_problem_solved"])
        self.assertFalse(payload["summary"]["all_bijections_or_conjugates_excluded"])
        self.assertFalse(payload["summary"]["all_nonarea_statistics_excluded"])


if __name__ == "__main__":
    unittest.main()
