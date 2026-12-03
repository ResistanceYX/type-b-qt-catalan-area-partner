import collections
import hashlib
import itertools
import json
import math
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from typeb.transport import astb_dihedral_record_audit as audit


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/astb-dihedral-record-audit.json"
SHA256 = "8dc31a731816e3e92b8a1654fb568040a397c2bebd532dfaebe68303e7c8ebca"
BYTES = 28470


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
    result = set()
    for step in word:
        if step == "N":
            result.update((i, y) for i in range(x, min(y, 2 * n - y)))
            y += 1
        else:
            x += 1
    return frozenset(result)


def area_independent(word):
    return len(cells_independent(word))


def closure_independent(word):
    return word + "".join("E" if step == "N" else "N" for step in reversed(word))


def type_a_cells_independent(word):
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            result.update((i, y) for i in range(x, y))
            y += 1
        else:
            x += 1
    return frozenset(result)


def lifted_antichain_independent(word):
    cells = type_a_cells_independent(closure_independent(word))
    return frozenset(
        (i + 1, j) for i, j in cells
        if not any(a <= i and j <= b and (a, b) != (i, j) for a, b in cells)
    )


def permutation_independent(word):
    excedances = {i: j + 1 for i, j in lifted_antichain_independent(word)}
    n = 2 * (len(word) // 2)
    positions = [i for i in range(1, n + 1) if i not in excedances]
    values = [i for i in range(1, n + 1) if i not in set(excedances.values())]
    data = dict(zip(positions, values)) | excedances
    return tuple(data[i] for i in range(1, n + 1))


def is_321_avoiding_independent(pi):
    return not any(
        pi[i] > pi[j] > pi[k]
        for i in range(len(pi)) for j in range(i + 1, len(pi))
        for k in range(j + 1, len(pi))
    )


def rsk_independent(pi):
    P, Q = [], []
    for label, incoming in enumerate(pi, 1):
        row = 0
        while True:
            if row == len(P):
                P.append([])
                Q.append([])
            choices = [j for j, value in enumerate(P[row]) if value > incoming]
            if not choices:
                P[row].append(incoming)
                Q[row].append(label)
                break
            j = choices[0]
            P[row][j], incoming = incoming, P[row][j]
            row += 1
    return P, Q


def hat_rsk_independent(pi):
    P, Q = rsk_independent(pi)
    n = len(pi)
    return (
        "".join("N" if i in P[0] else "E" for i in range(1, n + 1))
        + "".join("E" if i in Q[0] else "N" for i in range(n, 0, -1))
    )


def match_independent(word):
    stack, edges = [], []
    for i, step in enumerate(word, 1):
        if step == "N":
            stack.append(i)
        else:
            edges.append((stack.pop(), i))
    return frozenset(edges)


def circular_independent(matching, size):
    partner = {x: y for a, b in matching for x, y in ((a, b), (b, a))}
    return "".join(
        "1" if 0 < (partner[i] - i) % size < size // 2 else "0"
        for i in range(1, size + 1)
    )


def balanced_independent(word):
    n = len(word) // 2
    matching = match_independent(hat_rsk_independent(permutation_independent(word)))
    circular = circular_independent(matching, 4 * n)
    assert circular[:2 * n] == circular[2 * n:]
    return circular[:2 * n]


def records_independent(pi):
    answer, current = [], 0
    for k, value in enumerate(pi, 1):
        if value > k:
            assert value > current
            current = value
        answer.append(current)
    return answer


def direct_type_a_area_independent(pi):
    pairs = [(i, x) for i, x in enumerate(pi, 1) if x > i]
    return sum(
        any(i <= a and b <= x - 1 for i, x in pairs)
        for a in range(1, len(pi) + 1) for b in range(a, len(pi) + 1)
    )


def gap_area_independent(pi):
    pairs = [(i, x) for i, x in enumerate(pi, 1) if x > i]
    total = 0
    for j, (position, value) in enumerate(pairs):
        following = pairs[j + 1][0] if j + 1 < len(pairs) else len(pi) + 1
        delta = value - position
        length = min(delta, following - position)
        total += length * (2 * delta - length + 1) // 2
    return total


def type_b_area_independent(n, pi):
    records = records_independent(pi)
    return sum(min(2 * n - 2 * a + 1, max(0, records[a - 1] - a))
               for a in range(1, n + 1))


def rotate_independent(word, amount):
    amount %= len(word)
    return word[-amount:] + word[:-amount] if amount else word


def complement_independent(word):
    return "".join("1" if bit == "0" else "0" for bit in word)


def reflection_independent(n, word, complemented):
    if complemented:
        word = complement_independent(word)
    return rotate_independent(word[::-1], n - 1 if not complemented else 2 * n - 1)


def candidate_maps_independent(n):
    paths = paths_independent(n)
    inverse = {balanced_independent(word): word for word in paths}
    assert len(inverse) == len(paths)
    answer = {name: {} for name in audit.REFLECTION_NAMES}
    for word in paths:
        bits = balanced_independent(word)
        answer["reflection"][word] = inverse[reflection_independent(n, bits, False)]
        answer["reverse_complement_reflection"][word] = inverse[reflection_independent(n, bits, True)]
    return answer


def principal_independent(n, r):
    return "N" * (r + 1) + "".join("E" if i % 2 == 0 else "N"
                                    for i in range(2 * n - r - 1))


def principal_area_independent(n, r):
    return r * n - (r * r) // 4


class Round95Test(unittest.TestCase):
    def test_01_excedances_are_records(self):
        checked = 0
        for n in range(1, 8):
            for pi in itertools.permutations(range(1, n + 1)):
                if not is_321_avoiding_independent(pi):
                    continue
                records = records_independent(pi)
                maximum = 0
                for k, value in enumerate(pi, 1):
                    maximum = max(maximum, value)
                    if value > k:
                        self.assertEqual(value, maximum)
                        self.assertEqual(value, records[k - 1])
                    self.assertEqual(records[k - 1], max(records[:k]))
                self.assertEqual(records, audit.excedance_record_prefix(pi))
                checked += 1
        self.assertEqual(checked, 625)

    def test_02_prefix_maximum_record_formula(self):
        for n in range(1, 8):
            for pi in itertools.permutations(range(1, n + 1)):
                if not is_321_avoiding_independent(pi):
                    continue
                expected = [max(k, value) for k, value in enumerate(records_independent(pi), 1)]
                direct = [max(pi[:k]) for k in range(1, n + 1)]
                self.assertEqual(expected, direct)
                self.assertEqual(audit.prefix_maxima_from_excedances(pi), direct)

    def test_03_type_a_record_and_gap_exhaustive(self):
        checked = 0
        for n in range(1, 8):
            for pi in itertools.permutations(range(1, n + 1)):
                if not is_321_avoiding_independent(pi):
                    continue
                direct = direct_type_a_area_independent(pi)
                records = records_independent(pi)
                record_area = sum(max(0, value - k) for k, value in enumerate(records, 1))
                self.assertEqual(direct, record_area)
                self.assertEqual(direct, gap_area_independent(pi))
                self.assertEqual(direct, audit.type_a_area_from_excedance_records(pi))
                self.assertEqual(direct, audit.type_a_area_from_gap_triangles(pi))
                checked += 1
        self.assertEqual(checked, 625)

    def test_04_gap_triangles_nested_and_partial_overlap(self):
        examples = {
            (2, 3, 4, 1): 3,
            (4, 1, 2, 3): 6,
            (2, 1, 4, 3): 2,
            (3, 4, 1, 2): 5,
            (1, 3, 2, 5, 4): 2,
        }
        for pi, expected in examples.items():
            self.assertTrue(is_321_avoiding_independent(pi))
            self.assertEqual(direct_type_a_area_independent(pi), expected)
            self.assertEqual(gap_area_independent(pi), expected)
            self.assertEqual(audit.type_a_area_from_gap_triangles(pi), expected)

    def test_05_type_b_record_area_and_axis(self):
        checked = 0
        for n in range(1, 8):
            for word in paths_independent(n):
                pi = permutation_independent(word)
                self.assertEqual(type_b_area_independent(n, pi), area_independent(word))
                self.assertEqual(audit.type_b_area_from_excedance_records(n, pi),
                                 area_independent(word))
                prefix = [max(pi[:k]) for k in range(1, 2 * n + 1)]
                axis = sum(prefix[a - 1] + a >= 2 * n + 1 for a in range(1, n + 1))
                self.assertEqual(audit.axis_count_from_excedance_records(n, pi), axis)
                checked += 1
        self.assertEqual(checked, 4706)

    def test_06_binary_operators_and_reflections(self):
        for n in range(1, 5):
            for bits in itertools.product("01", repeat=2 * n):
                if bits.count("1") != n:
                    continue
                word = "".join(bits)
                for complemented in (False, True):
                    expected = reflection_independent(n, word, complemented)
                    self.assertEqual(audit.reflection_image(n, word, complemented), expected)
                    self.assertEqual(audit.reflection_image(n, expected, complemented), word)
                for reflected in (False, True):
                    for complemented in (False, True):
                        for k in range(2 * n):
                            image = audit.extended_dihedral_image(n, word, k, reflected, complemented)
                            self.assertEqual(len(image), 2 * n)
                            self.assertEqual(image.count("1"), n)

    def test_07_principal_orbit_group_action(self):
        for n in range(2, 9):
            zero = "0" * n + "1" * n
            orbit = [rotate_independent(zero, r) for r in range(2 * n)]
            for r, word in enumerate(orbit):
                self.assertEqual(word[::-1], orbit[(n - r) % (2 * n)])
                self.assertEqual(complement_independent(word), orbit[(r + n) % (2 * n)])
                for complemented in (False, True):
                    image = reflection_independent(n, word, complemented)
                    self.assertEqual(image, orbit[(-1 - r) % (2 * n)])

    def test_08_endpoint_classification_closed_form(self):
        for n in range(2, 41):
            modulus = 2 * n
            for reflected in (False, True):
                for complemented in (False, True):
                    e = int(complemented)
                    solutions = []
                    for k in range(modulus):
                        if not reflected:
                            first = (k + e * n) % modulus
                            second = (-1 + k + e * n) % modulus
                        else:
                            c = k + n - e * n
                            first = c % modulus
                            second = (c + 1) % modulus
                        if first == modulus - 1 and second == 0:
                            solutions.append(k)
                    expected = [] if not reflected else [(-1 - n + e * n) % modulus]
                    self.assertEqual(solutions, expected)

    def test_09_reflection_maps_are_involutions_with_endpoints(self):
        for n in range(1, 8):
            independent = candidate_maps_independent(n)
            formal = audit.candidate_maps(n)
            self.assertEqual(independent, formal)
            for mapping in independent.values():
                self.assertEqual(set(mapping.values()), set(mapping))
                for word, image in mapping.items():
                    self.assertEqual(mapping[image], word)
                self.assertEqual(mapping["NE" * n], "N" * (2 * n))
                self.assertEqual(mapping["N" * (2 * n)], "NE" * n)

    def test_10_high_path_obstruction_closed_form(self):
        for n in range(2, 101):
            high = "N" * (2 * n - 1) + "E"
            self.assertEqual(area_independent(high), n * n - 1)
            image = principal_independent(n, 1)
            self.assertEqual(area_independent(image), n)
            self.assertEqual(principal_area_independent(n, 1), n)
            certificate = audit.high_path_certificate(n)
            self.assertEqual(certificate["image_path"], image)
            self.assertEqual(certificate["image_area"], n)
            self.assertTrue(certificate["obstructs_for_n_at_least_two"])
            if n <= 7:
                for mapping in candidate_maps_independent(n).values():
                    self.assertEqual(mapping[high], image)
                    self.assertNotEqual(area_independent(mapping[high]), 1)

    def test_11_automatic_marginal_and_symmetry_are_not_target_evidence(self):
        for n in range(2, 6):
            paths = paths_independent(n)
            area_distribution = collections.Counter(area_independent(word) for word in paths)
            for mapping in candidate_maps_independent(n).values():
                transported = collections.Counter(area_independent(mapping[word]) for word in paths)
                self.assertEqual(transported, area_distribution)
                joint = collections.Counter((area_independent(word), area_independent(mapping[word]))
                                            for word in paths)
                reflected = collections.Counter({(s, area): value for (area, s), value in joint.items()})
                self.assertEqual(joint, reflected)
        payload = json.loads(WITNESS.read_text())
        self.assertTrue(payload["metadata"]["area_marginal_is_automatic_for_any_bijection"])
        self.assertTrue(payload["metadata"]["joint_symmetry_is_automatic_for_any_involution"])

    def test_12_second_order_complete_reflection_table(self):
        expected = {
            "NNNN": ("NENE", "NENE", 0),
            "NNNE": ("NNEN", "NNEN", 2),
            "NNEN": ("NNNE", "NNNE", 3),
            "NNEE": ("NNEE", "NENN", 1),
            "NENN": ("NENN", "NNEE", 1),
            "NENE": ("NNNN", "NNNN", 4),
        }
        records = audit.second_order_records()
        self.assertEqual(len(records), 6)
        for row in records:
            first, second, value = expected[row["word"]]
            self.assertEqual(row["reflection"], {"image": first, "partner_candidate": value})
            self.assertEqual(row["reverse_complement_reflection"],
                             {"image": second, "partner_candidate": value})
            self.assertEqual(row["balanced_word"], balanced_independent(row["word"]))

    def test_13_construction_does_not_read_targets(self):
        with mock.patch.object(audit.research, "load_targets",
                               side_effect=AssertionError("target read during construction")):
            result = audit.build_analysis(3, 5, 10)
        self.assertFalse(result["metadata"]["construction_reads_target_coefficients"])
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertEqual(result["summary"]["paths_checked"], 28)
        self.assertFalse(result["summary"]["extended_dihedral_area_composite_partner_found"])

    def test_14_witness_hash_and_deterministic_rebuild(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        result = audit.verify_witness(WITNESS)
        self.assertEqual(result["paths_checked"], 4706)
        self.assertEqual(result["reflection_maps_checked"], 14)
        self.assertEqual(result["type_a_permutations_checked"], 625)
        self.assertEqual(result["sha256"], SHA256)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "rebuilt.json"
            audit.main(["--output", str(path)])
            self.assertEqual(path.read_bytes(), raw)

    def test_15_tamper_overwrite_input_and_scope(self):
        payload = json.loads(WITNESS.read_text())
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(WITNESS.read_bytes())
            with self.assertRaises(audit.VerificationError):
                audit.main(["--output", str(path), "--max-n", "1", "--type-a-max-n", "1",
                            "--formula-max-n", "2"])
            payload["summary"]["natural_area_partner_constructed"] = True
            path.write_text(json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n")
            with self.assertRaises(audit.VerificationError):
                audit.verify_witness(path)
        for n in (0, -1, 1.5, True):
            with self.assertRaises(audit.VerificationError):
                audit.validate_order(n)
        with self.assertRaises(audit.VerificationError):
            audit.reflection_image(2, "001")
        with self.assertRaises(audit.VerificationError):
            audit.excedance_pairs((1, 1, 2))
        with self.assertRaises(audit.VerificationError):
            audit.type_b_area_from_excedance_records(2, (1, 2, 3, 4, 5))
        saved = json.loads(WITNESS.read_text())
        self.assertTrue(saved["metadata"]["area_formula_is_only_coordinate_transport"])
        self.assertFalse(saved["metadata"]["new_chain_constructed"])
        self.assertFalse(saved["metadata"]["natural_area_partner_constructed"])
        self.assertFalse(saved["metadata"]["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
