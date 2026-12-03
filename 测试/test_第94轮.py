import hashlib
import itertools
import json
import math
import tempfile
import unittest
from functools import lru_cache
from pathlib import Path
from unittest import mock

from typeb.transport import astb_balanced_area as astb


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/astb-balanced-area.json"
SHA256 = "a5c1b531066a5415e76a730bd6a3f057f88e91b0c9de34fa33a0b19167ab4491"
BYTES = 14328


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


def closure_independent(word):
    return word + "".join("E" if step == "N" else "N" for step in reversed(word))


def type_a_cells_independent(word):
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            cells.update((i, y) for i in range(x, y))
            y += 1
        else:
            assert y > x
            x += 1
    assert x == y
    return frozenset(cells)


def lifted_ideal_independent(word):
    return type_a_cells_independent(closure_independent(word))


def lifted_antichain_independent(word):
    cells = lifted_ideal_independent(word)
    maximal = [
        (i, j) for i, j in cells
        if not any(a <= i and j <= b and (a, b) != (i, j) for a, b in cells)
    ]
    return frozenset((i + 1, j) for i, j in maximal)


def is_321_avoiding_independent(pi):
    return not any(
        pi[i] > pi[j] > pi[k]
        for i in range(len(pi))
        for j in range(i + 1, len(pi))
        for k in range(j + 1, len(pi))
    )


def exc_inverse_independent(antichain, n):
    excedances = {i: j + 1 for i, j in antichain}
    positions = [i for i in range(1, n + 1) if i not in excedances]
    values = [i for i in range(1, n + 1) if i not in set(excedances.values())]
    data = dict(zip(positions, values)) | excedances
    return tuple(data[i] for i in range(1, n + 1))


def excedances_independent(pi):
    return frozenset((i + 1, value - 1) for i, value in enumerate(pi) if value > i + 1)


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
    assert not stack
    return frozenset(edges)


def rotate_matching_independent(matching, size, amount=1):
    return frozenset(
        tuple(sorted(((a - 1 + amount) % size + 1, (b - 1 + amount) % size + 1)))
        for a, b in matching
    )


def circular_independent(matching, size):
    partner = {x: y for a, b in matching for x, y in ((a, b), (b, a))}
    return "".join(
        "1" if 0 < (partner[i] - i) % size < size // 2 else "0"
        for i in range(1, size + 1)
    )


def balanced_independent(word):
    n = len(word) // 2
    antichain = lifted_antichain_independent(word)
    pi = exc_inverse_independent(antichain, 2 * n)
    matching = match_independent(hat_rsk_independent(pi))
    circular = circular_independent(matching, 4 * n)
    assert circular[:2 * n] == circular[2 * n:]
    return circular[:2 * n]


def prefix_maxima_independent(pi):
    answer, current = [], 0
    for value in pi:
        current = max(current, value)
        answer.append(current)
    return answer


def area_b_independent(n, pi):
    return sum(
        max(0, min(2 * n - 2 * a + 1, maximum - a))
        for a, maximum in enumerate(prefix_maxima_independent(pi[:n]), 1)
    )


def area_a_independent(pi):
    return sum(max(0, maximum - k)
               for k, maximum in enumerate(prefix_maxima_independent(pi), 1))


def direct_type_a_ideal_independent(n, antichain):
    return frozenset(
        (a, b) for a in range(1, n) for b in range(a, n)
        if any(a >= i and b <= j for i, j in antichain)
    )


def rowmotion_independent(cells, poset):
    below = {
        p: frozenset(q for q in poset if q[0] >= p[0] and q[1] <= p[1] and q != p)
        for p in poset
    }
    outside = poset - cells
    generators = {p for p in outside if not (below[p] & outside)}
    return frozenset(q for p in generators for q in below[p] | {p})


def poset_independent(n):
    return frozenset(
        (i, j) for i in range(2 * n) for j in range(2 * n)
        if i < j and i + j <= 2 * n - 1
    )


@lru_cache(None)
def noncrossing_linear_independent(vertices):
    vertices = tuple(vertices)
    if not vertices:
        return (frozenset(),)
    answer = []
    first = vertices[0]
    for k in range(1, len(vertices), 2):
        for left in noncrossing_linear_independent(vertices[1:k]):
            for right in noncrossing_linear_independent(vertices[k + 1:]):
                answer.append(frozenset(((first, vertices[k]),)) | left | right)
    return tuple(answer)


class Round94Test(unittest.TestCase):
    def test_01_lifted_antichain_and_special_permutation(self):
        for n in range(1, 5):
            for word in paths_independent(n):
                antichain = lifted_antichain_independent(word)
                self.assertEqual(antichain, astb.lifted_antichain(word))
                pi = exc_inverse_independent(antichain, 2 * n)
                self.assertEqual(pi, astb.permutation_from_word(word))
                self.assertTrue(is_321_avoiding_independent(pi))
                self.assertEqual(excedances_independent(pi), antichain)
                reflected = tuple(2 * n + 1 - pi[2 * n - i] for i in range(1, 2 * n + 1))
                inverse = tuple(pi.index(i) + 1 for i in range(1, 2 * n + 1))
                self.assertEqual(inverse, reflected)

    def test_02_rsk_known_example_and_independent_implementation(self):
        pi = (4, 1, 2, 3, 5)
        self.assertEqual(rsk_independent(pi), ([[1, 2, 3, 5], [4]], [[1, 3, 4, 5], [2]]))
        for n in range(1, 5):
            for word in paths_independent(n):
                pi = astb.permutation_from_word(word)
                self.assertEqual(rsk_independent(pi), astb.rsk(pi))
                self.assertEqual(hat_rsk_independent(pi), astb.hat_rsk_word(pi))

    def test_03_type_a_prefix_maximum_area_exhaustive(self):
        checked = 0
        for n in range(1, 8):
            catalan = 0
            for pi in itertools.permutations(range(1, n + 1)):
                if not is_321_avoiding_independent(pi):
                    continue
                catalan += 1
                ideal = direct_type_a_ideal_independent(n, excedances_independent(pi))
                self.assertEqual(len(ideal), area_a_independent(pi))
                self.assertEqual(area_a_independent(pi), astb.type_a_area_from_prefix_maxima(pi))
            self.assertEqual(catalan, math.comb(2 * n, n) // (n + 1))
            checked += catalan
        self.assertEqual(checked, 625)

    def test_04_type_b_area_and_axis_formulas_independent(self):
        for n in range(1, 8):
            for word in paths_independent(n):
                pi = exc_inverse_independent(lifted_antichain_independent(word), 2 * n)
                area = len(cells_independent(word))
                self.assertEqual(area, area_b_independent(n, pi))
                self.assertEqual(area, astb.area_from_prefix_maxima(n, pi))
                axis = sum(maximum + a >= 2 * n + 1
                           for a, maximum in enumerate(prefix_maxima_independent(pi[:n]), 1))
                self.assertEqual(axis, word.count("N") - n)
                self.assertEqual(len(lifted_ideal_independent(word)), 2 * area - axis)

    def test_05_matching_set_is_all_centrally_symmetric_matchings(self):
        for n in range(1, 5):
            actual = {
                match_independent(hat_rsk_independent(astb.permutation_from_word(word)))
                for word in paths_independent(n)
            }
            expected = {
                matching for matching in noncrossing_linear_independent(tuple(range(1, 4 * n + 1)))
                if rotate_matching_independent(matching, 4 * n, 2 * n) == matching
            }
            self.assertEqual(actual, expected)
            self.assertEqual(len(actual), len(paths_independent(n)))

    def test_06_no_diameter_and_circular_word_double_half(self):
        for n in range(1, 5):
            for matching in noncrossing_linear_independent(tuple(range(1, 4 * n + 1))):
                if rotate_matching_independent(matching, 4 * n, 2 * n) != matching:
                    continue
                self.assertFalse(any((b - a) % (4 * n) == 2 * n for a, b in matching))
                circular = circular_independent(matching, 4 * n)
                self.assertEqual(circular[:2 * n], circular[2 * n:])
                self.assertEqual(circular[:2 * n].count("1"), n)
            for bits in itertools.product("01", repeat=2 * n):
                if bits.count("1") != n:
                    continue
                circular = "".join(bits) * 2
                reconstructed = set()
                for amount in range(4 * n):
                    rotated = circular[amount:] + circular[:amount]
                    height = 0
                    valid = True
                    for bit in rotated:
                        height += 1 if bit == "1" else -1
                        if height < 0:
                            valid = False
                            break
                    if not valid:
                        continue
                    dyck_word = rotated.translate(str.maketrans("01", "EN"))
                    matching = match_independent(dyck_word)
                    matching = rotate_matching_independent(matching, 4 * n, amount)
                    self.assertEqual(circular_independent(matching, 4 * n), circular)
                    reconstructed.add(matching)
                self.assertEqual(len(reconstructed), 1)

    def test_07_balanced_word_bijection_and_right_rotation(self):
        for n in range(1, 8):
            paths = paths_independent(n)
            poset = poset_independent(n)
            lookup = {cells_independent(word): word for word in paths}
            images = {word: balanced_independent(word) for word in paths}
            expected = {
                "".join(bits) for bits in itertools.product("01", repeat=2 * n)
                if bits.count("1") == n
            }
            self.assertEqual(set(images.values()), expected)
            for word in paths:
                image = lookup[rowmotion_independent(cells_independent(word), poset)]
                self.assertEqual(images[image], images[word][-1] + images[word][:-1])
                source_matching = match_independent(hat_rsk_independent(astb.permutation_from_word(word)))
                image_matching = match_independent(hat_rsk_independent(astb.permutation_from_word(image)))
                self.assertEqual(image_matching, rotate_matching_independent(source_matching, 4 * n))

    def test_08_principal_orbit_and_full_endpoint_correction(self):
        for n in range(1, 8):
            paths = paths_independent(n)
            poset = poset_independent(n)
            lookup = {cells_independent(word): word for word in paths}
            zero, current = "NE" * n, "NE" * n
            expected = "0" * n + "1" * n
            for _ in range(2 * n):
                self.assertEqual(balanced_independent(current), expected)
                current = lookup[rowmotion_independent(cells_independent(current), poset)]
                expected = expected[-1] + expected[:-1]
            self.assertEqual(current, zero)
            full = "N" * (2 * n)
            self.assertEqual(balanced_independent(full), "0" * (n - 1) + "1" * n + "0")
            if n >= 2:
                self.assertNotEqual(balanced_independent(full), "1" * n + "0" * n)

    def test_09_zero_and_full_area_closed_families(self):
        for n in range(1, 41):
            identity = tuple(range(1, 2 * n + 1))
            full_pi = (2 * n,) + tuple(range(1, 2 * n))
            self.assertEqual(area_b_independent(n, identity), 0)
            self.assertEqual(area_b_independent(n, full_pi), n * n)
            self.assertEqual(astb.area_from_prefix_maxima(n, identity), 0)
            self.assertEqual(astb.area_from_prefix_maxima(n, full_pi), n * n)

    def test_10_second_order_complete_table(self):
        expected = {
            "NNNN": ((4, 1, 2, 3), "0110", 4),
            "NNNE": ((3, 4, 1, 2), "1100", 3),
            "NNEN": ((2, 3, 4, 1), "1001", 2),
            "NNEE": ((2, 1, 4, 3), "1010", 1),
            "NENN": ((1, 3, 2, 4), "0101", 1),
            "NENE": ((1, 2, 3, 4), "0011", 0),
        }
        for word, (pi, balanced, area) in expected.items():
            self.assertEqual(astb.permutation_from_word(word), pi)
            self.assertEqual(balanced_independent(word), balanced)
            self.assertEqual(area_b_independent(2, pi), area)
            record = astb.detailed_record(word)
            self.assertEqual((record["area"], record["balanced_word"]), (area, balanced))

    def test_11_construction_does_not_read_targets(self):
        with mock.patch.object(astb.research, "load_targets",
                               side_effect=AssertionError("target read during construction")):
            result = astb.build_analysis(3, 5)
        self.assertFalse(result["metadata"]["construction_reads_target_coefficients"])
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertEqual(result["summary"]["paths_checked"], 28)

    def test_12_witness_hash_and_deterministic_verification(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        result = astb.verify_witness(WITNESS)
        self.assertEqual(result["paths_checked"], 4706)
        self.assertEqual(result["balanced_rotation_checks"], 4706)
        self.assertEqual(result["area_transport_checks"], 4706)
        self.assertEqual(result["type_a_permutations_checked"], 625)
        self.assertEqual(result["sha256"], SHA256)

    def test_13_tamper_rejection_and_overwrite_protection(self):
        payload = json.loads(WITNESS.read_text())
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "witness.json"
            path.write_bytes(WITNESS.read_bytes())
            with self.assertRaises(astb.VerificationError):
                astb.main(["--output", str(path), "--max-n", "1", "--type-a-max-n", "1"])
            payload["summary"]["natural_area_partner_constructed"] = True
            path.write_text(json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n")
            with self.assertRaises(astb.VerificationError):
                astb.verify_witness(path)

    def test_14_input_validation(self):
        for n in (0, -1, 1.5, True):
            with self.assertRaises(astb.VerificationError):
                astb.validate_order(n)
        with self.assertRaises(astb.VerificationError):
            astb.permutation_from_antichain(4, frozenset({(1, 4), (2, 4)}))
        with self.assertRaises(astb.VerificationError):
            astb.rsk((1, 1, 2))
        with self.assertRaises(astb.VerificationError):
            astb.area_from_prefix_maxima(2, (1, 2, 3, 4, 5))
        with self.assertRaises(astb.VerificationError):
            astb.rotate_right("")

    def test_15_scope_flags(self):
        payload = json.loads(WITNESS.read_text())
        self.assertTrue(payload["metadata"]["published_astb_reproduced_not_claimed_new"])
        self.assertTrue(payload["metadata"]["area_formula_is_only_coordinate_transport"])
        self.assertFalse(payload["metadata"]["natural_area_partner_constructed"])
        self.assertFalse(payload["metadata"]["new_chain_constructed"])
        self.assertFalse(payload["metadata"]["original_problem_solved"])
        self.assertFalse(payload["summary"]["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
