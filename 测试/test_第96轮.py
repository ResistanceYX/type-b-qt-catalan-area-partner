import hashlib
import itertools
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from typeb.transport import astb_bottom_record_transport as bottom


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/astb-bottom-record-transport.json"
VERIFIER = ROOT / "测试/只读Bottom记录运输验证.py"
SHA256 = "8602091f1e3191bbdec5f96defe6ee28b774ed08bde771517c0816e355853cd1"
BYTES = 8924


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


def type_a_cells_independent(word):
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            result.update((i, y) for i in range(x, y))
            y += 1
        else:
            x += 1
    return result


def permutation_independent(word):
    closure = word + "".join("E" if step == "N" else "N" for step in reversed(word))
    ideal = type_a_cells_independent(closure)
    antichain = {(i + 1, j) for i, j in ideal
                 if not any(a <= i and j <= b and (a, b) != (i, j) for a, b in ideal)}
    excedances = {i: j + 1 for i, j in antichain}
    n = len(word)
    positions = [i for i in range(1, n + 1) if i not in excedances]
    values = [i for i in range(1, n + 1) if i not in set(excedances.values())]
    data = dict(zip(positions, values)) | excedances
    return tuple(data[i] for i in range(1, n + 1))


def is_321_avoiding_independent(pi):
    return not any(pi[i] > pi[j] > pi[k]
                   for i in range(len(pi)) for j in range(i + 1, len(pi))
                   for k in range(j + 1, len(pi)))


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
    return ("".join("N" if i in P[0] else "E" for i in range(1, n + 1))
            + "".join("E" if i in Q[0] else "N" for i in range(n, 0, -1)))


def match_independent(word):
    stack, edges = [], []
    for i, step in enumerate(word, 1):
        if step == "N":
            stack.append(i)
        else:
            assert stack
            edges.append((stack.pop(), i))
    assert not stack
    return frozenset(edges)


def circular_independent(matching, size):
    partner = {x: y for a, b in matching for x, y in ((a, b), (b, a))}
    return "".join("1" if 0 < (partner[i] - i) % size < size // 2 else "0"
                   for i in range(1, size + 1))


def balanced_independent(word):
    n = len(word) // 2
    matching = match_independent(hat_rsk_independent(permutation_independent(word)))
    circular = circular_independent(matching, 4 * n)
    assert circular[:2 * n] == circular[2 * n:]
    return circular[:2 * n]


def rotate_matching_independent(matching, size, amount):
    return frozenset(tuple(sorted(((a - 1 + amount) % size + 1,
                                   (b - 1 + amount) % size + 1)))
                     for a, b in matching)


def inverse_matching_independent(n, word):
    candidates = set()
    for amount in range(4 * n):
        rotated = (word * 2)[-amount:] + (word * 2)[:-amount] if amount else word * 2
        dyck = "".join("N" if bit == "1" else "E" for bit in rotated)
        height = 0
        legal = True
        for step in dyck:
            height += 1 if step == "N" else -1
            if height < 0:
                legal = False
                break
        if not legal:
            continue
        matching = rotate_matching_independent(match_independent(dyck), 4 * n, -amount)
        if (rotate_matching_independent(matching, 4 * n, 2 * n) == matching
                and circular_independent(matching, 4 * n) == word * 2):
            candidates.add(matching)
    assert len(candidates) == 1
    return next(iter(candidates))


def bottoms_independent(n, matching):
    return tuple(sorted(right if left + right <= 2 * n + 1 else left
                        for left, right in matching))


def data_independent(n, bottoms):
    assert len(bottoms) == n and len(set(bottoms)) == n
    values = tuple(b for b in bottoms if b <= n)
    deficiencies = tuple(sorted(2 * n + 1 - b for b in bottoms if b > n))
    positions = tuple(i for i in range(1, n + 1) if i not in set(deficiencies))
    assert len(positions) == len(values)
    pairs = tuple(zip(positions, values))
    assert all(i < value for i, value in pairs)
    return positions, values, deficiencies, pairs


def records_independent(n, pairs):
    answer, current, index = [], 0, 0
    for position in range(1, n + 1):
        if index < len(pairs) and pairs[index][0] == position:
            current = pairs[index][1]
            index += 1
        answer.append(current)
    assert index == len(pairs)
    return answer


def direct_type_a_area_independent(pi):
    pairs = [(i, value) for i, value in enumerate(pi, 1) if value > i]
    return sum(any(i <= a and b <= value - 1 for i, value in pairs)
               for a in range(1, len(pi) + 1) for b in range(a, len(pi) + 1))


def gap_area_independent(n, pairs):
    total = 0
    for j, (position, value) in enumerate(pairs):
        following = pairs[j + 1][0] if j + 1 < len(pairs) else n + 1
        delta = value - position
        length = min(delta, following - position)
        total += length * (2 * delta - length + 1) // 2
    return total


class Round96Test(unittest.TestCase):
    def test_01_type_a_bottom_pairs_and_area_exhaustive(self):
        checked = 0
        for n in range(1, 8):
            for pi in itertools.permutations(range(1, n + 1)):
                if not is_321_avoiding_independent(pi):
                    continue
                matching = match_independent(hat_rsk_independent(pi))
                bottoms = bottoms_independent(n, matching)
                positions, values, deficiencies, pairs = data_independent(n, bottoms)
                actual = tuple((i, value) for i, value in enumerate(pi, 1) if value > i)
                self.assertEqual(pairs, actual)
                self.assertEqual(values, tuple(value for _, value in actual))
                self.assertEqual(deficiencies, tuple(i for i, value in enumerate(pi, 1) if value <= i))
                records = records_independent(n, pairs)
                direct = direct_type_a_area_independent(pi)
                self.assertEqual(sum(max(0, value - k) for k, value in enumerate(records, 1)), direct)
                self.assertEqual(gap_area_independent(n, pairs), direct)
                self.assertEqual(bottom.arc_bottoms(n, matching), bottoms)
                self.assertEqual(bottom.bottom_excedance_pairs(n, bottoms), pairs)
                self.assertEqual(bottom.type_a_record_area_from_bottoms(n, bottoms), direct)
                self.assertEqual(bottom.type_a_gap_area_from_bottoms(n, bottoms), direct)
                checked += 1
        self.assertEqual(checked, 625)

    def test_02_type_b_bottom_area_axis_and_inverse_exhaustive(self):
        checked = 0
        for n in range(1, 8):
            seen = set()
            for word in paths_independent(n):
                pi = permutation_independent(word)
                matching = match_independent(hat_rsk_independent(pi))
                balanced = balanced_independent(word)
                seen.add(balanced)
                self.assertEqual(inverse_matching_independent(n, balanced), matching)
                self.assertEqual(bottom.matching_from_balanced_word(n, balanced), matching)
                bottoms = bottoms_independent(2 * n, matching)
                _, _, _, pairs = data_independent(2 * n, bottoms)
                self.assertEqual(pairs, tuple((i, value) for i, value in enumerate(pi, 1) if value > i))
                records = records_independent(2 * n, pairs)
                expected_area = sum(min(2 * n - 2 * a + 1, max(0, records[a - 1] - a))
                                    for a in range(1, n + 1))
                expected_axis = sum(records[a - 1] + a >= 2 * n + 1 for a in range(1, n + 1))
                prefix = [max(pi[:a]) for a in range(1, n + 1)]
                self.assertEqual(expected_axis, sum(prefix[a - 1] + a >= 2 * n + 1
                                                    for a in range(1, n + 1)))
                self.assertEqual(expected_area, area_independent(word))
                self.assertEqual(bottom.type_b_area_from_bottoms(n, bottoms), expected_area)
                self.assertEqual(bottom.axis_count_from_bottoms(n, bottoms), expected_axis)
                self.assertEqual(bottom.type_b_area_from_balanced_word(n, balanced), expected_area)
                self.assertEqual(direct_type_a_area_independent(pi), 2 * expected_area - expected_axis)
                checked += 1
            self.assertEqual(len(seen), len(paths_independent(n)))
        self.assertEqual(checked, 4706)

    def test_03_second_rows_are_not_excedance_list(self):
        pi = (2, 3, 4, 1)
        P, Q = rsk_independent(pi)
        self.assertEqual(P[1], [2])
        self.assertEqual(Q[1], [4])
        actual = ((1, 2), (2, 3), (3, 4))
        matching = match_independent(hat_rsk_independent(pi))
        bottoms = bottoms_independent(4, matching)
        self.assertEqual(bottoms, (2, 3, 4, 5))
        self.assertEqual(data_independent(4, bottoms)[3], actual)
        certificate = bottom.bumped_rows_do_not_list_excedances_certificate()
        self.assertEqual(certificate["P_second_row"], [2])
        self.assertEqual(certificate["Q_second_row"], [4])
        self.assertEqual(certificate["bottom_excedance_pairs"], [list(pair) for pair in actual])

    def test_04_all_legal_dyck_cuts_are_accepted(self):
        for n in range(1, 5):
            for word in paths_independent(n):
                balanced = balanced_independent(word)
                expected = match_independent(hat_rsk_independent(permutation_independent(word)))
                legal = 0
                for amount in range(4 * n):
                    circular = balanced * 2
                    rotated = circular[-amount:] + circular[:-amount] if amount else circular
                    height = 0
                    ok = True
                    for bit in rotated:
                        height += 1 if bit == "1" else -1
                        if height < 0:
                            ok = False
                            break
                    if ok:
                        legal += 1
                self.assertGreaterEqual(legal, 1)
                self.assertEqual(inverse_matching_independent(n, balanced), expected)

    def test_05_balanced_area_does_not_call_inverse_rsk_or_exc(self):
        expected = {}
        for n in range(1, 4):
            for word in paths_independent(n):
                expected[(n, balanced_independent(word))] = area_independent(word)
        with (mock.patch.object(bottom.astb, "rsk", side_effect=AssertionError("RSK called")),
              mock.patch.object(bottom.astb, "permutation_from_word",
                                side_effect=AssertionError("inverse Exc called")),
              mock.patch.object(bottom.astb, "permutation_from_antichain",
                                side_effect=AssertionError("inverse Exc called"))):
            for (n, balanced), area in expected.items():
                self.assertEqual(bottom.type_b_area_from_balanced_word(n, balanced), area)

    def test_06_second_order_complete_records(self):
        expected = {
            "NNNN": ("0110", (4, 5, 6, 7), 4, 2),
            "NNNE": ("1100", (3, 4, 5, 6), 3, 1),
            "NNEN": ("1001", (2, 3, 4, 5), 2, 1),
            "NNEE": ("1010", (2, 4, 5, 7), 1, 0),
            "NENN": ("0101", (3, 5, 6, 8), 1, 1),
            "NENE": ("0011", (5, 6, 7, 8), 0, 0),
        }
        rows = bottom.second_order_records()
        self.assertEqual(len(rows), 6)
        for row in rows:
            balanced, bottoms, area, axis = expected[row["word"]]
            self.assertEqual(row["balanced_word"], balanced)
            self.assertEqual(tuple(row["bottoms"]), bottoms)
            self.assertEqual((row["area"], row["axis_count"]), (area, axis))
            self.assertEqual(area, area_independent(row["word"]))

    def test_07_input_validation(self):
        with self.assertRaises(bottom.VerificationError):
            bottom.arc_bottoms(2, frozenset({(1, 2), (3, 5)}))
        with self.assertRaises(bottom.VerificationError):
            bottom.bottom_excedance_pairs(3, (1, 2))
        with self.assertRaises(bottom.VerificationError):
            bottom.bottom_excedance_pairs(3, (1, 2, 7))
        with self.assertRaises(bottom.VerificationError):
            bottom.matching_from_balanced_word(2, "0000")
        with self.assertRaises(bottom.VerificationError):
            bottom.type_b_area_from_bottoms(0, ())
        with self.assertRaises(bottom.VerificationError):
            bottom.records_from_pairs(3, ((2, 2),))

    def test_08_construction_does_not_read_targets(self):
        with mock.patch.object(bottom.research, "load_targets",
                               side_effect=AssertionError("target read during construction")):
            result = bottom.build_analysis(3, 5)
        self.assertFalse(result["metadata"]["construction_reads_target_coefficients"])
        self.assertFalse(result["metadata"]["target_file_read"])
        self.assertEqual(result["summary"]["paths_checked"], 28)
        self.assertEqual(result["summary"]["type_a_permutations_checked"], 64)
        self.assertTrue(result["metadata"]["forward_astb_still_required_from_original_path"])
        self.assertFalse(result["summary"]["natural_area_partner_constructed"])

    def test_09_witness_hash_and_deterministic_rebuild(self):
        raw = WITNESS.read_bytes()
        self.assertEqual(len(raw), BYTES)
        self.assertEqual(hashlib.sha256(raw).hexdigest(), SHA256)
        result = bottom.verify_witness(WITNESS)
        self.assertEqual(result["paths_checked"], 4706)
        self.assertEqual(result["balanced_words_checked"], 4706)
        self.assertEqual(result["type_a_permutations_checked"], 625)
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "rebuilt.json"
            bottom.main(["--output", str(path)])
            self.assertEqual(path.read_bytes(), raw)
            with self.assertRaises(bottom.VerificationError):
                bottom.main(["--output", str(path)])
            damaged = Path(directory) / "damaged.json"
            altered = json.loads(raw)
            altered["summary"]["paths_checked"] += 1
            damaged.write_text(json.dumps(altered), encoding="utf-8")
            with self.assertRaises(bottom.VerificationError):
                bottom.verify_witness(damaged)

    def test_10_standard_library_read_only_verifier(self):
        environment = dict(__import__("os").environ)
        environment.pop("PYTHONPATH", None)
        result = subprocess.run([sys.executable, str(VERIFIER)], cwd=ROOT, env=environment,
                                text=True, capture_output=True, timeout=180)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        payload = json.loads(result.stdout)
        self.assertEqual(payload["status"], "ok")
        self.assertEqual(payload["round"], 96)
        self.assertEqual(payload["paths_checked"], 4706)
        self.assertEqual(payload["type_a_permutations_checked"], 625)
        self.assertEqual(payload["sha256"], SHA256)

    def test_11_conclusion_boundaries(self):
        payload = json.loads(WITNESS.read_text())
        metadata = payload["metadata"]
        self.assertFalse(metadata["arc_lengths_used"])
        self.assertFalse(metadata["inverse_rsk_used_after_matching"])
        self.assertFalse(metadata["inverse_exc_used_after_matching"])
        self.assertTrue(metadata["forward_astb_still_required_from_original_path"])
        self.assertTrue(metadata["area_formula_is_only_coordinate_transport"])
        self.assertFalse(metadata["new_chain_constructed"])
        self.assertFalse(metadata["natural_area_partner_constructed"])
        self.assertFalse(metadata["original_problem_solved"])


if __name__ == "__main__":
    unittest.main()
