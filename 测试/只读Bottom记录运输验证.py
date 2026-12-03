#!/usr/bin/env python3
"""Standard-library-only, full read-only reconstruction of the round 96 witness."""

import hashlib
import itertools
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/astb-bottom-record-transport.json"
EXPECTED_SHA256 = "8602091f1e3191bbdec5f96defe6ee28b774ed08bde771517c0816e355853cd1"


def digest_update(digest, value):
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def paths(n):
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


def cells(word):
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


def area(word):
    return len(cells(word))


def type_a_cells(word):
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            result.update((i, y) for i in range(x, y))
            y += 1
        else:
            x += 1
    return result


def permutation(word):
    closure = word + "".join("E" if step == "N" else "N" for step in reversed(word))
    ideal = type_a_cells(closure)
    antichain = {(i + 1, j) for i, j in ideal
                 if not any(a <= i and j <= b and (a, b) != (i, j) for a, b in ideal)}
    excedances = {i: j + 1 for i, j in antichain}
    n = len(word)
    positions = [i for i in range(1, n + 1) if i not in excedances]
    values = [i for i in range(1, n + 1) if i not in set(excedances.values())]
    data = dict(zip(positions, values)) | excedances
    pi = tuple(data[i] for i in range(1, n + 1))
    assert is_321_avoiding(pi)
    return pi


def is_321_avoiding(pi):
    return not any(pi[i] > pi[j] > pi[k]
                   for i in range(len(pi)) for j in range(i + 1, len(pi))
                   for k in range(j + 1, len(pi)))


def rsk(pi):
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


def hat_rsk(pi):
    P, Q = rsk(pi)
    n = len(pi)
    return ("".join("N" if i in P[0] else "E" for i in range(1, n + 1))
            + "".join("E" if i in Q[0] else "N" for i in range(n, 0, -1)))


def match(word):
    stack, edges = [], []
    for i, step in enumerate(word, 1):
        if step == "N":
            stack.append(i)
        else:
            assert stack
            edges.append((stack.pop(), i))
    assert not stack
    return frozenset(edges)


def circular(matching, size):
    partner = {x: y for a, b in matching for x, y in ((a, b), (b, a))}
    return "".join("1" if 0 < (partner[i] - i) % size < size // 2 else "0"
                   for i in range(1, size + 1))


def balanced(word):
    n = len(word) // 2
    value = circular(match(hat_rsk(permutation(word))), 4 * n)
    assert value[:2 * n] == value[2 * n:]
    return value[:2 * n]


def rotate_matching(matching, size, amount):
    return frozenset(tuple(sorted(((a - 1 + amount) % size + 1,
                                   (b - 1 + amount) % size + 1)))
                     for a, b in matching)


def inverse_matching(n, word):
    candidates = set()
    for amount in range(4 * n):
        doubled = word * 2
        rotated = doubled[-amount:] + doubled[:-amount] if amount else doubled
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
        matching = rotate_matching(match(dyck), 4 * n, -amount)
        if (rotate_matching(matching, 4 * n, 2 * n) == matching
                and circular(matching, 4 * n) == word * 2):
            candidates.add(matching)
    assert len(candidates) == 1
    return next(iter(candidates))


def arc_bottoms(n, matching):
    assert sorted(x for edge in matching for x in edge) == list(range(1, 2 * n + 1))
    return tuple(sorted(right if left + right <= 2 * n + 1 else left
                        for left, right in matching))


def bottom_data(n, bottoms):
    bottoms = tuple(sorted(bottoms))
    assert len(bottoms) == n and len(set(bottoms)) == n
    assert all(1 <= b <= 2 * n for b in bottoms)
    values = tuple(b for b in bottoms if b <= n)
    deficiencies = tuple(2 * n + 1 - b for b in reversed(bottoms) if b > n)
    positions = tuple(i for i in range(1, n + 1) if i not in set(deficiencies))
    assert len(positions) == len(values)
    pairs = tuple(zip(positions, values))
    assert all(i < value for i, value in pairs)
    nonexcedance_values = tuple(i for i in range(1, n + 1) if i not in set(values))
    assert len(deficiencies) == len(nonexcedance_values)
    assert all(value <= i for i, value in zip(deficiencies, nonexcedance_values))
    return {
        "bottoms": bottoms,
        "excedance_positions": positions,
        "excedance_values": values,
        "weak_deficiency_positions": deficiencies,
        "excedance_pairs": pairs,
    }


def records(n, pairs):
    answer, current, index = [], 0, 0
    for position in range(1, n + 1):
        if index < len(pairs) and pairs[index][0] == position:
            current = pairs[index][1]
            index += 1
        answer.append(current)
    assert index == len(pairs)
    return answer


def direct_type_a_area(pi):
    pairs = [(i, value) for i, value in enumerate(pi, 1) if value > i]
    return sum(any(i <= a and b <= value - 1 for i, value in pairs)
               for a in range(1, len(pi) + 1) for b in range(a, len(pi) + 1))


def gap_area(n, pairs):
    total = 0
    for j, (position, value) in enumerate(pairs):
        following = pairs[j + 1][0] if j + 1 < len(pairs) else n + 1
        delta = value - position
        length = min(delta, following - position)
        total += length * (2 * delta - length + 1) // 2
    return total


def verify_type_a(max_n):
    checked = 0
    digest = hashlib.sha256()
    for n in range(1, max_n + 1):
        catalan = 0
        for pi in itertools.permutations(range(1, n + 1)):
            if not is_321_avoiding(pi):
                continue
            catalan += 1
            matching = match(hat_rsk(pi))
            bottoms = arc_bottoms(n, matching)
            data = bottom_data(n, bottoms)
            pairs = data["excedance_pairs"]
            assert pairs == tuple((i, value) for i, value in enumerate(pi, 1) if value > i)
            direct = direct_type_a_area(pi)
            assert sum(max(0, value - k) for k, value in enumerate(records(n, pairs), 1)) == direct
            assert gap_area(n, pairs) == direct
            digest_update(digest, [pi, sorted(matching), bottoms, data, direct])
            checked += 1
        assert catalan == math.comb(2 * n, n) // (n + 1)
    return {
        "max_n": max_n,
        "permutations_checked": checked,
        "bottom_excedance_pair_checks": checked,
        "record_area_checks": checked,
        "gap_triangle_checks": checked,
        "rows_sha256": digest.hexdigest(),
    }


def verify_order(n):
    words = paths(n)
    expected_words = {"".join(bits) for bits in itertools.product("01", repeat=2 * n)
                      if bits.count("1") == n}
    seen_words = set()
    digest = hashlib.sha256()
    for word in words:
        pi = permutation(word)
        matching = match(hat_rsk(pi))
        bits = balanced(word)
        seen_words.add(bits)
        assert inverse_matching(n, bits) == matching
        bottoms = arc_bottoms(2 * n, matching)
        data = bottom_data(2 * n, bottoms)
        pairs = data["excedance_pairs"]
        assert pairs == tuple((i, value) for i, value in enumerate(pi, 1) if value > i)
        values = records(2 * n, pairs)
        direct = direct_type_a_area(pi)
        assert sum(max(0, value - k) for k, value in enumerate(values, 1)) == direct
        assert gap_area(2 * n, pairs) == direct
        area_value = sum(min(2 * n - 2 * a + 1, max(0, values[a - 1] - a))
                         for a in range(1, n + 1))
        axis = sum(values[a - 1] + a >= 2 * n + 1 for a in range(1, n + 1))
        prefix = [max(pi[:a]) for a in range(1, n + 1)]
        assert axis == sum(prefix[a - 1] + a >= 2 * n + 1 for a in range(1, n + 1))
        assert area_value == area(word)
        assert direct == 2 * area_value - axis
        digest_update(digest, [word, bits, sorted(matching), bottoms, data,
                               area_value, axis, direct])
    assert seen_words == expected_words
    return {
        "n": n,
        "paths_checked": len(words),
        "balanced_words_checked": len(seen_words),
        "inverse_matching_checks_without_inverse_rsk": len(words),
        "bottom_excedance_pair_checks": len(words),
        "type_b_bottom_area_checks": len(words),
        "axis_bottom_checks": len(words),
        "type_a_identity_checks": len(words),
        "rows_sha256": digest.hexdigest(),
    }


def second_order_records():
    answer = []
    for word in paths(2):
        pi = permutation(word)
        matching = match(hat_rsk(pi))
        bottoms = arc_bottoms(4, matching)
        data = bottom_data(4, bottoms)
        values = records(4, data["excedance_pairs"])
        answer.append({
            "word": word,
            "balanced_word": balanced(word),
            "matching": [list(edge) for edge in sorted(matching)],
            "bottoms": list(bottoms),
            "excedance_positions": list(data["excedance_positions"]),
            "excedance_values": list(data["excedance_values"]),
            "weak_deficiency_positions": list(data["weak_deficiency_positions"]),
            "excedance_pairs": [list(pair) for pair in data["excedance_pairs"]],
            "area": sum(min(5 - 2 * a, max(0, values[a - 1] - a)) for a in range(1, 3)),
            "axis_count": sum(values[a - 1] + a >= 5 for a in range(1, 3)),
        })
    return answer


def bumped_certificate():
    pi = (2, 3, 4, 1)
    P, Q = rsk(pi)
    matching = match(hat_rsk(pi))
    bottoms = arc_bottoms(4, matching)
    return {
        "permutation": list(pi),
        "actual_excedance_pairs": [[1, 2], [2, 3], [3, 4]],
        "P_second_row": P[1],
        "Q_second_row": Q[1],
        "bottoms": list(bottoms),
        "bottom_excedance_pairs": [list(pair) for pair in bottom_data(4, bottoms)["excedance_pairs"]],
        "conclusion": "Second rows list bumped data, not all excedances; bottoms retain all sorted Exc data.",
    }


def build(max_n, type_a_max_n):
    rows = [verify_order(n) for n in range(1, max_n + 1)]
    type_a = verify_type_a(type_a_max_n)
    return {
        "metadata": {
            "witness_kind": "astb-bottom-record-transport-round96-v1",
            "round": 96,
            "date": "2026-12-02",
            "max_n": max_n,
            "type_a_max_n": type_a_max_n,
            "general_theorem_reference": "文档/定理/匹配Bottom与记录面积直读.md 第102节",
            "published_astb_reproduced_not_claimed_new": True,
            "published_bottom_characterization_reproduced_not_claimed_new": True,
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "arc_lengths_used": False,
            "inverse_rsk_used_after_matching": False,
            "inverse_exc_used_after_matching": False,
            "forward_astb_still_required_from_original_path": True,
            "area_formula_is_only_coordinate_transport": True,
            "new_chain_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "order_regression": rows,
        "type_a_bottom_regression": type_a,
        "second_order_complete_records": second_order_records(),
        "bumped_rows_certificate": bumped_certificate(),
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "balanced_words_checked": sum(row["balanced_words_checked"] for row in rows),
            "inverse_matching_checks_without_inverse_rsk": sum(
                row["inverse_matching_checks_without_inverse_rsk"] for row in rows),
            "type_b_bottom_area_checks": sum(row["type_b_bottom_area_checks"] for row in rows),
            "type_a_permutations_checked": type_a["permutations_checked"],
            "bottom_only_area_transport_constructed": True,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def main():
    raw = WITNESS.read_bytes()
    saved = json.loads(raw)
    metadata = saved["metadata"]
    expected = build(metadata["max_n"], metadata["type_a_max_n"])
    assert saved == expected, "round 96 witness differs from independent reconstruction"
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == EXPECTED_SHA256
    print(json.dumps({
        "status": "ok",
        "round": 96,
        "orders_checked": metadata["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "balanced_words_checked": saved["summary"]["balanced_words_checked"],
        "inverse_matching_checks_without_inverse_rsk": saved["summary"][
            "inverse_matching_checks_without_inverse_rsk"],
        "type_b_bottom_area_checks": saved["summary"]["type_b_bottom_area_checks"],
        "type_a_permutations_checked": saved["summary"]["type_a_permutations_checked"],
        "second_order_records_checked": len(saved["second_order_complete_records"]),
        "target_file_read": False,
        "bytes": len(raw),
        "sha256": digest,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
