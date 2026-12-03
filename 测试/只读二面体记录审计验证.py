#!/usr/bin/env python3
"""Standard-library-only, full read-only reconstruction of the round 95 witness."""

import collections
import hashlib
import itertools
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/astb-dihedral-record-audit.json"
EXPECTED_SHA256 = "8dc31a731816e3e92b8a1654fb568040a397c2bebd532dfaebe68303e7c8ebca"
NAMES = ("reflection", "reverse_complement_reflection")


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


def closure(word):
    return word + "".join("E" if step == "N" else "N" for step in reversed(word))


def type_a_cells(word):
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            result.update((i, y) for i in range(x, y))
            y += 1
        else:
            x += 1
    return frozenset(result)


def antichain(word):
    ideal = type_a_cells(closure(word))
    return frozenset(
        (i + 1, j) for i, j in ideal
        if not any(a <= i and j <= b and (a, b) != (i, j) for a, b in ideal)
    )


def permutation(word):
    excedances = {i: j + 1 for i, j in antichain(word)}
    n = len(word)
    positions = [i for i in range(1, n + 1) if i not in excedances]
    values = [i for i in range(1, n + 1) if i not in set(excedances.values())]
    data = dict(zip(positions, values)) | excedances
    pi = tuple(data[i] for i in range(1, n + 1))
    assert is_321_avoiding(pi)
    return pi


def is_321_avoiding(pi):
    return not any(
        pi[i] > pi[j] > pi[k]
        for i in range(len(pi)) for j in range(i + 1, len(pi))
        for k in range(j + 1, len(pi))
    )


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
    return (
        "".join("N" if i in P[0] else "E" for i in range(1, n + 1))
        + "".join("E" if i in Q[0] else "N" for i in range(n, 0, -1))
    )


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
    return "".join(
        "1" if 0 < (partner[i] - i) % size < size // 2 else "0"
        for i in range(1, size + 1)
    )


def balanced(word):
    n = len(word) // 2
    value = circular(match(hat_rsk(permutation(word))), 4 * n)
    assert value[:2 * n] == value[2 * n:]
    assert value[:2 * n].count("1") == n
    return value[:2 * n]


def records(pi):
    answer, current = [], 0
    for k, value in enumerate(pi, 1):
        if value > k:
            assert value > current
            current = value
        answer.append(current)
    return answer


def direct_type_a_area(pi):
    pairs = [(i, x) for i, x in enumerate(pi, 1) if x > i]
    return sum(
        any(i <= a and b <= x - 1 for i, x in pairs)
        for a in range(1, len(pi) + 1) for b in range(a, len(pi) + 1)
    )


def record_type_a_area(pi):
    return sum(max(0, value - k) for k, value in enumerate(records(pi), 1))


def gap_type_a_area(pi):
    pairs = [(i, x) for i, x in enumerate(pi, 1) if x > i]
    total = 0
    for j, (position, value) in enumerate(pairs):
        following = pairs[j + 1][0] if j + 1 < len(pairs) else len(pi) + 1
        delta = value - position
        length = min(delta, following - position)
        total += length * (2 * delta - length + 1) // 2
    return total


def type_b_area(n, pi):
    values = records(pi)
    return sum(min(2 * n - 2 * a + 1, max(0, values[a - 1] - a))
               for a in range(1, n + 1))


def rotate(word, amount):
    amount %= len(word)
    return word[-amount:] + word[:-amount] if amount else word


def complement(word):
    return "".join("1" if bit == "0" else "0" for bit in word)


def reflection(n, word, complemented):
    if complemented:
        word = complement(word)
    return rotate(word[::-1], 2 * n - 1 if complemented else n - 1)


def candidate_maps(n):
    words = paths(n)
    inverse = {balanced(word): word for word in words}
    assert len(inverse) == len(words)
    answer = {name: {} for name in NAMES}
    for word in words:
        bits = balanced(word)
        answer["reflection"][word] = inverse[reflection(n, bits, False)]
        answer["reverse_complement_reflection"][word] = inverse[reflection(n, bits, True)]
    return answer


def principal(n, r):
    return "N" * (r + 1) + "".join("E" if i % 2 == 0 else "N"
                                    for i in range(2 * n - r - 1))


def high_certificate(n):
    high = "N" * (2 * n - 1) + "E"
    image = principal(n, 1)
    assert area(high) == n * n - 1 and area(image) == n
    return {
        "n": n,
        "high_path": high,
        "high_area": n * n - 1,
        "required_partner_value": 1,
        "high_principal_index": 2 * n - 2,
        "both_reflections_principal_action": "r maps to -1-r modulo 2n",
        "image_principal_index": 1,
        "image_path": image,
        "image_area": n,
        "obstructs_for_n_at_least_two": True,
        "unreflected_second_endpoint_index": 2 * n - 2,
        "unreflected_second_endpoint_obstruction": "F maps to principal index -2, not 0 modulo 2n",
    }


def verify_type_a(max_n):
    checked = 0
    digest = hashlib.sha256()
    for n in range(1, max_n + 1):
        for pi in itertools.permutations(range(1, n + 1)):
            if not is_321_avoiding(pi):
                continue
            direct = direct_type_a_area(pi)
            record = record_type_a_area(pi)
            triangle = gap_type_a_area(pi)
            assert direct == record == triangle
            assert [max(k, value) for k, value in enumerate(records(pi), 1)] == [
                max(pi[:k]) for k in range(1, n + 1)
            ]
            digest_update(digest, [pi, direct, record, triangle])
            checked += 1
    expected = sum(math.comb(2 * n, n) // (n + 1) for n in range(1, max_n + 1))
    assert checked == expected
    return {
        "max_n": max_n,
        "permutations_checked": checked,
        "expected_cumulative_catalan": expected,
        "prefix_record_checks": checked,
        "direct_area_checks": checked,
        "gap_triangle_checks": checked,
        "rows_sha256": digest.hexdigest(),
    }


def verify_order(n):
    words = paths(n)
    maps = candidate_maps(n)
    zero, full = "NE" * n, "N" * (2 * n)
    high = "N" * (2 * n - 1) + "E"
    image = principal(n, 1)
    distribution = collections.Counter(area(word) for word in words)
    digest = hashlib.sha256()
    for name, mapping in maps.items():
        assert set(mapping.values()) == set(words)
        assert all(mapping[mapping[word]] == word for word in words)
        assert mapping[zero] == full and mapping[full] == zero
        assert mapping[high] == image
        assert collections.Counter(area(mapping[word]) for word in words) == distribution
        joint = collections.Counter((area(word), area(mapping[word])) for word in words)
        assert joint == collections.Counter({(s, a): value for (a, s), value in joint.items()})
        for word in words:
            digest_update(digest, [name, word, balanced(word), mapping[word],
                                   area(word), area(mapping[word])])
    for word in words:
        pi = permutation(word)
        assert type_b_area(n, pi) == area(word)
        values = records(pi)
        axis = sum(values[a - 1] + a >= 2 * n + 1 for a in range(1, n + 1))
        prefix = [max(pi[:k]) for k in range(1, 2 * n + 1)]
        assert axis == sum(prefix[a - 1] + a >= 2 * n + 1 for a in range(1, n + 1))
    return {
        "n": n,
        "paths_checked": len(words),
        "reflection_maps_checked": len(maps),
        "reflection_involution_checks": len(maps) * len(words),
        "endpoint_pair_checks": 2 * len(maps),
        "high_path_image_checks": len(maps),
        "automatic_area_marginal_checks": len(maps),
        "automatic_joint_symmetry_checks": len(maps),
        "type_b_record_area_checks": len(words),
        "axis_record_checks": len(words),
        "rows_sha256": digest.hexdigest(),
    }


def second_order_records():
    maps = candidate_maps(2)
    answer = []
    for word in paths(2):
        row = {"word": word, "area": area(word), "balanced_word": balanced(word)}
        for name, mapping in maps.items():
            row[name] = {"image": mapping[word], "partner_candidate": area(mapping[word])}
        answer.append(row)
    return answer


def build(max_n, type_a_max_n, formula_max_n):
    rows = [verify_order(n) for n in range(1, max_n + 1)]
    type_a = verify_type_a(type_a_max_n)
    return {
        "metadata": {
            "witness_kind": "astb-dihedral-record-audit-round95-v1",
            "round": 95,
            "date": "2026-12-02",
            "max_n": max_n,
            "type_a_max_n": type_a_max_n,
            "formula_max_n": formula_max_n,
            "general_theorem_reference": "文档/定理/Excedance记录与二面体面积复合审计.md 第101节",
            "published_astb_reproduced_not_claimed_new": True,
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "area_marginal_is_automatic_for_any_bijection": True,
            "joint_symmetry_is_automatic_for_any_involution": True,
            "area_formula_is_only_coordinate_transport": True,
            "new_chain_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "order_regression": rows,
        "type_a_record_regression": type_a,
        "high_path_certificates": [high_certificate(n) for n in range(2, formula_max_n + 1)],
        "second_order_complete_records": second_order_records(),
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "reflection_maps_checked": sum(row["reflection_maps_checked"] for row in rows),
            "type_b_record_area_checks": sum(row["type_b_record_area_checks"] for row in rows),
            "type_a_permutations_checked": type_a["permutations_checked"],
            "high_path_closed_form_certificates": formula_max_n - 1,
            "extended_dihedral_area_composite_partner_found": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def main():
    raw = WITNESS.read_bytes()
    saved = json.loads(raw)
    metadata = saved["metadata"]
    expected = build(metadata["max_n"], metadata["type_a_max_n"], metadata["formula_max_n"])
    assert saved == expected, "round 95 witness differs from independent reconstruction"
    digest = hashlib.sha256(raw).hexdigest()
    assert digest == EXPECTED_SHA256
    print(json.dumps({
        "status": "ok",
        "round": 95,
        "orders_checked": metadata["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "reflection_maps_checked": saved["summary"]["reflection_maps_checked"],
        "type_b_record_area_checks": saved["summary"]["type_b_record_area_checks"],
        "type_a_permutations_checked": saved["summary"]["type_a_permutations_checked"],
        "high_path_closed_form_certificates": saved["summary"]["high_path_closed_form_certificates"],
        "second_order_records_checked": len(saved["second_order_complete_records"]),
        "target_file_read": False,
        "bytes": len(raw),
        "sha256": digest,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
