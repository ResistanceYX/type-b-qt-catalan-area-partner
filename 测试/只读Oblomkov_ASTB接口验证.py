#!/usr/bin/env python3
"""Standard-library-only reconstruction of the round 223 interface witness."""
from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-astb-interface.json"
ROUND = 223
SECTION = 229
CENSUS_ORDERS = tuple(range(1, 9))
ENDPOINT_ORDERS = tuple(range(1, 26)) + (50, 1000)


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload):
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def validate_order(n):
    require(type(n) is int and n >= 1, n)


def paths(n):
    answer = []
    for letters in itertools.product("NE", repeat=2 * n):
        height = 0
        legal = True
        for step in letters:
            height += 1 if step == "N" else -1
            legal &= height >= 0
        if legal:
            answer.append("".join(letters))
    require(len(answer) == math.comb(2 * n, n), n)
    return answer


def area(word):
    n = len(word) // 2
    x = y = 0
    answer = 0
    for step in word:
        if step == "N":
            answer += min(y, 2 * n - y) - x
            y += 1
        else:
            x += 1
    return answer


def type_a_cells(word):
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            result.update((i, y) for i in range(x, y))
            y += 1
        else:
            require(y > x, word)
            x += 1
    require(x == y, word)
    return frozenset(result)


def lifted_ideal(word):
    closure = word + "".join("E" if step == "N" else "N" for step in reversed(word))
    return type_a_cells(closure)


def antichain(word):
    ideal = lifted_ideal(word)
    return frozenset((i + 1, j) for i, j in ideal
                     if not any(a <= i and j <= b and (a, b) != (i, j) for a, b in ideal))


def permutation(word):
    size = len(word)
    exc = {i: j + 1 for i, j in antichain(word)}
    positions = [i for i in range(1, size + 1) if i not in exc]
    values = [i for i in range(1, size + 1) if i not in set(exc.values())]
    data = dict(zip(positions, values)) | exc
    pi = tuple(data[i] for i in range(1, size + 1))
    require(not any(pi[i] > pi[j] > pi[k]
                    for i in range(size) for j in range(i + 1, size)
                    for k in range(j + 1, size)), word)
    inverse = tuple(pi.index(i) + 1 for i in range(1, size + 1))
    reflected = tuple(size + 1 - pi[size - i] for i in range(1, size + 1))
    require(inverse == reflected, word)
    return pi


def rsk(pi):
    P, Q = [], []
    for label, incoming in enumerate(pi, 1):
        row = 0
        while True:
            if row == len(P):
                P.append([])
                Q.append([])
            position = next((j for j, value in enumerate(P[row]) if value > incoming), None)
            if position is None:
                P[row].append(incoming)
                Q[row].append(label)
                break
            P[row][position], incoming = incoming, P[row][position]
            row += 1
    return P, Q


def dyck_word(pi):
    P, Q = rsk(pi)
    size = len(pi)
    return ("".join("N" if i in P[0] else "E" for i in range(1, size + 1))
            + "".join("E" if i in Q[0] else "N" for i in range(size, 0, -1)))


def matching(word):
    stack, edges = [], []
    for i, step in enumerate(word, 1):
        if step == "N":
            stack.append(i)
        else:
            require(stack, word)
            edges.append((stack.pop(), i))
    require(not stack, word)
    return frozenset(edges)


def balanced(word):
    n = len(word) // 2
    M = matching(dyck_word(permutation(word)))
    partner = {x: y for a, b in M for x, y in ((a, b), (b, a))}
    size = 4 * n
    circular = "".join("1" if 0 < (partner[i] - i) % size < size // 2 else "0"
                       for i in range(1, size + 1))
    require(circular[:2 * n] == circular[2 * n:], word)
    answer = circular[:2 * n]
    require(answer.count("1") == n, word)
    return answer


def validate_balanced_word(word):
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    require(set(word) <= {"0", "1"}, word)
    n = len(word) // 2
    require(word.count("1") == n and word.count("0") == n, word)
    return n


def statistics(word):
    n = validate_balanced_word(word)
    east = []
    east_count = 0
    for bit in word:
        if bit == "0":
            east_count += 1
        else:
            east.append(east_count)
    e = tuple(east)
    b = tuple(i + 1 - e[i] for i in range(n))
    dinv = sum(b[i] - b[j] in (0, 1) for i in range(n) for j in range(i + 1, n))
    a_minus = sum(1 - 2 * value for value in b if value <= 0)
    a_plus = sum(2 * value - 1 for value in b if value > 0)
    u, v = dinv + a_minus, dinv + a_plus
    require(u - v == 2 * sum(e) - n * n, word)
    require(a_minus + a_plus == sum(abs(2 * value - 1) for value in b), word)
    require(u + v >= n, word)
    return {"order": n, "balanced_word": word, "east_before_north": list(e),
            "heights_b": list(b), "partition_size": sum(e), "dinv1": dinv,
            "A_minus": a_minus, "A_plus": a_plus, "U": u, "V": v}


def hook_partition_statistics(word):
    direct = statistics(word)
    n = direct["order"]
    alpha = tuple(reversed(direct["east_before_north"]))
    maximum = max(alpha, default=0)
    conjugate = [sum(part >= j for part in alpha) for j in range(maximum + 1)]
    hook = 0
    for i, part in enumerate(alpha, 1):
        for j in range(1, part + 1):
            hook += 0 <= part - j - (conjugate[j] - i) <= 1
    correction = sum(max(0, 2 * (part - (n + 1 - i)) - 1)
                     for i, part in enumerate(alpha, 1))
    u = hook + correction
    v = n * n - 2 * sum(alpha) + u
    require((u, v) == (direct["U"], direct["V"]), (word, direct, hook, correction))
    return {"H_1": hook, "c_1_n": correction, "U": u, "V": v}


def counter_rows(counter):
    if not counter:
        return []
    width = len(next(iter(counter)))
    return [list(key) + [counter[key]] for key in sorted(counter)] if width > 1 else [
        [key[0], counter[key]] for key in sorted(counter)]


def digest_update(digest, value):
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def endpoint_certificate(n, check_astb=False):
    validate_order(n)
    zero_path = "NE" * n
    full_path = "N" * (2 * n)
    zero_word = "0" * n + "1" * n
    full_word = "0" * (n - 1) + "1" * n + "0"
    if check_astb:
        require(balanced(zero_path) == zero_word, n)
        require(balanced(full_path) == full_word, n)
    zero = statistics(zero_word)
    full = statistics(full_word)
    require(area(zero_path) == 0 and area(full_path) == n * n, n)
    require((zero["U"], zero["V"]) == (n * n, 0), (n, zero))
    require((full["U"], full["V"]) == ((n - 1) ** 2, 1), (n, full))
    require(full["U"] != n * n, n)
    if n >= 2:
        require(full["V"] != n * n, n)
    return {"order": n,
            "zero": {"path": zero_path, "balanced_word": zero_word, "area": 0,
                     "U": zero["U"], "V": zero["V"]},
            "full": {"path": full_path, "balanced_word": full_word, "area": n * n,
                     "U": full["U"], "V": full["V"]},
            "area_equals_U_for_both_endpoints": n * n == full["U"],
            "area_equals_V_for_both_endpoints": n * n == full["V"],
            "zero_gives_area_V_key_0_0": True,
            "U_plus_V_is_at_least_n_for_every_rectangle_path": True,
            "astb_images_directly_checked": check_astb}


def path_record(word):
    image = balanced(word)
    stat = statistics(image)
    hook = hook_partition_statistics(image)
    return {"path": word, "area": area(word), **stat, "hook_partition_crosscheck": hook}


def order_census(n):
    validate_order(n)
    words = paths(n)
    uv = collections.Counter()
    area_if_u = collections.Counter()
    area_if_v = collections.Counter()
    area_marginal = collections.Counter()
    u_marginal = collections.Counter()
    v_marginal = collections.Counter()
    images = {}
    image_set = set()
    row_digest = hashlib.sha256()
    area_equals_u = area_equals_v = both_fail = 0
    for path in words:
        word = balanced(path)
        require(word not in image_set, (n, path, word))
        image_set.add(word)
        stat = statistics(word)
        hook_partition_statistics(word)
        reverse = statistics(word[::-1])
        require(reverse["dinv1"] == stat["dinv1"], (n, word))
        require((reverse["A_minus"], reverse["A_plus"]) ==
                (stat["A_plus"], stat["A_minus"]), (n, word))
        require((reverse["U"], reverse["V"]) == (stat["V"], stat["U"]), (n, word))
        a = area(path)
        u, v = stat["U"], stat["V"]
        images[path] = word
        uv[u, v] += 1
        area_if_u[a, v] += 1
        area_if_v[a, u] += 1
        area_marginal[a,] += 1
        u_marginal[u,] += 1
        v_marginal[v,] += 1
        area_equals_u += a == u
        area_equals_v += a == v
        both_fail += a != u and a != v
        digest_update(row_digest, [path, word, a, u, v])
    require(len(image_set) == len(words) == math.comb(2 * n, n), n)
    endpoints = endpoint_certificate(n, False)
    require(images["NE" * n] == endpoints["zero"]["balanced_word"], n)
    require(images["N" * (2 * n)] == endpoints["full"]["balanced_word"], n)
    return {"order": n, "paths_checked": len(words), "distinct_astb_images": len(image_set),
            "balanced_word_set_exact_by_cardinality": True,
            "hook_partition_identity_checks": len(words),
            "reverse_complement_symmetry_checks": len(words),
            "U_minus_V_partition_identity_checks": len(words),
            "area_equals_U_pointwise_count": area_equals_u,
            "area_equals_V_pointwise_count": area_equals_v,
            "area_equals_neither_U_nor_V_count": both_fail,
            "area_V_joint_equals_UV_if_U_is_area": area_if_u == uv,
            "area_U_joint_equals_UV_if_V_is_area": area_if_v == uv,
            "area_marginal_equals_U_marginal": area_marginal == u_marginal,
            "area_marginal_equals_V_marginal": area_marginal == v_marginal,
            "oblomkov_UV": counter_rows(uv), "area_V_if_U_is_area": counter_rows(area_if_u),
            "area_U_if_V_is_area": counter_rows(area_if_v),
            "area_marginal": counter_rows(area_marginal),
            "U_marginal": counter_rows(u_marginal), "V_marginal": counter_rows(v_marginal),
            "rows_sha256": row_digest.hexdigest()}


def arbitrary_order_obstruction():
    return {
        "ASTB_endpoint_images": "b((NE)^n)=0^n1^n and b(N^(2n))=0^(n-1)1^n0",
        "zero_endpoint": "area=0, U=n^2, V=0",
        "full_endpoint": "area=n^2, U=(n-1)^2, V=1, dinv1=0",
        "pointwise_area_U": "impossible for every n>=1 at the full endpoint",
        "pointwise_area_V": "fails for every n>=2 at the full endpoint; n=1 is an exact exception",
        "joint_if_U_is_area": "impossible for every n>=1: the zero endpoint would give (area,V)=(0,0), while every Oblomkov term has U+V>=n",
        "joint_if_V_is_area": "fails in the complete n=2 census; no arbitrary-order support exclusion is claimed",
        "fixed_ASTB_interface_accepted": False,
        "Oblomkov_shuffle_conjecture_disproved": False,
        "other_bijections_or_preprocessing_excluded": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }


def build_analysis():
    rows = [order_census(n) for n in CENSUS_ORDERS]
    endpoints = [endpoint_certificate(n, False) for n in ENDPOINT_ORDERS]
    representatives = [path_record(word) for word in paths(2)]
    return {
        "metadata": {
            "witness_kind": "oblomkov-astb-interface-round223-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-10",
            "title": "Oblomkov m=1 statistics through the fixed AST_B interface",
            "published_sources": [
                "Alexei Oblomkov, Asymptotic q,t-Fuss-Catalan numbers for type B, arXiv:2609.11691v3, Section 10",
                "Armstrong-Stump-Thomas and Adenbaum AST_B, reproduced in Section 100",
            ],
            "external_statistics_reproduced_not_claimed_new": True,
            "ASTB_reproduced_not_claimed_new": True,
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_obstruction": arbitrary_order_obstruction(),
        "finite_complete_censuses": rows,
        "endpoint_formula_replays": endpoints,
        "order_two_complete_records": representatives,
        "evidence_summary": {
            "complete_orders": list(CENSUS_ORDERS),
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "hook_partition_identity_checks": sum(row["hook_partition_identity_checks"] for row in rows),
            "reverse_complement_symmetry_checks": sum(row["reverse_complement_symmetry_checks"] for row in rows),
            "area_marginal_matches_U_orders": [row["order"] for row in rows
                                                if row["area_marginal_equals_U_marginal"]],
            "area_marginal_matches_V_orders": [row["order"] for row in rows
                                                if row["area_marginal_equals_V_marginal"]],
            "joint_match_if_U_is_area_orders": [row["order"] for row in rows
                                                 if row["area_V_joint_equals_UV_if_U_is_area"]],
            "joint_match_if_V_is_area_orders": [row["order"] for row in rows
                                                 if row["area_U_joint_equals_UV_if_V_is_area"]],
            "endpoint_formula_order_count": len(endpoints),
            "finite_census_is_not_arbitrary_order_proof": True,
            "fixed_ASTB_interface_rejected": True,
        },
        "scope_boundary": "Only the direct fixed AST_B pullback is rejected. This does not disprove Oblomkov's Conjecture 10.5, exclude another area-preserving bijection or preprocessing, construct a natural area partner, or solve the original problem. Marginal coincidences are finite evidence only.",
    }


def main(argv=None):
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    result = build_analysis()
    if args.verify:
        raw = WITNESS.read_bytes()
        require(raw == canonical_bytes(json.loads(raw)), "noncanonical witness")
        require(json.loads(raw) == result, "witness mismatch")
        print(json.dumps({"status": "ok", "round": ROUND, "paths_checked": 17576,
                          "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()},
                         ensure_ascii=False, indent=2))
        return
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
