#!/usr/bin/env python3
"""Standard-library independent verifier for round 224.

No project module is imported.  Balanced words, ballot prefixes, area, U/V,
tunnels, the two classical bridge bijections, zeta counterexamples and
q-ballot recurrences are recomputed directly.  Finite evidence is not promoted
to a general marginal theorem.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-marginal.json"
MARGINAL_ORDERS = tuple(range(1, 11))
DEPTH_ORDERS = tuple(range(1, 8))
ROTATION_ORDERS = tuple(range(1, 9))
RECURRENCE_ORDERS = tuple(range(2, 31))


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def rows(counter):
    return [(list(key) if isinstance(key, tuple) else [key]) + [counter[key]]
            for key in sorted(counter)]


def shifted(counter, amount):
    return Counter({((key[0] + amount,) if isinstance(key, tuple) else key + amount): value
                    for key, value in counter.items()})


def digest(value):
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def words(n):
    answer = []
    for positions in itertools.combinations(range(2 * n), n):
        selected = frozenset(positions)
        answer.append("".join("1" if i in selected else "0" for i in range(2 * n)))
    answer.sort(key=lambda w: tuple(0 if c == "1" else 1 for c in w))
    return answer


def ne(word):
    return word.translate(str.maketrans("01", "EN"))


def binary(word):
    return word.translate(str.maketrans("NE", "10"))


def ballot_paths(n):
    answer = []

    def visit(prefix, north, east):
        if len(prefix) == 2 * n:
            answer.append(prefix)
            return
        visit(prefix + "N", north + 1, east)
        if east < north:
            visit(prefix + "E", north, east + 1)

    visit("", 0, 0)
    return answer


def area_ne(path):
    n = len(path) // 2
    x = y = 0
    answer = 0
    for step in path:
        if step == "N":
            answer += (y if y < n else 2 * n - y) - x
            y += 1
        else:
            x += 1
    return answer


def statistics(word):
    require(word and len(word) % 2 == 0 and set(word) <= {"0", "1"}, word)
    n = len(word) // 2
    require(word.count("1") == word.count("0") == n, word)
    east = 0
    e = []
    for bit in word:
        if bit == "0":
            east += 1
        else:
            e.append(east)
    b = [i - e[i - 1] for i in range(1, n + 1)]
    dinv = sum(b[i] - b[j] in (0, 1) for i in range(n) for j in range(i + 1, n))
    am = sum(1 - 2 * value for value in b if value <= 0)
    ap = sum(2 * value - 1 for value in b if value > 0)
    return {"U": dinv + am, "V": dinv + ap, "b": b, "e": e}


def height_list(word):
    answer = [0]
    for bit in word:
        answer.append(answer[-1] + (1 if bit == "1" else -1))
    return answer


def depth(word):
    return -min(height_list(word))


def left(word):
    return word[1:] + word[0]


def tunnels(word):
    height = 0
    by_height = defaultdict(list)
    matched = set()
    unmatched_d = set()
    for position, bit in enumerate(word):
        if bit == "1":
            by_height[height].append(position)
            height += 1
        else:
            height -= 1
            if by_height[height]:
                matched.add(by_height[height].pop())
                matched.add(position)
            else:
                unmatched_d.add(position)
    unmatched_u = {i for i, bit in enumerate(word) if bit == "1" and i not in matched}
    require(len(unmatched_d) == len(unmatched_u) == depth(word), word)
    return unmatched_d, unmatched_u


def rotation_certificate(word):
    n = len(word) // 2
    image = left(word)
    b = statistics(word)["b"]
    new_b = statistics(image)["b"]
    if word[0] == "0":
        expected = [value + 1 for value in b]
        delta = -2 * sum(value < 0 for value in b) - sum(value == 0 for value in b)
        new_depth = depth(word) - 1
    else:
        expected = [value - 1 for value in b[1:]] + [0]
        rest = b[1:]
        delta = 1 + 2 * sum(value < 0 for value in rest) + sum(value in (0, 1, 2) for value in rest)
        new_depth = depth(word) + 1
    require(new_b == expected, (word, new_b, expected))
    require(statistics(image)["U"] - statistics(word)["U"] == delta, word)
    require(depth(image) == new_depth, word)
    require((depth(word) == 0) == all(value >= 1 for value in b), word)
    require((depth(word) == n) == (word == "0" * n + "1" * n), word)
    tunnels(word)
    return True


def xi_image(word):
    unmatched_d, _ = tunnels(word)
    return "".join("1" if bit == "1" or i in unmatched_d else "0"
                   for i, bit in enumerate(word))


def nelson_image(word):
    h = height_list(word)
    cut = h.index(min(h))
    flipped = "".join("0" if bit == "1" else "1" for bit in reversed(word[:cut]))
    return word[cut:] + flipped


def block_reflection(word):
    result = []
    block = []
    height = 0
    for bit in word:
        block.append(bit)
        height += 1 if bit == "1" else -1
        if height == 0:
            if block[0] == "0":
                block = ["1" if bit == "0" else "0" for bit in block]
            result.extend(block)
            block = []
    return "".join(result)


def e_before_ne(path):
    result = []
    east = 0
    for step in path:
        if step == "E":
            east += 1
        else:
            result.append(east)
    return result


def zeta_c_ne(path):
    area = [i - east for i, east in enumerate(e_before_ne(path), 1)]
    n = len(area)
    output = []
    for i in range(n, -1, -1):
        for value in area:
            if value == -i - 1:
                output.append("E")
            elif value == -i:
                output.append("N")
        for value in reversed(area):
            if value == i + 1:
                output.append("E")
            elif value == i:
                output.append("N")
    return "".join(output)


def zeta_b_ne(path):
    lam = e_before_ne(path)
    n = len(lam)
    if n % 4 in (0, 3):
        mu = [lam[i] - i - 1 for i in range(n)]
    else:
        mu = [lam[i] - i - 1 for i in range(n - 1)] + [n + 1 - lam[-1]]

    def plus(j, reverse=False):
        sequence = list(reversed(mu)) if reverse else mu
        return "".join("N" if value == j else "E" if value == j + 1 else ""
                       for value in sequence)

    def minus(j, reverse=False):
        sequence = list(reversed(mu)) if reverse else mu
        return "".join("N" if value == -j else "E" if value == -j - 1 else ""
                       for value in sequence)

    pieces = []
    for j in range(2 * n, 0, -1):
        pieces.extend([minus(j, True), plus(j)])
    pieces.extend([minus(0, True), ("N" + plus(0))[:-1]])
    return "".join(pieces)


def counterexamples():
    result = {}
    word = "1001"
    image = zeta_c_ne(ne(word))
    result["zeta_C"] = {"order": 2, "word": word, "U": statistics(word)["U"],
                        "image_binary": binary(image), "image_area": area_ne(image)}
    word = "100101"
    image = zeta_b_ne(ne(word))
    result["zeta_B"] = {"order": 3, "word": word, "U": statistics(word)["U"],
                        "image_binary": binary(image), "image_area": area_ne(image)}
    word = "1001"
    for name, function in (("tunnel_xi", xi_image), ("Nelson_nu", nelson_image)):
        image = function(word)
        result[name] = {"order": 2, "word": word, "U": statistics(word)["U"],
                        "image_binary": image, "image_area": area_ne(ne(image))}
    for name, record in result.items():
        require(record["U"] != record["image_area"], (name, record))
    result["negative_block_reflection"] = {
        "order": 1, "word": "01", "U": statistics("01")["U"],
        "image_binary": block_reflection("01"),
        "image_area": area_ne(ne(block_reflection("01"))),
        "order_two_distinct_images": len({block_reflection(w) for w in words(2)}),
        "order_three_distinct_images": len({block_reflection(w) for w in words(3)}),
    }
    require(result["negative_block_reflection"]["image_area"] == 0, result)
    require(result["negative_block_reflection"]["order_two_distinct_images"] == 2, result)
    require(result["negative_block_reflection"]["order_three_distinct_images"] == 5, result)
    u = "1100"
    word = "0" + u + "1"
    result["zero_u_one_recursion"] = {
        "order": 3, "u": u, "word": word, "U_u": statistics(u)["U"],
        "U_word": statistics(word)["U"], "claimed_increment": 5,
        "actual_increment": statistics(word)["U"] - statistics(u)["U"],
    }
    require(result["zero_u_one_recursion"]["actual_increment"] == 4, result)
    return result


def trim(vector):
    result = list(vector)
    while result and result[-1] == 0:
        result.pop()
    return tuple(result)


def add_vectors(left, right, right_shift=0):
    result = [0] * max(len(left), len(right) + right_shift)
    for i, value in enumerate(left):
        result[i] += value
    for i, value in enumerate(right):
        result[i + right_shift] += value
    return trim(result)


@lru_cache(maxsize=None)
def ballot_inv(a, b):
    if a < 0 or b < 0 or a < b:
        return ()
    if b == 0:
        return (1,)
    return add_vectors(ballot_inv(a - 1, b), ballot_inv(a, b - 1), a)


def target_distribution(n, r):
    e = n - r
    displacement = 2 * n * e - e * (e - 1) // 2 - n * n
    return Counter({i - displacement: coefficient
                    for i, coefficient in enumerate(ballot_inv(n + r, e)) if coefficient})


def actual_distribution(n, r):
    return Counter((statistics(word)["U"],) for word in words(n) if depth(word) == r)


def depth_census(n):
    layer_rows = []
    for r in range(n + 1):
        actual = actual_distribution(n, r)
        target = Counter({(exponent,): coefficient
                          for exponent, coefficient in target_distribution(n, r).items()})
        require(actual == target, (n, r))
        layer_rows.append({"depth": r, "words": sum(actual.values()),
                           "U_marginal": rows(actual), "qballot_area_marginal": rows(target),
                           "equal": True})
    return {"order": n, "layers": layer_rows, "all_depth_layers_match_qballot_area": True}


def target_recurrence(n, r):
    lhs = target_distribution(n, r)
    rhs = Counter()
    branches = []
    if 0 <= r - 1 <= n - 1:
        rhs.update(shifted(target_distribution(n - 1, r - 1), 2 * r - 1))
        branches.append("down")
    if r <= n - 1:
        same = target_distribution(n - 1, r)
        rhs.update(shifted(same, 2 * r - 1))
        rhs.update(shifted(same, 2 * r))
        branches.append("same")
    if r + 1 <= n - 1:
        rhs.update(shifted(target_distribution(n - 1, r + 1), 2 * r))
        branches.append("up")
    require(lhs == rhs, (n, r, lhs, rhs))
    return {"order": n, "depth": r, "branches": branches,
            "shifts": {"down": 2 * r - 1, "same": [2 * r - 1, 2 * r], "up": 2 * r},
            "coefficient_sum": sum(lhs.values()),
            "minimum_exponent": min(lhs), "maximum_exponent": max(lhs)}


def u_recurrence(n, r):
    lhs = actual_distribution(n, r)
    rhs = Counter()
    if 0 <= r - 1 <= n - 1:
        rhs.update(shifted(actual_distribution(n - 1, r - 1), 2 * r - 1))
    if r <= n - 1:
        same = actual_distribution(n - 1, r)
        rhs.update(shifted(same, 2 * r - 1))
        rhs.update(shifted(same, 2 * r))
    if r + 1 <= n - 1:
        rhs.update(shifted(actual_distribution(n - 1, r + 1), 2 * r))
    require(lhs == rhs, (n, r))
    return {"order": n, "depth": r, "matches": True}


def marginal_census(n):
    paths = ballot_paths(n)
    area = Counter((area_ne(path),) for path in paths)
    u = Counter()
    v = Counter()
    for word in words(n):
        stat = statistics(word)
        u[stat["U"],] += 1
        v[stat["V"],] += 1
    require(area == u == v, n)
    return {"order": n, "paths": len(paths), "balanced_words": len(paths),
            "area_marginal": rows(area), "U_marginal": rows(u), "V_marginal": rows(v),
            "all_three_equal": True, "maximum_exponent": max(key[0] for key in area)}


def build_analysis():
    marginals = [marginal_census(n) for n in MARGINAL_ORDERS]
    depths = [depth_census(n) for n in DEPTH_ORDERS]
    for n in ROTATION_ORDERS:
        for word in words(n):
            rotation_certificate(word)
    target_replays = [target_recurrence(n, r) for n in RECURRENCE_ORDERS for r in range(1, n + 1)]
    u_replays = [u_recurrence(n, r) for n in range(2, 8) for r in range(1, n + 1)]
    return {
        "metadata": {
            "witness_kind": "oblomkov-depth-marginal-round224-v1",
            "round": 224, "section": 230, "date": "2026-12-10",
            "title": "Oblomkov U marginal by depth: exact structure and proof obligations",
            "published_sources": [
                "Alexei Oblomkov, arXiv:2609.11691v3, Section 10",
                "Lingxi Lu, Type-B q,t-Catalan numbers and binomial, Proposition 1.18",
                "Sergi Elizalde, arXiv:1406.1709, Introduction (classical bridge/ballot bijections)",
                "Sulzgruber-Thiel, arXiv:1609.03128, type B/C zeta maps",
            ],
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False,
        },
        "arbitrary_order_structure": {
            "depth_definition": "r(w)=-min_i h_i(w)",
            "unmatched_D_identity": "the tunnel-unmatched D count equals depth",
            "depth_zero": "r=0 exactly on ordinary Dyck words",
            "depth_n": "r=n exactly on 0^n 1^n",
            "left_rotation_depth": "r(Lw)=r(w)+1 if w_1=1 and r(w)-1 if w_1=0",
            "left_rotation_b_if_zero": "b(Lw)=(b_i+1)",
            "left_rotation_b_if_one": "b(Lw)=(b_2-1,...,b_n-1,0)",
            "U_rotation_formulas_proved_in_text": True,
            "target_qballot_recurrence_proved_in_text": True,
            "U_recurrence_proved": False,
            "conditional_reduction": "If the actual U strata satisfy the displayed two-step recurrence for every n,r, then every depth layer, and hence the total U marginal, equals the Type-B area marginal.",
        },
        "finite_marginal_censuses": marginals,
        "finite_depth_censuses": depths,
        "finite_target_recurrence_replays": target_replays,
        "finite_U_recurrence_replays": u_replays,
        "fixed_interface_counterexamples": counterexamples(),
        "evidence_summary": {
            "marginal_orders": list(MARGINAL_ORDERS),
            "paths_or_words_per_order": sum(row["paths"] for row in marginals),
            "marginal_total_objects_including_all_three_sides": 3 * sum(row["paths"] for row in marginals),
            "depth_orders": list(DEPTH_ORDERS),
            "depth_layer_count": sum(len(row["layers"]) for row in depths),
            "depth_words_checked": sum(sum(layer["words"] for layer in row["layers"]) for row in depths),
            "rotation_identity_orders": list(ROTATION_ORDERS),
            "rotation_identity_checks": sum(len(words(n)) for n in ROTATION_ORDERS),
            "target_recurrence_order_range": [2, 30],
            "target_recurrence_replay_count": len(target_replays),
            "target_recurrence_replays_sha256": digest(target_replays),
            "U_recurrence_replay_order_range": [2, 7],
            "U_recurrence_replay_count": len(u_replays),
            "finite_computation_is_not_general_proof": True,
            "marginal_remains_unresolved_for_general_n": True,
        },
        "scope_boundary": "No arbitrary-order U=area marginal, no natural area partner, no second exponent, and no complete target decomposition is claimed. Fixed zeta, tunnel, Nelson, block-reflection, and 0u1v candidates are rejected only in their explicitly tested forms.",
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    result = build_analysis()
    if args.verify:
        raw = WITNESS.read_bytes()
        saved = json.loads(raw)
        require(raw == canonical_bytes(saved), "noncanonical witness")
        require(saved == result, "independent content mismatch")
        print(f"verified {WITNESS}", file=sys.stderr)
        return
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
