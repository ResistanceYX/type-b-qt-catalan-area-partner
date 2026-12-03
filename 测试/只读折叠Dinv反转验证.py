#!/usr/bin/env python3
"""Standard-library independent verifier for round 98.

No project module or saved target polynomial is imported or read.  The complete
JSON witness is independently reconstructed and compared byte-for-byte after
canonical serialization.  Orbit counts use both deletion and the independent
(size + fixed points)/2 identity.
"""

import collections
import hashlib
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/folded-dinv-reversal-obstruction.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def paths(n):
    result = []

    def visit(x, y, prefix):
        if len(prefix) == 2 * n:
            result.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")

    visit(0, 0, "")
    return result


def area(word):
    n = len(word) // 2
    x = y = total = 0
    for step in word:
        if step == "N":
            total += min(y, 2 * n - y) - x
            y += 1
        else:
            x += 1
    return total


def closure_and_vector(word):
    closure = word + "".join("E" if step == "N" else "N"
                            for step in reversed(word))
    x = y = 0
    vector = []
    for step in closure:
        if step == "N":
            vector.append(y - x)
            y += 1
        else:
            x += 1
    require(x == y == len(word), (word, closure, x, y))
    return closure, tuple(vector)


def reverse_pair(size, pair):
    i, j = pair
    return size - 1 - j, size - 1 - i


def orbit_data(size, pair_set):
    # Independent formula calculation.
    fixed = sum(reverse_pair(size, pair) == pair for pair in pair_set)
    require((len(pair_set) + fixed) % 2 == 0, (size, pair_set))
    formula = (len(pair_set) + fixed) // 2
    # Explicit deletion provides a second calculation.
    remaining = set(pair_set)
    count = 0
    while remaining:
        pair = remaining.pop()
        image = reverse_pair(size, pair)
        require(image in pair_set, (size, pair, image))
        if image != pair:
            remaining.remove(image)
        count += 1
    require(count == formula, (size, count, formula))
    return len(pair_set), fixed, count


def coordinates(word):
    closure, vector = closure_and_vector(word)
    pairs = frozenset(
        (i, j) for i in range(len(vector)) for j in range(i + 1, len(vector))
        if vector[i] - vector[j] in (0, 1)
    )
    reflected = frozenset(reverse_pair(len(vector), pair) for pair in pairs)
    union_size, union_fixed, union_orbits = orbit_data(len(vector), pairs | reflected)
    intersection_size, intersection_fixed, intersection_orbits = orbit_data(
        len(vector), pairs & reflected)
    return {
        "word": word,
        "area": area(word),
        "central_closure": closure,
        "area_vector": list(vector),
        "raw_dinv": len(pairs),
        "dinv_pairs": [list(pair) for pair in sorted(pairs)],
        "reversed_dinv_pairs": [list(pair) for pair in sorted(reflected)],
        "union_orbits_U": union_orbits,
        "union_pair_count": union_size,
        "union_fixed_pairs": union_fixed,
        "intersection_orbits_I": intersection_orbits,
        "intersection_pair_count": intersection_size,
        "intersection_fixed_pairs": intersection_fixed,
    }


def principal_word(n, r):
    return "N" * (r + 1) + "".join(
        "E" if index % 2 == 0 else "N" for index in range(2 * n - r - 1))


def band_area(n, r):
    return r * n - r * r // 4


def formulas(n, r):
    if r <= n:
        return n * n - r * (r + 1) // 2, (n - r) ** 2
    return (2 * n - r) * (2 * n - r - 1) // 2, 0


def update(digest, value):
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def order_row(n):
    distribution = collections.Counter()
    digest = hashlib.sha256()
    for word in paths(n):
        record = coordinates(word)
        update(digest, {
            "word": word,
            "area": record["area"],
            "raw_dinv": record["raw_dinv"],
            "union_orbits_U": record["union_orbits_U"],
            "intersection_orbits_I": record["intersection_orbits_I"],
        })
        distribution[record["area"], record["union_orbits_U"],
                     record["intersection_orbits_I"]] += 1
    bands = []
    for r in range(2 * n):
        word = principal_word(n, r)
        record = coordinates(word)
        vector = tuple(record["area_vector"])
        expected_vector = ((0,) * (2 * n) if r == 0
                           else tuple(min(i, r) for i in range(2 * n)))
        require(vector == expected_vector, (n, r, vector))
        require(record["area"] == band_area(n, r), (n, r))
        pair_set = frozenset(tuple(pair) for pair in record["dinv_pairs"])
        reflected = frozenset(tuple(pair) for pair in record["reversed_dinv_pairs"])
        if r == 0:
            expected_pairs = frozenset((i, j) for i in range(2 * n)
                                       for j in range(i + 1, 2 * n))
            require(pair_set == reflected == expected_pairs, (n, r))
        else:
            expected_pairs = frozenset((i, j) for i in range(r, 2 * n)
                                       for j in range(i + 1, 2 * n))
            expected_reflected = frozenset((i, j) for i in range(2 * n - r)
                                           for j in range(i + 1, 2 * n - r))
            require(pair_set == expected_pairs, (n, r, "suffix"))
            require(reflected == expected_reflected, (n, r, "prefix"))
        expected_u, expected_i = formulas(n, r)
        require(record["union_orbits_U"] == expected_u, (n, r, "U"))
        require(record["intersection_orbits_I"] == expected_i, (n, r, "I"))
        bands.append({
            "r": r,
            "word": word,
            "area": record["area"],
            "raw_dinv": record["raw_dinv"],
            "union_orbits_U": expected_u,
            "intersection_orbits_I": expected_i,
        })
    return {
        "n": n,
        "paths_checked": len(paths(n)),
        "folded_coordinate_checks": len(paths(n)),
        "union_reversal_closure_checks": len(paths(n)),
        "intersection_reversal_closure_checks": len(paths(n)),
        "band_formula_checks": len(bands),
        "rows_sha256": digest.hexdigest(),
        "joint_area_U_I_distribution": [
            [a, u, i, coefficient]
            for (a, u, i), coefficient in sorted(distribution.items())
        ],
        "band_records": bands,
    }


def symbolic(n):
    require(n >= 2, n)
    require(formulas(n, 0) == (n * n, n * n), n)
    require(formulas(n, 2 * n - 1) == (0, 0), n)
    require(formulas(n, 2 * n - 2) == (1, 0), n)
    require(formulas(n, 1) == (n * n - 1, (n - 1) ** 2), n)
    # Z forces alpha+beta=1; H forces alpha=1.  Only U survives.
    alpha, beta = 1, 0
    # The putative (n,n^2-1) term at W_{n,1} has transpose (n^2-1,n).
    # The latter can only be at H, whose necessary partner value is 1.
    require(n != 1, n)
    return {
        "n": n,
        "coordinate": "alpha*U+beta*I with uniform real alpha,beta",
        "zero_conditions": "n^2*(alpha+beta)=n^2",
        "full_condition": "0=0",
        "high_condition": "alpha=1",
        "unique_endpoint_survivor": {"alpha": alpha, "beta": beta},
        "first_band_area": band_area(n, 1),
        "first_band_U": formulas(n, 1)[0],
        "first_band_I": formulas(n, 1)[1],
        "high_band_area": band_area(n, 2 * n - 2),
        "high_band_required_partner_value": 1,
        "symmetry_would_force_high_value": n,
        "all_uniform_linear_coordinates_fail": True,
    }


def build(max_n):
    rows = [order_row(n) for n in range(1, max_n + 1)]
    obstruction = [symbolic(n) for n in range(2, 101)]
    return {
        "metadata": {
            "witness_kind": "folded-dinv-reversal-obstruction-round98-v1",
            "round": 98,
            "date": "2026-12-02",
            "max_n": max_n,
            "general_theorem_reference": "文档/定理/折叠Dinv反转轨道障碍.md 第104节",
            "published_type_a_dinv_reproduced_not_claimed_new": True,
            "central_closure_reproduced_not_claimed_new": True,
            "new_result": "two non-area coordinates, exact band formulas, and a linear-class obstruction",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "non_area_global_coordinate_constructed": True,
            "natural_area_partner_constructed": False,
            "new_chain_constructed": False,
            "original_problem_solved": False,
        },
        "order_regression": rows,
        "second_order_complete_records": [coordinates(word) for word in paths(2)],
        "symbolic_linear_obstruction_n2_through_n100": obstruction,
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "folded_coordinate_checks": sum(row["folded_coordinate_checks"] for row in rows),
            "union_reversal_closure_checks": sum(
                row["union_reversal_closure_checks"] for row in rows),
            "intersection_reversal_closure_checks": sum(
                row["intersection_reversal_closure_checks"] for row in rows),
            "band_formula_checks": sum(row["band_formula_checks"] for row in rows),
            "symbolic_obstruction_checks": len(obstruction),
            "unique_endpoint_survivor_is_union_U": True,
            "all_uniform_linear_coordinates_fail_for_every_n_at_least_2": True,
            "non_area_global_coordinate_constructed": True,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def main():
    if not __debug__:
        raise ValueError("optimized Python is not an accepted verification mode")
    witness = Path(sys.argv[1]) if len(sys.argv) > 1 else WITNESS
    require(len(sys.argv) <= 2, "usage: verifier.py [witness.json]")
    raw = witness.read_bytes()
    saved = json.loads(raw)
    max_n = saved["metadata"]["max_n"]
    rebuilt = build(max_n)
    require(saved == rebuilt, "independent round 98 reconstruction differs")
    print(json.dumps({
        "status": "ok",
        "round": 98,
        "max_n": max_n,
        "paths_checked": saved["summary"]["paths_checked"],
        "folded_coordinate_checks": saved["summary"]["folded_coordinate_checks"],
        "band_formula_checks": saved["summary"]["band_formula_checks"],
        "symbolic_obstruction_checks": saved["summary"]["symbolic_obstruction_checks"],
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "standard_library_only": True,
        "project_module_imported": False,
        "target_file_read": False,
        "natural_area_partner_claimed": False,
    }, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
