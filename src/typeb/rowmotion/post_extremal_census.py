#!/usr/bin/env python3
"""Round 75: post-extremal census and strengthened stable-string bounds.

At size n^2-T_r-1, the fitted partitions of simple defect r are exactly
E_{n,r}-e_k for k=r+1,...,n.  Consequently p(r) pairwise disjoint layer-r
chains need max(0,p(r)-n+r) further modifications beyond Round 74's B_r.
The same correction applies to frozen hook continuation.

Explicit order-five and order-six chains settle the frozen augmented third
layer: its sharp modification counts are 17 and 14 respectively.  The finite
order-five lower bound is an exhaustive, target-free path enumeration, not a
solver call.  No arbitrary-order non-hook construction, C002 proof, natural
partner, complete target decomposition, or solution of the original problem
is claimed.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import stable_partition_defect_bound as sp
from typeb.rowmotion import triangular_layer_transport as tri

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_scope(n: int, r: int) -> None:
    sp.validate_order(n)
    require(type(r) is int and 1 <= r <= n - 2, (n, r))


def _simple_defect(n: int, partition: Partition) -> int:
    return dpr.defect_parameters(n, partition)["simple_defect"]


def post_extremal_vertices(n: int, r: int) -> tuple[Partition, ...]:
    """The explicit candidates E_{n,r}-e_k, k=r+1,...,n."""
    validate_scope(n, r)
    extremal = dtt.extremal_partition(n, r)
    out = []
    for k in range(r + 1, n + 1):
        row = list(extremal)
        row[k - 1] -= 1
        partition = tuple(part for part in row if part)
        dpr.validate_fitted(n, partition)
        require(sum(partition) == n * n - dtt.triangular(r) -1,
                (n, r, k, partition))
        require(_simple_defect(n, partition) == r, (n, r, k, partition))
        out.append(partition)
    require(len(out) == n - r and len(set(out)) == n - r, (n, r))
    return tuple(out)


def census_certificate(n: int, r: int,
                       fitted: list[Partition] | None = None) -> dict:
    """Exhaust one finite census; the arbitrary-order proof is Section 81."""
    validate_scope(n, r)
    vertices = gsp.fitted_strict_partitions(n) if fitted is None else fitted
    expected = post_extremal_vertices(n, r)
    size = n * n - dtt.triangular(r) - 1
    actual = tuple(partition for partition in vertices
                   if sum(partition) == size and _simple_defect(n, partition) == r)
    require(set(actual) == set(expected) and len(actual) == len(expected),
            (n, r, actual, expected))
    return {
        "n": n, "r": r, "size": size, "area": dtt.triangular(r) + 1,
        "old_defect_vertex_count": n - r,
        "vertices": [list(partition) for partition in expected],
        "exhaustive_fitted_census_matches": True,
    }


def strengthened_layer_bound(n: int, r: int) -> dict:
    validate_scope(n, r)
    base = sp.layer_bound(r)
    p = base["partition_count"]
    available = n - r
    correction = max(0, p - available)
    strengthened = base["layer_modification_lower_bound"] + correction
    T = dtt.triangular(r)
    A = base["largest_part_sum"]
    frozen_base = (T + 1) * (p - 1) + 1 - A
    return {
        "n": n, "r": r, "partition_count": p,
        "post_extremal_old_defect_vertices": available,
        "B_r": base["layer_modification_lower_bound"],
        "post_extremal_correction": correction,
        "B_r_plus": strengthened,
        "B_r_attainable_necessary_condition": n >= r + p,
        "frozen_delta_r": frozen_base,
        "frozen_delta_r_plus": frozen_base + correction,
    }


def _chain_certificate(n: int, label: Partition,
                       members: list[Partition]) -> dict:
    require(n in (5, 6) and label in ((3,), (2, 1)), (n, label))
    defects = [3] * len(members)
    string = dpr.string_defect_certificate(n, members, defects)
    require(string["target_string_compatible"], (n, label))
    formal = sp.stable_string_parameters(n, label)
    require((string["entry_size_v"], string["end_size_e"], string["length"]) ==
            (formal["entry_size"], formal["end_size"], formal["L"]),
            (n, label, string, formal))
    old_defects = [_simple_defect(n, member) for member in members]
    modified = [member for member, defect in zip(members, old_defects) if defect != 3]
    for member in members:
        word = gsp.path_from_partition(n, member)
        require(research.area(word) == n * n - sum(member), (n, member, word))
    return {
        "partition_label": list(label), "length": len(members),
        "entry": list(members[0]), "end": list(members[-1]),
        "vertices": [list(member) for member in members],
        "old_defects": old_defects,
        "modified_vertices": [list(member) for member in modified],
        "modification_count": len(modified),
        "formal_parameters": formal,
        "actual_paths_checked": True,
        "terms": string["actual_area_statistic_terms"],
    }


# Explicit target-free vertices.  No path search is needed to verify them.
ORDER_FIVE_CHAINS = {
    (3,): [
        (5, 3, 1), (6, 3, 1), (6, 4, 1), (6, 4, 2), (6, 4, 3),
        (6, 4, 3, 1), (6, 4, 3, 2), (7, 4, 3, 2), (8, 4, 3, 2),
        (9, 4, 3, 2), (9, 5, 3, 2), (9, 6, 3, 2), (9, 7, 3, 2),
        (9, 7, 4, 2),
    ],
    (2, 1): [
        (4, 3, 1), (4, 3, 2), (5, 3, 2), (6, 3, 2), (6, 3, 2, 1),
        (6, 4, 2, 1), (6, 5, 2, 1), (6, 5, 3, 1), (6, 5, 3, 2),
        (6, 5, 3, 2, 1), (6, 5, 4, 2, 1), (7, 5, 4, 2, 1),
        (8, 5, 4, 2, 1), (9, 5, 4, 2, 1), (9, 6, 4, 2, 1),
        (9, 6, 5, 2, 1),
    ],
}

ORDER_SIX_CHAINS = {
    (3,): [
        (4, 3, 2), (5, 3, 2), (6, 3, 2), (7, 3, 2), (8, 3, 2),
        (8, 3, 2, 1), (8, 4, 2, 1), (8, 5, 2, 1), (8, 6, 2, 1),
        (8, 6, 3, 1), (8, 6, 3, 2), (8, 6, 3, 2, 1),
        (8, 6, 4, 2, 1), (8, 6, 5, 2, 1), (8, 6, 5, 3, 1),
        (8, 6, 5, 4, 1), (8, 6, 5, 4, 2), (8, 6, 5, 4, 3),
        (8, 7, 5, 4, 3), (8, 7, 5, 4, 3, 1), (8, 7, 6, 4, 3, 1),
        (9, 7, 6, 4, 3, 1), (10, 7, 6, 4, 3, 1),
        (11, 7, 6, 4, 3, 1), (11, 8, 6, 4, 3, 1),
    ],
    (2, 1): [
        (4, 3, 1), (5, 3, 1), (6, 3, 1), (7, 3, 1), (8, 3, 1),
        (8, 4, 1), (8, 4, 2), (8, 5, 2), (8, 5, 3), (8, 5, 3, 1),
        (8, 5, 3, 2), (8, 5, 3, 2, 1), (8, 5, 4, 2, 1),
        (8, 5, 4, 3, 1), (8, 5, 4, 3, 2), (8, 6, 4, 3, 2),
        (8, 6, 4, 3, 2, 1), (8, 6, 5, 3, 2, 1),
        (8, 6, 5, 4, 2, 1), (8, 7, 5, 4, 2, 1),
        (8, 7, 6, 4, 2, 1), (8, 7, 6, 5, 2, 1),
        (9, 7, 6, 5, 2, 1), (10, 7, 6, 5, 2, 1),
        (11, 7, 6, 5, 2, 1), (11, 8, 6, 5, 2, 1),
        (11, 9, 6, 5, 2, 1),
    ],
}


def explicit_third_layer(n: int) -> dict:
    require(n in (5, 6), n)
    source = ORDER_FIVE_CHAINS if n == 5 else ORDER_SIX_CHAINS
    chains = {label: _chain_certificate(n, label, list(members))
              for label, members in source.items()}
    # JSON lists in the certificate are converted back to tuples for collision checks.
    member_sets = {label: {tuple(vertex) for vertex in row["vertices"]}
                   for label, row in chains.items()}
    require(not (member_sets[(3,)] & member_sets[(2, 1)]), (n, "new collision"))
    old = tri.augmented_chains(n)
    for label, vertices in member_sets.items():
        for index, chain in enumerate(old):
            require(not (vertices & set(chain)), (n, label, index, "old collision"))
    old_third = tri.canonical_chain(n, 3)
    old_modifications = sum(_simple_defect(n, member) != 3 for member in old_third)
    new_modifications = sum(row["modification_count"] for row in chains.values())
    total = old_modifications + new_modifications
    expected = 17 if n == 5 else 14
    require(total == expected, (n, total, expected))
    return {
        "n": n, "chains": {str(list(label)): row for label, row in chains.items()},
        "old_hook_modifications": old_modifications,
        "new_chain_modifications": new_modifications,
        "total_third_layer_modifications": total,
        "pairwise_disjoint_with_frozen_augmented_family": True,
        "explicit_paths_saturate_and_realize_formal_strings": True,
    }


def _bounded_internal_paths(n: int, label: Partition, budget: int) -> list[dict]:
    """All frozen-avoiding internal paths whose non-d3 vertex count is <=budget."""
    require(n == 5 and budget == 2, (n, budget))
    N = n * n
    target_size = N - dtt.triangular(3) - 1
    entry_size = sp.stable_string_parameters(n, label)["entry_size"]
    old = set().union(*(set(chain) for chain in tri.augmented_chains(n)))
    fitted = gsp.fitted_strict_partitions(n)
    children = {
        partition: [child for child in dpr.one_cell_covers(n, partition)
                    if child not in old and sum(child) <= target_size]
        for partition in fitted
    }
    out = []

    def visit(path: list[Partition], cost: int) -> None:
        current = path[-1]
        if sum(current) == target_size:
            out.append({"entry": path[0], "vertices": tuple(path), "cost": cost})
            return
        for child in children[current]:
            new_cost = cost + int(_simple_defect(n, child) != 3)
            if new_cost <= budget:
                visit(path + [child], new_cost)

    for entry in fitted:
        if sum(entry) != entry_size or entry in old:
            continue
        initial_cost = int(_simple_defect(n, entry) != 3)
        if initial_cost <= budget:
            visit([entry], initial_cost)
    return out


def order_five_sharpness() -> dict:
    """Exclude total 14,15,16 and supply the explicit total-17 construction."""
    n = 5
    paths = {label: _bounded_internal_paths(n, label, 2)
             for label in ((3,), (2, 1))}
    entry_counts = {}
    cost_counts = {}
    for label, rows in paths.items():
        entry_counts[str(list(label))] = {
            str(list(entry)): sum(row["entry"] == entry for row in rows)
            for entry in sorted({row["entry"] for row in rows})
        }
        cost_counts[str(list(label))] = {
            str(cost): count
            for cost, count in sorted(collections.Counter(
                row["cost"] for row in rows).items())
        }
    pair_count = 0
    for left in paths[(3,)]:
        left_vertices = set(left["vertices"])
        for right in paths[(2, 1)]:
            if (left["cost"] + right["cost"] <= 2 and
                    not (left_vertices & set(right["vertices"]))):
                pair_count += 1
    explicit = explicit_third_layer(5)
    require(explicit["total_third_layer_modifications"] == 17, explicit)
    return {
        "internal_extra_modification_budget": 2,
        "internal_path_counts": {str(list(label)): len(rows)
                                 for label, rows in paths.items()},
        "path_counts_by_entry": entry_counts,
        "path_counts_by_cost": cost_counts,
        "disjoint_pairs_with_at_most_two_internal_extra_modifications": pair_count,
        "B_3": 14,
        "B_3_plus": 15,
        "sharp_frozen_augmented_third_layer_modifications": 17,
        "explicit_construction": explicit,
        "enumeration_is_target_free_and_uses_no_solver": True,
    }


def formula_order_certificate(n: int) -> dict:
    sp.validate_order(n)
    rows = [strengthened_layer_bound(n, r) for r in range(1, n - 1)]
    return {
        "n": n, "layers": rows,
        "sum_B_r": sum(row["B_r"] for row in rows),
        "sum_B_r_plus": sum(row["B_r_plus"] for row in rows),
        "sum_frozen_delta_r": sum(row["frozen_delta_r"] for row in rows),
        "sum_frozen_delta_r_plus": sum(row["frozen_delta_r_plus"] for row in rows),
        "corrected_layers": [r for r in range(1, n - 1)
                             if rows[r - 1]["post_extremal_correction"]],
    }


def build_analysis(max_n: int = 8, formula_max_n: int = 60) -> dict:
    require(type(max_n) is int and 6 <= max_n <= 8, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 100,
            (max_n, formula_max_n))
    census = []
    for n in range(2, max_n + 1):
        fitted = gsp.fitted_strict_partitions(n)
        for r in range(1, n - 1):
            census.append(census_certificate(n, r, fitted))
    formulas = [formula_order_certificate(n) for n in range(2, formula_max_n + 1)]
    order_five = order_five_sharpness()
    order_six = explicit_third_layer(6)
    require(order_six["total_third_layer_modifications"] ==
            strengthened_layer_bound(6, 3)["B_r_plus"] == 14,
            order_six)
    return {
        "metadata": {
            "witness_kind": "post-extremal-census-round75-v1",
            "round": 75, "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/极值后一层与强化修改下界.md",
            "post_extremal_census": "E_{n,r}-e_k, k=r+1,...,n",
            "strengthened_layer_bound": "B_r+max(0,p(r)-n+r)",
            "frozen_layer_bound": "Delta_r+max(0,p(r)-n+r)",
            "order_five_frozen_third_layer_sharp_value": 17,
            "order_six_third_layer_sharp_value": 14,
            "arbitrary_order_nonhook_chains_constructed": False,
            "general_B_r_plus_proved_sharp": False,
            "C002_proved": False, "C002_disproved": False,
            "natural_area_partner_found": False,
            "complete_target_string_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_census_orders": [2, max_n],
            "formula_orders": [2, formula_max_n],
            "order_five_internal_extra_budget": 2,
            "explicit_chain_orders": [5, 6],
        },
        "detailed_census": census,
        "formula_orders": formulas,
        "order_five_sharpness": order_five,
        "order_six_explicit_third_layer": order_six,
        "summary": {
            "census_layers_checked": len(census),
            "fitted_vertices_exhausted": sum(len(gsp.fitted_strict_partitions(n))
                                             for n in range(2, max_n + 1)),
            "formula_orders_checked": [2, formula_max_n],
            "order_five_path_counts": order_five["internal_path_counts"],
            "order_five_sharp_modifications": 17,
            "order_six_sharp_modifications": 14,
            "arbitrary_order_nonhook_construction_claimed": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("detailed_census_orders", [None, None])[1]
    formula_maximum = generation.get("formula_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, formula_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--formula-max-n", type=int, default=60)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_n, args.formula_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
