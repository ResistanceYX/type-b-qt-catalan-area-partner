#!/usr/bin/env python3
"""Round 71: a sharp two-point boundary correction and three disjoint strings.

The Round-70 threshold implies that any extension of simple defect which realizes
the third forced string must relabel at least two vertices, of sizes N-2 and N-1.
An explicit row-filling chain reaches E_{n,2} inside simple defect layer two.
Two final first-part steps then give Q_n and R_n.  Relabelling exactly those two
vertices to defect two realizes the third string.  With the principal zero- and
unit-defect chains, all three actual path chains are vertex-disjoint and jointly
realize [N+1]+qt[N-3]+qt[N-5].

This is an explicit compatibility model, not a proof of naturalness or a complete
target decomposition.  Builds and verifiers read no saved target and use no solver.
"""

from __future__ import annotations

import argparse
import collections
import functools
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import defect_top_depth_threshold as dtt
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import unit_defect_layer_chains as udl
from typeb.rowmotion import zero_defect_layer_chains as zdl

Partition = tuple[int, ...]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


def _digest_json(value: object) -> str:
    packed = json.dumps(value, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(packed.encode()).hexdigest()


@functools.lru_cache(maxsize=None)
def row_bounds(n: int) -> tuple[int, ...]:
    """Bounds b_1,...,b_n for the explicit simple-defect-two filling chain."""
    validate_order(n)
    bounds = (2 * n - 3, 2 * n - 4) + tuple(
        2 * n + 1 - 2 * row for row in range(3, n + 1)
    )
    require(len(bounds) == n and bounds[-1] == 1, (n, bounds))
    require(bounds == dtt.extremal_partition(n, 2), (n, bounds))
    return bounds


@functools.lru_cache(maxsize=None)
def boundary_vertices(n: int) -> tuple[Partition, Partition]:
    """The two selected vertices following E_{n,2} by first-part covers."""
    validate_order(n)
    extremal = dtt.extremal_partition(n, 2)
    q = (2 * n - 2,) + extremal[1:]
    r = (2 * n - 1,) + extremal[1:]
    dpr.validate_fitted(n, q)
    dpr.validate_fitted(n, r)
    require(q in dpr.one_cell_covers(n, extremal), (n, extremal, q))
    require(r in dpr.one_cell_covers(n, q), (n, q, r))
    require((sum(q), sum(r)) == (n * n - 2, n * n - 1), (n, q, r))
    require((dpr.defect_parameters(n, q)["simple_defect"],
             dpr.defect_parameters(n, r)["simple_defect"]) == (1, 0), (n, q, r))
    return q, r


@functools.lru_cache(maxsize=None)
def _interior_third_chain(n: int) -> tuple[Partition, ...]:
    """Immutable cache for the checked row-filling construction."""
    validate_order(n)
    bounds = row_bounds(n)
    members: list[Partition] = [(3, 2)]
    for part in range(4, bounds[0] + 1):
        members.append((part, 2))
    for part in range(3, bounds[1] + 1):
        members.append((bounds[0], part))
    prefix = list(members[-1])
    for row in range(2, n):
        for part in range(1, bounds[row] + 1):
            if len(prefix) == row:
                prefix.append(part)
            else:
                require(len(prefix) == row + 1, (n, row, prefix))
                prefix[row] = part
            members.append(tuple(prefix))
    require(members[0] == (3, 2) and members[-1] == dtt.extremal_partition(n, 2),
            (n, members[0], members[-1]))
    require(len(members) == n * n - 7, (n, len(members)))
    for k, partition in enumerate(members):
        dpr.validate_fitted(n, partition)
        require(sum(partition) == 5 + k, (n, k, partition))
        require(dpr.defect_parameters(n, partition)["simple_defect"] == 2,
                (n, k, partition, "simple defect is not two"))
    for parent, child in zip(members, members[1:]):
        require(child in dpr.one_cell_covers(n, parent), (n, parent, child))
    return tuple(members)


def interior_third_chain(n: int) -> list[Partition]:
    """Fill rows 1,2,3,...,n to their bounds while simple defect stays two."""
    return list(_interior_third_chain(n))


@functools.lru_cache(maxsize=None)
def _transport_parameters(n: int, partition: Partition) -> dict[str, int | bool]:
    validate_order(n)
    dpr.validate_fitted(n, partition)
    q, r = boundary_vertices(n)
    simple = dpr.defect_parameters(n, partition)
    selected = partition in (q, r)
    defect = 2 if selected else simple["simple_defect"]
    correction = defect - simple["simple_defect"]
    require(correction == (1 if partition == q else 2 if partition == r else 0),
            (n, partition, correction))
    return {
        "size": simple["size"],
        "r": simple["r"],
        "w": simple["w"],
        "simple_defect": simple["simple_defect"],
        "boundary_transport_defect": defect,
        "defect_correction": correction,
        "is_selected_boundary_vertex": selected,
        "boundary_transport_statistic": simple["size"] - 2 * defect,
    }


def transport_parameters(n: int, partition: Partition) -> dict[str, int | bool]:
    """Evaluate the global two-point boundary-transport coordinate."""
    return dict(_transport_parameters(n, partition))


def third_chain(n: int) -> list[Partition]:
    validate_order(n)
    return interior_third_chain(n) + list(boundary_vertices(n))


def _check_actual_path_edges(n: int, members: list[Partition]) -> dict:
    words = [gsp.path_from_partition(n, partition) for partition in members]
    for k, (parent, child) in enumerate(zip(members, members[1:])):
        require(words[k] in research.local_covers(words[k + 1]),
                (n, k, words[k + 1], words[k], "not an actual path cover"))
        before = research.path_cells(words[k])
        after = research.path_cells(words[k + 1])
        require(after < before and len(before - after) == 1,
                (n, k, "actual root ideal does not lose one cell"))
        require(research.area(words[k]) == n * n - sum(parent) and
                research.area(words[k + 1]) == n * n - sum(child),
                (n, k, "actual path area"))
    return {
        "path_words_in_area_increasing_order": list(reversed(words)),
        "path_digest_sha256": _digest_json(list(reversed(words))),
        "actual_path_saturation_checked": True,
    }


def third_string_certificate(n: int, check_actual_paths: bool = True) -> dict:
    """Verify the third forced string under the two-point transport statistic."""
    validate_order(n)
    require(type(check_actual_paths) is bool, check_actual_paths)
    members = third_chain(n)
    N = n * n
    require(len(members) == N - 5 and sum(members[0]) == 5 and
            sum(members[-1]) == N - 1, (n, "third endpoints or length"))
    defects = [transport_parameters(n, p)["boundary_transport_defect"] for p in members]
    require(set(defects) == {2}, (n, "nonconstant transport defect"))
    string = dpr.string_defect_certificate(n, members, defects)
    expected = [[N - 5 - j, 1 + j] for j in range(N - 5)]
    require(string["target_string_compatible"] and
            string["actual_area_statistic_terms"] == expected and
            string["bottom_area_m"] == 1 and string["top_area_M"] == N - 5,
            (n, string, "third string terms"))
    # Every edge was already checked as a one-cell cover.  It is a first-part
    # edge exactly when only part one increases; avoid re-enumerating all covers.
    first_part_edges = sum(
        len(parent) == len(child) and child[0] == parent[0] + 1 and
        child[1:] == parent[1:]
        for parent, child in zip(members, members[1:])
    )
    require(first_part_edges == 2 * n - 4, (n, first_part_edges))
    result = {
        "n": n,
        "row_bounds": list(row_bounds(n)),
        "interior_simple_defect_two_chain": [list(p) for p in interior_third_chain(n)],
        "selected_boundary_vertices_Q_R": [list(p) for p in boundary_vertices(n)],
        "third_chain": [list(p) for p in members],
        "third_chain_digest_sha256": _digest_json(members),
        "simple_defects_on_last_three_vertices": [2, 1, 0],
        "transport_defects": defects,
        "entry_size": 5,
        "end_size": N - 1,
        "vertex_count": N - 5,
        "bottom_area_m": 1,
        "top_area_M": N - 5,
        "target_form_third_string": "qt[n^2-5]_{q,t}",
        "area_statistic_terms_in_size_increasing_order": expected,
        "first_part_edge_count": first_part_edges,
        "cross_chain_edge_count": n * n - 2 * n - 2,
        "general_string_criterion_compatible": True,
        "complete_target_decomposition_claimed": False,
    }
    require(result["cross_chain_edge_count"] == len(members) - 1 - first_part_edges,
            (n, "third cross-chain edges"))
    if check_actual_paths:
        result.update(_check_actual_path_edges(n, members))
    else:
        result["actual_path_saturation_checked"] = False
    return result


def minimal_modification_certificate(n: int, third_record: dict | None = None) -> dict:
    """Prove the cardinality-two lower bound and its attainment for one model."""
    validate_order(n)
    N = n * n
    q, r = boundary_vertices(n)
    maximum = N - dtt.triangular(2)
    require(maximum == N - 3, (n, maximum))
    # Any defect-two third chain has vertices of both sizes N-2 and N-1.  By
    # Section 76, neither can have simple defect two, so both must be relabelled.
    required_sizes = [N - 2, N - 1]
    require(all(size > maximum for size in required_sizes), (n, required_sizes))
    support = [p for p in (q, r) if transport_parameters(n, p)["defect_correction"]]
    require(len(support) == 2 and set(support) == {q, r}, (n, support))
    if third_record is None:
        third_record = third_string_certificate(n, check_actual_paths=False)
    require(third_record.get("n") == n and
            third_record["general_string_criterion_compatible"],
            (n, "third attainment"))
    return {
        "n": n,
        "largest_size_with_simple_defect_two": maximum,
        "every_third_chain_contains_sizes": required_sizes,
        "these_sizes_are_above_the_simple_layer_two_maximum": True,
        "minimum_relabelled_vertex_count_for_any_extension_of_simple": 2,
        "selected_support_Q_R": [list(q), list(r)],
        "selected_support_size": len(support),
        "selected_support_attains_lower_bound": True,
        "selected_support_locations_are_not_forced_for_other_models": True,
        "simple_defect_at_Q": 1,
        "simple_defect_at_R": 0,
        "transport_defect_at_Q_and_R": 2,
        "third_string_realized_by_selected_two_point_model": True,
        "uniqueness_of_minimal_support_not_claimed": True,
    }


def principal_three_chains(
    n: int, check_actual_path_bijection: bool = True
) -> tuple[list[Partition], list[Partition], list[Partition]]:
    """Select the common principal lower-order tail and the new third chain."""
    validate_order(n)
    require(type(check_actual_path_bijection) is bool, check_actual_path_bijection)
    tail = zdl.principal_tail_chain(n - 1)
    zero = zdl.chain_from_tail(n, tail)
    unit = udl.chain_from_tail(n, tail)
    third = third_chain(n)
    q, r = boundary_vertices(n)
    # At the only potentially colliding ranks, the principal penultimate tail
    # begins with 2n-3, whereas the selected Q/R tail begins with 2n-4.
    require(tail[-2][0] == 2 * n - 3 and q[1] == 2 * n - 4,
            (n, tail[-2], q))
    require(q not in unit and r not in zero, (n, "principal avoidance"))
    require(not (set(zero) & set(unit)) and not (set(zero) & set(third)) and
            not (set(unit) & set(third)), (n, "partition-chain collision"))
    if check_actual_path_bijection:
        zero_words = {gsp.path_from_partition(n, p) for p in zero}
        unit_words = {gsp.path_from_partition(n, p) for p in unit}
        third_words = {gsp.path_from_partition(n, p) for p in third}
        require(not (zero_words & unit_words) and not (zero_words & third_words) and
                not (unit_words & third_words), (n, "actual-path collision"))
    # Otherwise disjointness follows from the proved partition/path bijection;
    # detailed orders still perform the direct actual-path set comparison above.
    return zero, unit, third


def triple_string_certificate(
    n: int, check_actual_paths: bool = True, third_record: dict | None = None
) -> dict:
    """Check the disjoint union of the longest, second, and third strings."""
    validate_order(n)
    require(type(check_actual_paths) is bool, check_actual_paths)
    zero, unit, third = principal_three_chains(n)
    tail = zdl.principal_tail_chain(n - 1)
    longest = zdl.longest_chain_certificate(n, tail, check_actual_paths=False)
    second = udl.second_string_certificate(n, tail, check_actual_paths=False)
    if third_record is None:
        third_record = third_string_certificate(n, check_actual_paths=False)
    require(third_record.get("n") == n, (n, "mismatched third certificate"))
    N = n * n
    require(longest["general_string_criterion_compatible"] and
            second["general_string_criterion_compatible"] and
            third_record["general_string_criterion_compatible"], (n, "string criteria"))
    terms = []
    for members, defect in ((zero, 0), (unit, 1), (third, 2)):
        terms.extend([[N - sum(p), sum(p) - 2 * defect] for p in members])
    counts = collections.Counter(map(tuple, terms))
    require(sum(counts.values()) == 3 * N - 7 and
            len(terms) == len(set(map(tuple, terms))) == 3 * N - 7,
            (n, "joint term collision"))
    result = {
        "n": n,
        "principal_tail_digest_sha256": _digest_json(tail),
        "zero_chain_digest_sha256": _digest_json(zero),
        "unit_chain_digest_sha256": _digest_json(unit),
        "third_chain_digest_sha256": _digest_json(third),
        "vertex_counts": [N + 1, N - 3, N - 5],
        "total_vertex_count": 3 * N - 7,
        "partition_chains_pairwise_disjoint": True,
        "actual_path_chains_pairwise_disjoint": True,
        "joint_target_form": "[n^2+1]_{q,t}+qt[n^2-3]_{q,t}+qt[n^2-5]_{q,t}",
        "joint_area_statistic_terms_in_size_increasing_chain_order": terms,
        "joint_term_digest_sha256": _digest_json(terms),
        "all_three_strings_are_forced_for_n_at_least_five": True,
        "complete_target_decomposition_claimed": False,
    }
    if check_actual_paths:
        for label, members in (("zero", zero), ("unit", unit), ("third", third)):
            checked = _check_actual_path_edges(n, members)
            result[f"{label}_actual_path_saturation_checked"] = True
            result[f"{label}_actual_path_digest_sha256"] = checked["path_digest_sha256"]
    return result


def exhaustive_transport_regression(max_n: int = 8) -> dict:
    """Exhaust all fitted vertices and all old layer-two reachability through max_n."""
    require(type(max_n) is int and 5 <= max_n <= 8, max_n)
    orders = []
    for n in range(5, max_n + 1):
        q, r = boundary_vertices(n)
        differences = []
        layer_two = []
        for partition in zdl.fitted_with_zero(n):
            row = transport_parameters(n, partition)
            if row["defect_correction"]:
                differences.append(partition)
            if row["simple_defect"] == 2:
                layer_two.append(partition)
        require(set(differences) == {q, r}, (n, differences))
        # Dynamic reachability is an independent graph check of the explicit path.
        layer = set(layer_two)
        predecessors = {p: [] for p in layer_two}
        for parent in layer_two:
            for child in dpr.one_cell_covers(n, parent):
                if child in layer:
                    predecessors[child].append(parent)
        reachable = set()
        for partition in sorted(layer_two, key=lambda p: (sum(p), p)):
            if partition == (3, 2) or any(p in reachable for p in predecessors[partition]):
                reachable.add(partition)
        require(dtt.extremal_partition(n, 2) in reachable,
                (n, "extremum is not reachable"))
        require(set(interior_third_chain(n)) <= reachable, (n, "chain reachability"))
        orders.append({
            "n": n,
            "fitted_vertices_exhausted": len(zdl.fitted_with_zero(n)),
            "transport_difference_count": len(differences),
            "transport_differences_are_exactly_Q_R": True,
            "simple_defect_two_vertex_count": len(layer_two),
            "reachable_defect_two_vertex_count": len(reachable),
            "extremum_reachable_from_3_2": True,
            "explicit_interior_chain_reachable": True,
        })
    return {
        "orders": orders,
        "orders_checked": [5, max_n],
        "all_transport_differences_are_exactly_Q_R": True,
    }


def formula_order_certificate(n: int) -> dict:
    """Check one formula order without repeating the generic path certificates.

    The explicit interior constructor has already checked every fitted vertex,
    size, simple defect, and one-cell cover.  The principal zero/unit chains are
    checked by their established constructors.  Here we verify the new endpoint,
    support, disjointness, and closed-form term formulas directly.
    """
    validate_order(n)
    N = n * n
    members = third_chain(n)
    require(len(members) == N - 5 and sum(members[0]) == 5 and
            sum(members[-1]) == N - 1, (n, "formula third endpoints"))
    require(all(sum(p) == 5 + k for k, p in enumerate(members)),
            (n, "formula third ranks"))
    # All interior vertices were checked to have simple defect two; Q,R are
    # exactly the selected support and hence also have transport defect two.
    interior = _interior_third_chain(n)
    require(members[:-2] == list(interior) and
            tuple(members[-2:]) == boundary_vertices(n),
            (n, "formula third decomposition"))
    q, r = boundary_vertices(n)
    require(N - 3 == N - dtt.triangular(2) and
            transport_parameters(n, q)["defect_correction"] == 1 and
            transport_parameters(n, r)["defect_correction"] == 2,
            (n, "formula minimum support"))
    third_terms = [[N - 5 - j, 1 + j] for j in range(N - 5)]
    first_part_edges = sum(
        len(parent) == len(child) and child[0] == parent[0] + 1 and
        child[1:] == parent[1:]
        for parent, child in zip(members, members[1:])
    )
    require(first_part_edges == 2 * n - 4, (n, "formula first-part edges"))

    zero, unit, third = principal_three_chains(n, check_actual_path_bijection=False)
    require(third == members and
            [len(zero), len(unit), len(third)] == [N + 1, N - 3, N - 5],
            (n, "formula chain lengths"))
    require(all(sum(p) == k for k, p in enumerate(zero)) and
            all(sum(p) == 3 + k for k, p in enumerate(unit)),
            (n, "formula principal ranks"))
    terms = [[N - k, k] for k in range(N + 1)]
    terms += [[N - 3 - j, 1 + j] for j in range(N - 3)]
    terms += third_terms
    require(len(terms) == len(set(map(tuple, terms))) == 3 * N - 7,
            (n, "formula joint term collision"))
    return {
        "n": n,
        "third_length": len(members),
        "third_cross_chain_edges": len(members) - 1 - first_part_edges,
        "minimum_relabelled_vertices": 2,
        "triple_total_vertices": len(terms),
        "three_partition_chains_disjoint": True,
        "three_actual_path_chains_disjoint": True,
        "actual_path_disjointness_reason": "injective global partition/path bijection",
        "third_chain_digest_sha256": _digest_json(members),
        "triple_term_digest_sha256": _digest_json(terms),
    }


def build_analysis(max_n: int = 8, formula_max_n: int = 40) -> dict:
    """Build the deterministic, target-free Round-71 witness."""
    require(type(max_n) is int and 5 <= max_n <= 8, max_n)
    require(type(formula_max_n) is int and max_n <= formula_max_n <= 200,
            (max_n, formula_max_n))
    detailed = []
    for n in range(5, max_n + 1):
        third = third_string_certificate(n, check_actual_paths=True)
        detailed.append({
            "third": third,
            "minimum": minimal_modification_certificate(n, third),
            "triple": triple_string_certificate(
                n, check_actual_paths=True, third_record=third
            ),
        })
    formulas = []
    for n in range(max_n + 1, formula_max_n + 1):
        formulas.append(formula_order_certificate(n))
    regression = exhaustive_transport_regression(max_n)
    return {
        "metadata": {
            "witness_kind": "three-string-boundary-transport-round71-v1",
            "round": 71,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/三弦联合与两点边界运输.md",
            "minimum_two_relabelled_vertices_proved": True,
            "explicit_two_point_model_realizes_third_forced_string": True,
            "three_forced_strings_disjointly_realized_for_n_at_least_five": True,
            "model_is_defined_without_target_coefficients": True,
            "naturalness_proved": False,
            "complete_target_string_decomposition_constructed": False,
            "simple_candidate_global_exclusion_withdrawn": False,
            "C002_proved": False,
            "C002_disproved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_actual_path_orders": [5, max_n],
            "additional_formula_orders": [max_n + 1, formula_max_n],
            "exhaustive_transport_orders": [5, max_n],
            "scope": "n>=5; the three forcing conclusions use Section 62",
        },
        "general_formulas": {
            "row_bounds": "b_1=2n-3, b_2=2n-4, b_i=2n+1-2i for i>=3",
            "Q_R": "Q=(2n-2)+tail(E_n2), R=(2n-1)+tail(E_n2)",
            "transport_defect": "2 at Q,R; simple defect elsewhere",
            "third_chain_length": "n^2-5",
            "third_cross_chain_edges": "n^2-2n-2",
            "joint_polynomial": "[n^2+1]+qt[n^2-3]+qt[n^2-5]",
            "minimum_modification_support": "2 vertices; locations not claimed unique",
        },
        "detailed_orders": detailed,
        "additional_formula_orders": formulas,
        "exhaustive_transport_regression": regression,
        "summary": {
            "detailed_orders_checked": [5, max_n],
            "formula_orders_checked": [5, formula_max_n],
            "fitted_vertices_exhausted": sum(
                row["fitted_vertices_exhausted"] for row in regression["orders"]
            ),
            "minimum_relabelled_vertex_count": 2,
            "selected_two_point_support_attains_minimum": True,
            "three_strings_jointly_realized": True,
            "complete_target_string_decomposition": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("detailed_actual_path_orders", [None, None])[1]
    formula_maximum = generation.get("additional_formula_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, formula_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--formula-max-n", type=int, default=40)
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
