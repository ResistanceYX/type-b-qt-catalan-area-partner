#!/usr/bin/env python3
"""Round 70: sharp simple-defect size thresholds and the third-string obstruction.

For 0<=d<n, every fitted partition with simple defect d has size at most
n^2-d(d+1)/2.  Equality holds only at an explicit fitted partition E_{n,d}.
Consequently a simple-defect-d target-form string must have bottom area at least
T_d.  The Round-56 third forced string has (d,m)=(2,1), while its required end
size n^2-1 exceeds the layer maximum n^2-3; hence simple cannot realize it.

The target remains forced and other statistics are not excluded.  Builds and
verifiers read no target and call no solver.  Finite enumeration only regresses
the arbitrary-order Section 76 proof and never claims a complete decomposition.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import defect_preserving_rewiring as dpr
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import zero_defect_layer_chains as zdl

Partition = tuple[int, ...]
VerificationError = dpr.VerificationError
require = dpr.require


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def triangular(d: int) -> int:
    require(type(d) is int and d >= 0, d)
    return d * (d + 1) // 2


def validate_defect(n: int, d: int) -> None:
    validate_order(n)
    require(type(d) is int and 0 <= d < n, (n, d))


def extremal_partition(n: int, d: int) -> Partition:
    """The unique maximum-size fitted partition of simple defect d<n."""
    validate_defect(n, d)
    partition = tuple(
        2 * n - d - row - 1 if row < d else 2 * n - 1 - 2 * row
        for row in range(n)
    )
    require(all(part > 0 for part in partition), (n, d, partition, "nonpositive part"))
    require(all(partition[i] > partition[i + 1] for i in range(n - 1)),
            (n, d, partition, "not strict"))
    dpr.validate_fitted(n, partition)
    return partition


def _bound_certificate(n: int, partition: Partition, row: dict[str, int]) -> dict:
    """Replay Section 76 without crossing the actual/padded-row boundary."""
    validate_order(n)
    d = row["simple_defect"]
    validate_defect(n, d)
    ell = len(partition)
    delta = tuple(2 * n - 1 - 2 * i for i in range(n))
    padded = partition + (0,) * (n - ell)
    deficiencies = tuple(delta[i] - padded[i] for i in range(n))
    require(all(value >= 0 for value in deficiencies),
            (n, partition, deficiencies, "negative deficiency"))
    require(deficiencies[0] == row["w"], (n, partition, "first deficiency"))

    # Actual adjacent rows satisfy the sawtooth recurrence.  The transition
    # from row ell to the first padded zero is deliberately not included.
    for i in range(ell - 1):
        require(deficiencies[i + 1] >= deficiencies[i] - 1,
                (n, partition, i, deficiencies, "actual-row recurrence"))
    r, w = row["r"], row["w"]
    for i in range(ell):
        require(deficiencies[i] >= w - i,
                (n, partition, i, deficiencies[i], "actual-row lower bound"))
    for i in range(ell, n):
        require(padded[i] == 0 and deficiencies[i] == delta[i],
                (n, partition, i, "padded staircase deficiency"))
    missing_tail = sum(deficiencies[ell:])
    require(missing_tail == (n - ell) ** 2,
            (n, partition, missing_tail, "padded-tail square"))

    size = row["size"]
    area = n * n - size
    require(area == sum(deficiencies), (n, partition, "deficiency sum"))
    branch_bound = 0
    branch_details: dict[str, int | str] = {}
    if w <= r:
        # Here d=w<n, so the missing-row comparison in (76.4) is valid.
        require(d == w and w < n, (n, partition, "w-led scope"))
        for i, value in enumerate(deficiencies):
            require(value >= w - i,
                    (n, partition, i, value, "w<n all-row lower bound"))
        branch_bound = triangular(w)
        require(area >= branch_bound, (n, partition, "w-led bound"))
        proof_case = "w<=r: actual/padded rows give area>=T_w=T_d"
    else:
        require(d == r and w >= r + 1, (n, partition, "r-led parameters"))
        if ell >= r + 1:
            prefix = sum(w - i for i in range(r + 1))
            relaxed = triangular(r + 1)
            require(area >= prefix >= relaxed > triangular(r),
                    (n, partition, area, prefix, relaxed, "long actual prefix"))
            branch_bound = prefix
            branch_details = {"prefix_lower_bound": prefix,
                              "triangular_relaxed_bound": relaxed}
            proof_case = "r<w, ell>=r+1: area>=prefix>=T_(r+1)>T_r"
        else:
            actual_prefix = sum(w - i for i in range(ell))
            actual_relaxed = ell * (r + 1) - ell * (ell - 1) // 2
            require(actual_prefix >= actual_relaxed,
                    (n, partition, actual_prefix, actual_relaxed, "short actual prefix"))
            branch_bound = actual_relaxed + (n - ell) ** 2
            x = r - ell
            y = n - r
            gap = y * y + 2 * x * y + ell + x * (x - 1) // 2
            require(x >= 0 and y >= 1 and
                    branch_bound - triangular(r) == gap > 0,
                    (n, partition, branch_bound, gap, "short-branch strict gap"))
            require(area >= branch_bound,
                    (n, partition, area, branch_bound, "short-branch bound"))
            branch_details = {"x_r_minus_ell": x, "y_n_minus_r": y,
                              "B_ell": branch_bound, "strict_gap": gap}
            proof_case = "r<w, ell<=r: area>=B(ell)>T_r"

    expected_maximum = n * n - triangular(d)
    equality = size == expected_maximum
    require(size <= expected_maximum, (n, partition, size, expected_maximum))
    extremal = extremal_partition(n, d)
    require((partition == extremal) == equality,
            (n, partition, extremal, size, "unique equality"))
    if equality:
        expected_deficiencies = tuple(d - i if i < d else 0 for i in range(n))
        require(deficiencies == expected_deficiencies,
                (n, partition, deficiencies, expected_deficiencies, "equality rows"))
    return {
        "partition": list(partition),
        "simple_defect": d,
        "size": size,
        "area": area,
        "maximum_size_for_this_defect": expected_maximum,
        "minimum_area_for_this_defect": triangular(d),
        "proof_case": proof_case,
        "actual_part_count_ell": ell,
        "actual_adjacent_recurrences_checked": max(ell - 1, 0),
        "padded_zero_rows_checked": n - ell,
        "padded_tail_area": missing_tail,
        "branch_lower_bound": branch_bound,
        "branch_details": branch_details,
        "row_deficiencies": list(deficiencies),
        "size_bound_satisfied": True,
        "is_unique_equality_partition": equality,
    }


def defect_size_certificate(n: int, partition: Partition) -> dict:
    validate_order(n)
    dpr.validate_fitted(n, partition)
    row = dpr.defect_parameters(n, partition)
    return _bound_certificate(n, partition, row)


def threshold_certificate(n: int, d: int) -> dict:
    """Validate the explicit equality partition on both partition and path sides."""
    validate_defect(n, d)
    partition = extremal_partition(n, d)
    certificate = defect_size_certificate(n, partition)
    N = n * n
    require(certificate["is_unique_equality_partition"] and
            certificate["size"] == N - triangular(d) and
            certificate["area"] == triangular(d),
            (n, d, certificate, "extremal threshold"))
    word = gsp.path_from_partition(n, partition)
    require(research.area(word) == triangular(d),
            (n, d, word, research.area(word), "actual path area"))
    return {
        "n": n,
        "d": d,
        "extremal_partition": list(partition),
        "size": certificate["size"],
        "area": certificate["area"],
        "maximum_size_formula": "n^2-d(d+1)/2",
        "unique_equality_partition": True,
        "actual_path_word": word,
        "actual_path_area_checked": True,
        "bound_applies_only_for_d_less_than_n": True,
    }


def endpoint_necessity(n: int, d: int, m: int) -> dict:
    """Check the necessary bottom/entry thresholds for a formal simple string."""
    validate_defect(n, d)
    require(type(m) is int and 0 <= m <= n * n, (n, d, m))
    N = n * n
    entry_size = m + 2 * d
    end_size = N - m
    top_area = N - entry_size
    length = top_area - m + 1
    require(length >= 1 and 0 <= entry_size <= end_size <= N,
            (n, d, m, entry_size, end_size, length, "invalid formal string"))
    threshold = triangular(d)
    bottom_passes = m >= threshold
    entry_passes = entry_size >= threshold
    require(not bottom_passes or entry_passes,
            (n, d, m, "entry threshold should be implied by bottom threshold"))
    return {
        "n": n,
        "constant_simple_defect": d,
        "bottom_area_m": m,
        "entry_size_v": entry_size,
        "end_size_e": end_size,
        "top_area_M": top_area,
        "string_length_L": length,
        "minimum_bottom_area_T_d": threshold,
        "maximum_end_size_for_defect": N - threshold,
        "bottom_threshold_passes": bottom_passes,
        "entry_threshold_passes": entry_passes,
        "actual_saturated_chain_possible_under_theorem_76_4": bottom_passes,
        "passing_is_not_an_existence_construction": True,
    }


def third_string_obstruction(n: int) -> dict:
    """Exclude a simple realization of the Round-56 third forced string."""
    require(type(n) is int and n >= 5, n)
    N = n * n
    endpoint = endpoint_necessity(n, 2, 1)
    require(not endpoint["bottom_threshold_passes"] and
            endpoint["end_size_e"] == N - 1 and
            endpoint["maximum_end_size_for_defect"] == N - 3,
            (n, endpoint, "third-string endpoint obstruction"))
    return {
        "n": n,
        "round56_forced_parameters_m_M_L": [1, N - 5, N - 5],
        "required_constant_simple_defect": 2,
        "required_end_size": N - 1,
        "largest_size_with_simple_defect_two": N - 3,
        "end_size_shortfall": 2,
        "required_bottom_area_at_least": 3,
        "actual_bottom_area": 1,
        "simple_actual_path_realization_exists": False,
        "target_parameter_is_still_forced": True,
        "this_is_not_a_target_polynomial_contradiction": True,
        "other_statistics_and_rewirings_are_not_excluded": True,
    }


def threshold_regression(max_n: int = 8) -> dict:
    """Exhaust every fitted partition through n=8 for all in-scope defects d<n."""
    require(type(max_n) is int and 2 <= max_n <= 8, max_n)
    orders = []
    for n in range(2, max_n + 1):
        groups = [{"d": d, "maximum_size": -1, "maximizers": [],
                   "vertices_checked": 0} for d in range(n)]
        in_scope = 0
        out_of_scope = 0
        for partition in zdl.fitted_with_zero(n):
            row = dpr.defect_parameters(n, partition)
            d = row["simple_defect"]
            if d >= n:
                out_of_scope += 1
                continue
            certificate = _bound_certificate(n, partition, row)
            in_scope += 1
            group = groups[d]
            group["vertices_checked"] += 1
            if row["size"] > group["maximum_size"]:
                group["maximum_size"] = row["size"]
                group["maximizers"] = [partition]
            elif row["size"] == group["maximum_size"]:
                group["maximizers"].append(partition)
            require(certificate["size_bound_satisfied"], (n, partition, "bound regression"))
        records = []
        for d, group in enumerate(groups):
            extremal = extremal_partition(n, d)
            require(group["maximum_size"] == n * n - triangular(d),
                    (n, d, group["maximum_size"], "maximum size"))
            require(group["maximizers"] == [extremal],
                    (n, d, group["maximizers"], extremal, "unique maximizer"))
            records.append({
                "d": d,
                "vertices_checked": group["vertices_checked"],
                "maximum_size": group["maximum_size"],
                "top_depth_at_maximum": triangular(d),
                "maximizer_count": len(group["maximizers"]),
                "unique_maximizer": list(extremal),
            })
        orders.append({
            "n": n,
            "fitted_partitions_exhausted": len(zdl.fitted_with_zero(n)),
            "in_scope_vertices_d_less_than_n": in_scope,
            "out_of_scope_vertices_d_at_least_n": out_of_scope,
            "all_in_scope_vertices_satisfy_sharp_size_bound": True,
            "defect_records": records,
        })
    return {
        "orders": orders,
        "orders_checked": [2, max_n],
        "all_maximizers_unique_and_match_explicit_formula": True,
        "vertices_with_d_at_least_n_are_not_claimed_by_the_theorem": True,
    }


def build_analysis(max_n: int = 8, obstruction_max_n: int = 40) -> dict:
    """Build the deterministic target-free Round-70 witness."""
    require(type(max_n) is int and 2 <= max_n <= 8, max_n)
    require(type(obstruction_max_n) is int and 5 <= obstruction_max_n <= 1000,
            obstruction_max_n)
    extrema = [threshold_certificate(n, d)
               for n in range(2, max_n + 1) for d in range(n)]
    regression = threshold_regression(max_n)
    obstructions = [third_string_obstruction(n)
                    for n in range(5, obstruction_max_n + 1)]
    controls = []
    for n in range(2, obstruction_max_n + 1):
        longest = endpoint_necessity(n, 0, 0)
        second = endpoint_necessity(n, 1, 1)
        require(longest["bottom_threshold_passes"] and second["bottom_threshold_passes"],
                (n, "longest/second threshold control"))
        controls.append({"n": n,
                         "longest_d0_m0_passes": True,
                         "second_d1_m1_passes": True,
                         "second_end_is_E_n_1": extremal_partition(n, 1) ==
                                                (2 * n - 2,) + zdl.staircase_with_zero(n - 1)})
    return {
        "metadata": {
            "witness_kind": "defect-top-depth-threshold-round70-v1",
            "round": 70,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/定亏量顶深阈值与第三弦禁阻.md",
            "sharp_size_bound_proved_for_every_zero_le_d_less_than_n": True,
            "unique_equality_partition_proved": True,
            "third_forced_string_has_no_simple_actual_path_realization_for_n_at_least_five": True,
            "target_third_string_still_forced": True,
            "other_statistics_excluded": False,
            "complete_target_string_decomposition_constructed": False,
            "simple_candidate_global_exclusion_withdrawn": False,
            "C002_proved": False,
            "C002_disproved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
        "generation": {
            "exhaustive_threshold_orders": [2, max_n],
            "third_string_obstruction_orders": [5, obstruction_max_n],
            "longest_second_control_orders": [2, obstruction_max_n],
            "theorem_scope": "0<=d<n; no formula is claimed here for d>=n",
        },
        "general_formulas": {
            "triangular_threshold": "T_d=d(d+1)/2",
            "size_bound": "if simple_defect(mu)=d<n then |mu|<=n^2-T_d",
            "area_bound": "area(D(mu))>=T_d",
            "extremal_partition": "E_i=2n-d-i for 1<=i<=d; E_i=2n+1-2i for d<i<=n",
            "string_bottom_threshold": "a simple-defect-d actual string requires bottom area m>=T_d",
            "third_string_obstruction": "(d,m)=(2,1), required end n^2-1, layer maximum n^2-3",
        },
        "explicit_extremal_certificates": extrema,
        "exhaustive_threshold_regression": regression,
        "third_string_obstructions": obstructions,
        "forced_string_endpoint_controls": controls,
        "summary": {
            "orders_checked": [2, max_n],
            "fitted_partitions_exhausted": sum(row["fitted_partitions_exhausted"]
                                               for row in regression["orders"]),
            "in_scope_vertices_checked": sum(row["in_scope_vertices_d_less_than_n"]
                                             for row in regression["orders"]),
            "out_of_scope_vertices_not_used": sum(row["out_of_scope_vertices_d_at_least_n"]
                                                  for row in regression["orders"]),
            "unique_extremal_layers_checked": len(extrema),
            "third_string_obstruction_orders_checked": [5, obstruction_max_n],
            "third_string_simple_realization_constructed": False,
            "third_string_simple_realization_possible": False,
            "complete_target_string_decomposition": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    maximum = generation.get("exhaustive_threshold_orders", [None, None])[1]
    obstruction_maximum = generation.get("third_string_obstruction_orders", [None, None])[1]
    rebuilt = build_analysis(maximum, obstruction_maximum)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--obstruction-max-n", type=int, default=40)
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
    result = build_analysis(args.max_n, args.obstruction_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
