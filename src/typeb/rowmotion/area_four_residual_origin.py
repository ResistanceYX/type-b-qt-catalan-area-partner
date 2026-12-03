#!/usr/bin/env python3
"""Round 110: geometric origins and the obstruction to identifying Z_n=1.

At the minimal area-four residual, symmetry gives strict partitions mu with
|mu|=2n and alternating sum four.  For n>=5 every such partition already fits
at order n-1, so no newly fittable path label can explain a new minimal target.
The nonrecursive targets instead split into a cross-area j=3 class, one adjacent
j=2 anchor, and the separated j=2 class.  Aggregate coefficients cannot decide
which class carries the single new minimum.

A separate conditional three-fan rule predicts the near-minimal nonrecursive
coefficients by p2(k-1)+p2(k-2)+p2(k-5).  It implies Z_n=1 and gives new order-10
predictions, but is not proved by target geometry.  The main build reads no saved
target and uses no solver.  Only the explicit audit reads orders 2 through 9.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_recursive_lift as afl
from typeb.rowmotion import area_three_deficit_capacity as adc
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四残余来源障碍.json"


class VerificationError(ValueError):
    """A fitting, target-origin, fan, audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


@lru_cache(maxsize=None)
def p2(size: int) -> int:
    require(type(size) is int, size)
    return 0 if size < 0 else size // 2 + 1


@lru_cache(maxsize=None)
def p3(size: int) -> int:
    require(type(size) is int and size >= 0, size)
    value = adc.p3(size)
    if size <= 20:
        require(value == len(adc.bounded_partitions(size, 3)),
                (size, value, "p3 direct enumeration"))
    return value


@lru_cache(maxsize=None)
def p4(size: int) -> int:
    require(type(size) is int and size >= 0, size)
    value = afl.p4(size)
    if size <= 20:
        require(value == len(adc.bounded_partitions(size, 4)),
                (size, value, "p4 direct enumeration"))
    return value


def minimal_exponent(n: int) -> int:
    validate_order(n)
    return n * n - 2 * n


def area_three_minimal_exponent(n: int) -> int:
    validate_order(n)
    return n * n - 2 * n - 1


def fan_value(k: int) -> int:
    """The conditional three-fan coefficient; negative p2 arguments are zero."""
    require(type(k) is int and k >= 1, k)
    return p2(k - 1) + p2(k - 2) + p2(k - 5)


def active_boundary_sources(n: int) -> list[tuple[Partition, Partition]]:
    """All strict mu with |mu|=2n and alpha=4, via active partitions."""
    validate_order(n)
    require(n >= 2, n)
    output: list[tuple[Partition, Partition]] = []
    for lam in adc.bounded_partitions(n - 2, 4):
        k = 4 - (lam[0] if lam else 0)
        source = haa.sylvester_image(haa.odd_from_active_pair(lam, k))
        require(sum(source) == 2 * n and haa.alternating_sum(source) == 4,
                (n, lam, source))
        output.append((lam, source))
    require(len(output) == p4(n - 2), (n, len(output), p4(n - 2)))
    require(len({source for _, source in output}) == len(output), (n, "source collision"))
    return output


def fits(n: int, partition: Partition) -> bool:
    validate_order(n)
    haa.validate_partition(partition, strict=True)
    return gsp.elo.shifted_cells(partition) <= gsp.transformed_triangle(n)


def analytic_fitting_certificate(n: int) -> dict:
    """The arbitrary-order row-bound proof for n>=8, without enumerating sources."""
    validate_order(n)
    require(n >= 8, n)
    # Pair mu as (x_j,y_j), with sum(x_j-y_j)=4 and |mu|=2n.
    # Then sum x_j=n+2.  There are at least two pairs, hence mu_1=x_1<=n+1.
    # Strictness gives mu_i<=n-i+2.  A strict partition of size 2n has length
    # at most n-3 because length n-2 would already have size>(2n).
    require((n - 2) * (n - 1) > 4 * n, (n, "length polynomial"))
    require(n + 1 <= 2 * n - 3, (n, "first row bound"))
    return {
        "n": n,
        "pair_identity": "sum(x_j)=n+2 and sum(x_j-y_j)=4",
        "first_part_upper_bound": n + 1,
        "row_bound": "mu_i<=n-i+2",
        "length_upper_bound": n - 3,
        "length_exclusion_polynomial": "(n-2)(n-1)-4n>0",
        "previous_staircase_row_bound": "2(n-1)-2i+1=2n-2i-1",
        "row_comparison": "mu_i<=n-i+2<=2n-2i-1 for i<=n-3",
        "all_sources_fit_previous_order": True,
        "direct_enumeration_used": False,
    }


def fitting_certificate(n: int, *, direct: bool = False) -> dict:
    validate_order(n)
    require(n >= 3, n)
    direct = direct or n <= 7
    analytic = analytic_fitting_certificate(n) if n >= 8 else None
    if direct:
        rows = active_boundary_sources(n)
        current = [(lam, mu) for lam, mu in rows if fits(n, mu)]
        previous = [(lam, mu) for lam, mu in rows if fits(n - 1, mu)]
        exceptions = [{"active_lambda": list(lam), "strict_partition": list(mu)}
                      for lam, mu in rows if not fits(n - 1, mu)]
        expected_previous = p4(n - 2) - (1 if n in (3, 4) else 0)
        require(len(current) == p4(n - 2), (n, "not all fit current order"))
        require(len(previous) == expected_previous,
                (n, len(previous), expected_previous, "previous fitting count"))
        require(len(exceptions) == (1 if n in (3, 4) else 0), (n, exceptions))
        if n == 3:
            require(exceptions == [{"active_lambda": [1], "strict_partition": [5, 1]}],
                    exceptions)
        if n == 4:
            require(exceptions == [{"active_lambda": [1, 1], "strict_partition": [6, 2]}],
                    exceptions)
        if analytic is not None:
            require(not exceptions, (n, "analytic/direct fitting disagreement"))
    else:
        current_count = previous_count = p4(n - 2)
        exceptions = []
    result = {
        "n": n,
        "global_source_count": p4(n - 2),
        "current_fitted_count": p4(n - 2),
        "previous_fitted_count": p4(n - 2) - (1 if n in (3, 4) else 0),
        "newly_fittable_count": 1 if n in (3, 4) else 0,
        "previous_order_exceptions": exceptions,
        "all_global_sources_fit_current_order": True,
        "all_global_sources_fit_previous_order": n >= 5,
        "direct_enumeration_checked": direct,
        "proof_method": "active-source enumeration" if direct and n <= 7 else
                        "analytic bound plus direct replay" if direct else "analytic bound",
    }
    if analytic is not None:
        result["analytic_certificate"] = analytic
    return result


def adjacent_anchor(n: int) -> Partition:
    """The unique j=2 target with row losses (2,1,1,0,...,0)."""
    validate_order(n)
    require(n >= 3, n)
    full = gsp.staircase(n)
    partition = tuple(part - loss for part, loss in zip(full, (2, 1, 1) + (0,) * (n - 3))
                      if part - loss > 0)
    haa.validate_partition(partition, strict=True)
    require(sum(partition) == n * n - 4, (n, partition))
    return partition


def target_origin_certificate(n: int, *, direct: bool = False) -> dict:
    """Split the nonrecursive targets without assigning any second exponent."""
    validate_order(n)
    require(n >= 3, n)
    cross = afl.adc.target_count(n - 1)
    separated = n - 3
    total = afl.nonrecursive_capacity(n)
    require(cross + 1 + separated == total, (n, cross, separated, total))
    anchor = adjacent_anchor(n)
    if direct:
        records = afl.area_four_target_records(n)
        nonrecursive = [row for row in records if row["tail_deficit"] != 4]
        cross_records = [row for row in nonrecursive if row["tail_deficit"] == 3]
        adjacent = [row for row in nonrecursive
                    if row["row_losses"] == [2, 1, 1] + [0] * (n - 3)]
        separated_records = [row for row in nonrecursive
                             if row["tail_deficit"] == 2 and row not in adjacent]
        require(len(nonrecursive) == total and len(cross_records) == cross,
                (n, "nonrecursive or cross census"))
        require(len(adjacent) == 1 and tuple(adjacent[0]["partition"]) == anchor,
                (n, adjacent, anchor))
        require(len(separated_records) == separated, (n, "separated census"))
    return {
        "n": n,
        "nonrecursive_target_count": total,
        "cross_area_j3_count": cross,
        "adjacent_j2_anchor_count": 1,
        "separated_j2_count": separated,
        "adjacent_anchor": list(anchor),
        "anchor_row_losses": [2, 1, 1] + [0] * (n - 3),
        "anchor_minimum_exponent_prediction": minimal_exponent(n),
        "anchor_size_defect_prediction": n - 2,
        "origin_trichotomy": "Z_n=Z_n_cross+z_n_anchor+Z_n_separated; Z_n=1 selects exactly one class",
        "aggregate_coefficients_identify_origin": False,
        "anchor_prediction_is_proved": False,
        "direct_target_enumeration_checked": direct,
    }


def fan_certificate(n: int) -> dict:
    validate_order(n)
    require(n >= 3, n)
    rows = [{"k": k, "exponent": minimal_exponent(n) - 2 * (k - 1),
             "predicted_nonrecursive_coefficient": fan_value(k)}
            for k in range(1, n - 1)]
    require(rows[0]["predicted_nonrecursive_coefficient"] == 1, n)
    return {
        "n": n,
        "range": "1<=k<=n-2",
        "conditional_coefficients": rows,
        "implies_Z_n_equals_one": True,
        "stable_fan_rule_proved": False,
        "coefficients_are_predictions_not_main_theorem": True,
    }


def prediction_certificate() -> dict:
    n = 10
    fan = fan_certificate(n)
    return {
        "order_10_nonrecursive_near_minimum": fan["conditional_coefficients"],
        "new_order_10_eighth_nonrecursive_prediction": {"exponent": 66, "coefficient": 10},
        "order_10_third_residual_formula": "C_(10,3)=C_(9,4)+3",
        "order_10_third_residual_numeric_value_requires_separate_audit": True,
        "anchor_prediction": {
            "target": list(adjacent_anchor(10)),
            "predicted_second_exponent": 80,
            "predicted_size_defect": 8,
            "not_identified_by_aggregate_saved_targets": True,
        },
        "predictions_used_in_fitting_proof": False,
        "predictions_are_actual_target_theorems": False,
    }


def build_analysis() -> dict:
    fitting = [fitting_certificate(n, direct=n <= 20) for n in range(3, 21)]
    analytic = [fitting_certificate(n) for n in range(21, 101)]
    origins = [target_origin_certificate(n, direct=n <= 12) for n in range(3, 101)]
    fans = [fan_certificate(n) for n in range(3, 21)]
    require(all(row["newly_fittable_count"] == 0 for row in fitting if row["n"] >= 5),
            "new-fitting obstruction")
    require(all(row["previous_fitted_count"] == row["global_source_count"]
                for row in fitting + analytic if row["n"] >= 5),
            "arbitrary-order previous fitting")
    return {
        "metadata": {
            "witness_kind": "area-four-residual-origin-obstruction-round110-v1",
            "round": 110, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False, "solver_used": False,
            "new_fitting_obstruction_proved_for_arbitrary_order": True,
            "target_origin_trichotomy_proved_for_arbitrary_order": True,
            "Z_n_equals_one_proved": False,
            "stable_three_fan_rule_proved": False,
            "anchor_exponent_prediction_proved": False,
            "formal_origin_labels_are_actual_path_assignments": False,
            "C002_symmetry_and_full_target_lift_remain_explicit_assumptions": True,
            "individual_path_residual_exponents_determined": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {"direct_fitting_orders": [3, 20], "analytic_orders": [8, 100],
                       "direct_target_orders": [3, 12], "formula_target_orders": [3, 100],
                       "conditional_fan_orders": [3, 20]},
        "general_formulas": {
            "symmetric_boundary": "|mu|=2n, alpha(mu)=4, global count p4(n-2)",
            "new_fitting": "one exception at n=3,4; no new fitting for n>=5",
            "nonrecursive_origin": "c_(n-1,3) cross-area targets + one adjacent anchor + (n-3) separated targets",
            "three_fan_rule": "V_(n,k)=p2(k-1)+p2(k-2)+p2(k-5), 1<=k<=n-2 (conditional)",
            "fan_consequence": "V_(n,1)=1, hence the fan rule implies Z_n=1",
            "residual_recursion": "C_(n,k)=C_(n-1,k+1)+V_(n,k)",
        },
        "fitting_direct_orders": fitting,
        "fitting_analytic_orders": analytic,
        "target_origin_orders": origins,
        "conditional_fan_orders": fans,
        "predictions": prediction_certificate(),
        "summary": {
            "direct_fitting_orders": len(fitting), "analytic_fitting_orders": len(analytic) + 13,
            "target_origin_orders": len(origins),
            "newly_fittable_sources_for_n_at_least_5": 0,
            "nonrecursive_origin_classes": 3,
            "stable_fan_implies_Z_n_equals_one": True,
            "order_10_new_nonrecursive_prediction_at_66": 10,
            "order_10_new_third_residual_prediction": "17+3=20 after explicit saved-target audit",
            "unique_new_minimum_structurally_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def clean(poly: Counter[int]) -> Counter[int]:
    return Counter({key: value for key, value in poly.items() if value})


def shift(poly: Counter[int], amount: int) -> Counter[int]:
    return Counter({key + amount: value for key, value in poly.items()})


def bounded_count(a: int, size: int) -> int:
    return len(adc.bounded_partitions(size, a))


def saved_polynomials(targets: dict, n: int, a: int) -> tuple[Counter, Counter, Counter]:
    P = Counter({s: value for (area, s), value in targets[n].items() if area == a})
    H = Counter()
    for r in range(n - a // 2):
        H[n * n - a - 2 * r] += bounded_count(a, r)
    E = clean(P - H)
    require(all(value >= 0 for value in (P - H).values()), (n, a, "negative residual"))
    return P, H, E


def saved_target_audit(target_path: str | Path = "data/polynomials.json") -> dict:
    """Read saved targets only after the target-free proof and construction."""
    path = Path(target_path)
    require(path.exists(), f"saved target audit requires an explicit target file: {path}")
    targets = research.load_targets(str(path))
    orders = []
    for n in range(2, 10):
        P, H, E = saved_polynomials(targets, n, 4)
        m = minimal_exponent(n)
        C = {k: E[m - 2 * (k - 1)] for k in range(1, 8)}
        row = {"n": n, "X": C[1], "S": C[2], "C4": C[4],
               "area_four_target_count": sum(P.values()),
               "residual_count": sum(E.values())}
        if n >= 3:
            previous_P = saved_polynomials(targets, n - 1, 4)[0]
            U = clean(P - shift(previous_P, 2 * n - 1))
            require(all(value >= 0 for value in (P - shift(previous_P, 2 * n - 1)).values()),
                    (n, "negative nonrecursive polynomial"))
            V = {k: U[m - 2 * (k - 1)] for k in range(1, n - 1)}
            expected = {k: fan_value(k) for k in V}
            require(V == expected, (n, V, expected, "stable fan audit"))
            previous_three = saved_polynomials(targets, n - 1, 3)[2]
            three_minimum = previous_three[area_three_minimal_exponent(n - 1)]
            require(three_minimum == p3(n - 2) - 1, (n, three_minimum))
            row.update({
                "Z": V[1], "V_stable": [[k, V[k]] for k in V],
                "area_three_previous_minimum": three_minimum,
                "cross_residual_lift_prediction_for_Z": three_minimum,
                "cross_residual_lift_matches_actual_Z": three_minimum == V[1],
                "nonrecursive_total": sum(U.values()),
            })
        orders.append(row)
    require([row["Z"] for row in orders if row["n"] >= 3] == [1] * 7, "Z audit")
    require(all(not row["cross_residual_lift_matches_actual_Z"]
                for row in orders if row["n"] >= 5), "cross-lift obstruction audit")
    c9_4 = orders[-1]["C4"]
    require(c9_4 == 17, c9_4)
    return {
        "orders": orders,
        "target_file_read": True,
        "target_used_only_for_finite_audit": True,
        "stable_fan_orders_checked": [3, 9],
        "stable_fan_range_checked": "1<=k<=n-2",
        "Z_n_equals_one_checked_orders": [3, 9],
        "cross_residual_lift_refuted_as_general_origin_at_order": 5,
        "new_order_10_third_residual_prediction": {
            "exponent": 76, "C9_4": c9_4, "new_fan_V10_3": fan_value(3),
            "coefficient": c9_4 + fan_value(3),
        },
        "orders_7_through_9_remain_conditional": True,
        "saved_target_provenance_not_independently_recomputed": True,
        "audit_is_not_an_arbitrary_order_theorem": True,
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    parser.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    parser.add_argument("--target-audit", action="store_true")
    parser.add_argument("--target-path", default="data/polynomials.json")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    if args.target_audit:
        print(json.dumps(saved_target_audit(args.target_path), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else DEFAULT_WITNESS
    if output.exists() and not args.force:
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    result = build_analysis()
    text = json.dumps(result, ensure_ascii=False, separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
