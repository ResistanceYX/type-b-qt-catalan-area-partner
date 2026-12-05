#!/usr/bin/env python3
"""Round 152: isolated saved-residual obstruction for the saturation floor.

The round-151 additive north-count rule is now fixed, so this round audits it
against the fixed round-121 diagonal/deep/stable baseline residual.  The audit
finds a more fundamental direction reversal than a defective amplitude: every
round-149 envelope has H>=D, whereas the order-four residual already requires
H<D.  With births left free, the positive-age subclass first fails at order
five.  All 49 overflow paths in orders four through nine lie below the residual
support under both the unit-activation and north-count rules.

This module has no target-free main witness.  Saved targets are read only by
build_saved_target_audit.  The conclusion is a finite conditional falsification
in the stated fixed baseline, not an arbitrary-order actual-target theorem.  It
does not exclude changing the baseline or using sub-saturation corrections, and
does not identify a natural area partner or solve the original problem.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_nonaffine_saturation_envelope as nse
from typeb.rowmotion import area_four_overflow_separable_cohorts as sc
from typeb.rowmotion import area_four_overflow_suffix_north_activation as sna
from typeb.rowmotion import area_four_overflow_suffix_north_count as snc
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区饱和地板残差障碍.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
AUDIT_ORDERS = tuple(range(4, 10))
EXPECTED_SOURCE = ("adjacent committed source_data records: published/cyclic n<=4, "
                   "reported direct-computation n=5,6, conditional SL2-string "
                   "completions n=7,8,9")
EXPECTED_RESIDUALS = {
    4: {3: 1}, 5: {4: 2, 5: 1}, 6: {5: 3, 6: 2, 7: 1},
    7: {6: 1, 7: 4, 8: 3, 9: 1},
    8: {7: 2, 8: 1, 9: 5, 10: 3, 11: 2},
    9: {8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1},
}


class VerificationError(ValueError):
    """A residual, path, envelope obstruction, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def integer_items(values: Counter[int] | dict[int, int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def saturation_floor(i: int, j: int, age: int) -> int:
    """D_a(i)=max(0,i-a+1); every round-149 envelope has H>=D."""
    return nse.clock(i, j, age)


def saturation_layer(i: int, j: int, age: int) -> int:
    """Largest layer available to any H>=D at this state."""
    return i + j - saturation_floor(i, j, age)


def required_corrections(i: int, j: int, residual: Counter[int]) -> list[int]:
    return [i + j - layer for layer in sorted(residual)]


def audit_path(n: int, record: dict, residual: Counter[int]) -> dict:
    i, j, age = record["pair_i"], record["pair_j"], record["age"]
    state = i, j, age
    word = record["path_word"]
    partition = asf.cross_pair_target(n, i, j)
    require(hnc_order(state) == n and age <= i and
            word == asow.shallow_pair_word(i, j, age) and
            research.area(word) == 4 and
            research.path_cells(word) == asow.pair_cells(i, j) and
            gsp.path_from_partition(n, partition) == word and
            gsp.root_filter_partition(n, word) == partition,
            (n, state, word))
    naive = i + j
    floor = saturation_floor(*state)
    saturated = naive - floor
    count_h = snc.count_correction(*state)
    count_k = snc.count_layer(*state)
    unit_h = sna.north_correction(*state)
    unit_k = sna.north_layer(*state)
    required = required_corrections(i, j, residual)
    require((saturated, count_h, count_k, unit_h, unit_k) ==
            (n - 2, count_h, naive - count_h, unit_h, naive - unit_h) and
            count_h >= floor and unit_h >= floor and
            saturated == j + age - 1 == n - 2,
            (n, state, saturated, floor))
    envelope_feasible = any(value >= floor for value in required)
    return {
        "order": n, "state": list(state), "path_word": word,
        "partition": list(partition), "naive_layer": naive,
        "saturation_floor_D": floor, "saturation_layer": saturated,
        "required_corrections_from_residual_support": required,
        "envelope_feasible": envelope_feasible,
        "count_correction": count_h, "count_layer": count_k,
        "count_layer_in_residual_support": count_k in residual,
        "unit_correction": unit_h, "unit_layer": unit_k,
        "unit_layer_in_residual_support": unit_k in residual,
        "count_unit_different": count_k != unit_k,
    }


def hnc_order(state: tuple[int, int, int]) -> int:
    i, j, age = state
    snc.collapsed_layer(i, j, age)  # state validation without target data
    return j + age + 1


def audit_order(n: int, residual: Counter[int]) -> dict:
    _, overflow = asow.baseline_and_overflow(n)
    paths = [audit_path(n, record, residual) for record in overflow]
    require(len(paths) == asow.overflow_pair_count(n) and
            sum(residual.values()) == len(paths), (n, len(paths), residual))
    count_layers = Counter(path["count_layer"] for path in paths)
    unit_layers = Counter(path["unit_layer"] for path in paths)
    positive_layers = Counter(path["count_layer"] for path in paths
                              if path["state"][2] >= 1)
    births = sum(path["state"][2] == 0 for path in paths)
    keys = set(residual) | set(positive_layers)
    signed = {key: residual[key] - positive_layers[key] for key in keys}
    require(sum(signed.values()) == births, (n, signed, births))
    negative = {key: value for key, value in signed.items() if value < 0}
    support_min = min(residual)
    require(support_min == n - 1, (n, support_min))
    require(all(path["saturation_layer"] == n - 2 < support_min and
                not path["envelope_feasible"] and
                not path["count_layer_in_residual_support"] and
                not path["unit_layer_in_residual_support"] for path in paths),
            (n, "unified saturation ceiling"))
    return {
        "order": n, "overflow_paths": len(paths), "birth_paths": births,
        "positive_age_paths": len(paths) - births,
        "saved_residual_layers": integer_items(residual),
        "residual_support_min": support_min,
        "residual_support_max": max(residual),
        "saturation_layer_on_every_overflow_path": n - 2,
        "count_layers": integer_items(count_layers),
        "unit_layers": integer_items(unit_layers),
        "full_count_distribution_equals_residual": count_layers == residual,
        "full_unit_distribution_equals_residual": unit_layers == residual,
        "positive_age_forced_count_layers": integer_items(positive_layers),
        "positive_age_signed_remainder_with_free_births": integer_items(signed),
        "positive_age_negative_capacities": integer_items(negative),
        "positive_age_aggregate_birth_completion_possible": not negative,
        "count_layers_outside_support": sum(
            not path["count_layer_in_residual_support"] for path in paths),
        "unit_layers_outside_support": sum(
            not path["unit_layer_in_residual_support"] for path in paths),
        "envelope_feasible_paths": sum(path["envelope_feasible"] for path in paths),
        "count_unit_differing_paths": sum(path["count_unit_different"] for path in paths),
        "minimum_D_minus_max_required_correction": min(
            path["saturation_floor_D"] -
            max(path["required_corrections_from_residual_support"]) for path in paths),
        "paths": paths,
    }


def certificate_from_path(row: dict, state: tuple[int, int, int]) -> dict:
    matches = [path for path in row["paths"] if tuple(path["state"]) == state]
    require(len(matches) == 1, (row["order"], state))
    path = matches[0]
    return {key: path[key] for key in (
        "order", "state", "path_word", "partition", "naive_layer",
        "saturation_floor_D", "saturation_layer",
        "required_corrections_from_residual_support", "envelope_feasible",
        "count_correction", "count_layer", "count_layer_in_residual_support",
        "unit_correction", "unit_layer", "unit_layer_in_residual_support",
        "count_unit_different")}


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Read saved targets only here; no target-free construction calls this."""
    source, residuals = sc.saved_residuals(target_path)
    require(source == EXPECTED_SOURCE and sorted(residuals) == list(AUDIT_ORDERS),
            (source, residuals.keys()))
    for n in AUDIT_ORDERS:
        require(dict(residuals[n]) == EXPECTED_RESIDUALS[n], (n, residuals[n]))
    rows = [audit_order(n, residuals[n]) for n in AUDIT_ORDERS]
    require([row["overflow_paths"] for row in rows] == [1, 3, 6, 9, 13, 17], rows)
    require(sum(row["overflow_paths"] for row in rows) == 49 and
            sum(row["birth_paths"] for row in rows) == 21 and
            sum(row["positive_age_paths"] for row in rows) == 28, "path census")
    require(all(not row["full_count_distribution_equals_residual"] and
                not row["full_unit_distribution_equals_residual"] for row in rows),
            "full distribution failures")
    require(rows[0]["positive_age_aggregate_birth_completion_possible"] and
            all(not row["positive_age_aggregate_birth_completion_possible"]
                for row in rows[1:]), "positive-age first failure")
    require(all(row["count_layers_outside_support"] == row["overflow_paths"] and
                row["unit_layers_outside_support"] == row["overflow_paths"] and
                row["envelope_feasible_paths"] == 0 and
                row["minimum_D_minus_max_required_correction"] == 1 for row in rows),
            "49-path common obstruction")

    fourth = certificate_from_path(rows[0], (2, 3, 0))
    fifth = certificate_from_path(rows[1], (2, 3, 1))
    eighth = certificate_from_path(rows[4], (3, 4, 3))
    require((fourth["naive_layer"], fourth["saturation_floor_D"],
             fourth["required_corrections_from_residual_support"],
             fourth["count_layer"]) == (5, 3, [2], 2), fourth)
    require((fifth["naive_layer"], fifth["saturation_floor_D"],
             fifth["required_corrections_from_residual_support"],
             fifth["count_layer"]) == (5, 2, [1, 0], 3), fifth)
    require((eighth["saturation_floor_D"], eighth["count_correction"],
             eighth["count_layer"], eighth["unit_correction"],
             eighth["unit_layer"], eighth["required_corrections_from_residual_support"]) ==
            (1, 3, 4, 2, 5, [0, -1, -2, -3, -4]), eighth)
    differing = sorted((row["order"], path["state"])
                       for row in rows for path in row["paths"]
                       if path["count_unit_different"])
    expected_differing = [
        (8, [3, 4, 3]),
        (9, [3, 5, 3]),
        (9, [4, 5, 3]),
    ]
    require(differing == expected_differing, differing)
    fourth.update({"saved_residual_layers": [[3, 1]],
                   "class_obstruction": "required H=2 but every envelope has H>=D=3",
                   "minimum_failure_order_for_full_count_rule": 4,
                   "minimum_failure_order_for_whole_envelope_class": 4,
                   "input_provenance": "published/cyclic order-four saved target"})
    fifth.update({"saved_residual_layers": [[4, 2], [5, 1]],
                  "class_obstruction": "required H in {0,1} but positive-age envelope has H>=D=2",
                  "minimum_failure_order_for_positive_age_count_with_free_births": 5,
                  "input_provenance": "reported direct-computation order-five saved target"})
    eighth.update({"saved_residual_layers": integer_items(residuals[8]),
                   "first_actual_overflow_state_where_count_differs_from_unit": True,
                   "count_and_unit_both_below_residual_support": True,
                   "input_provenance": "conditional SL2-string completion; supplementary only"})
    total_paths = sum(row["overflow_paths"] for row in rows)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-saturation-floor-residual-obstruction-round152-v1",
            "round": 152, "date": "2026-12-05",
            "audit_only_no_target_free_main_witness": True,
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "scope": "fixed round-121 diagonal/deep/stable baseline and overflow residual",
            "order4_and_order5_minimum_certificates_do_not_use_conditional_orders7_through9": True,
            "orders7_through9_conditional_saved_targets_used_for_supplementary_census": True,
            "order10_saved_residual_available": False,
            "whole_round149_envelope_class_first_failure_order_in_stated_residual": 4,
            "positive_age_envelope_with_free_births_first_failure_order": 5,
            "full_north_count_rule_first_failure_order": 4,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "saved_target_source": source,
        "definitions": {
            "state": "(i,j,a), i>=2, j>i, 0<=a<=i, n=j+a+1 for overflow paths",
            "naive_layer": "i+j",
            "saturation_floor": "D_a(i)=max(0,i-a+1); overflow D=i-a+1",
            "saturation_layer": "i+j-D=j+a-1=n-2 on every overflow state",
            "envelope_class": "every round-149 rule H_hat=max(H,D)=D+F with F>=0",
            "residual_layer_test": "a forced path is possible only if its layer belongs to the saved residual support",
            "count_rule": "round-151 H#=D+(a-1)+ on overflow and H#=0 on stable states",
            "unit_rule": "round-150 H_N=D+1_{a>=2} on overflow and H_N=0 on stable states",
        },
        "orders": rows,
        "minimum_certificates": {
            "order4_whole_envelope": fourth,
            "order5_positive_age_with_free_births": fifth,
            "order8_first_count_unit_separation_supplementary": eighth,
        },
        "summary": {
            "saved_residual_orders": len(rows),
            "actual_overflow_paths": total_paths,
            "birth_paths": sum(row["birth_paths"] for row in rows),
            "positive_age_paths": sum(row["positive_age_paths"] for row in rows),
            "count_layers_outside_support": sum(row["count_layers_outside_support"] for row in rows),
            "unit_layers_outside_support": sum(row["unit_layers_outside_support"] for row in rows),
            "envelope_feasible_paths": sum(row["envelope_feasible_paths"] for row in rows),
            "count_unit_differing_paths": len(differing),
            "full_count_rule_first_failure_order": 4,
            "positive_age_free_birth_rule_first_failure_order": 5,
            "whole_envelope_class_first_failure_order": 4,
            "earliest_count_unit_separation_order": 8,
            "saved_target_read": True,
            "original_problem_solved": False,
        },
        "conclusion": {
            "order4_residual_requires_H_below_D": True,
            "order5_positive_age_residual_requires_H_below_D": True,
            "all_49_overflow_paths_are_below_residual_support_under_every_envelope": True,
            "nonnegative_suffix_control_amplitudes_cannot_repair_the_floor": True,
            "north_count_is_not_uniquely_or_specifically_falsified_by_this_audit": True,
            "unit_activation_is_not_endorsed_by_this_audit": True,
            "subsaturation_or_fixed_baseline_change_is_required_for_this_route": True,
            "previous_target_free_transport_theorems_remain_valid": True,
            "this_is_a_finite_conditional_fixed_baseline_falsification": True,
            "changing_fixed_baseline_is_not_excluded": True,
            "subsaturation_rules_are_not_excluded": True,
            "actual_individual_target_exponents_are_not_identified": True,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "finite_saved_residuals_are_not_an_arbitrary_order_actual_target_theorem": True,
            "order4_and_order5_certificates_are_stronger_than_the_conditional_order7_through9_census": True,
            "fixed_baseline_is_not_claimed_to_be_uniquely_forced": True,
            "no_solver_or_parameter_search_used": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
            "independent_replay_recomputes_saved_target_provenance": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS,
                   target_path: str | Path = DEFAULT_TARGETS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_saved_target_audit(target_path)
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def write_new(result: dict, output: Path) -> None:
    if output.exists():
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()},
                     ensure_ascii=False, indent=2))


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output")
    action.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    parser.add_argument("--target-path", default=str(DEFAULT_TARGETS))
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify, args.target_path),
                         ensure_ascii=False, indent=2))
    else:
        write_new(build_saved_target_audit(args.target_path), Path(args.output))


if __name__ == "__main__":
    main()
