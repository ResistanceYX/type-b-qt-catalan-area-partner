#!/usr/bin/env python3
"""Round 153: target-free premise retraction and a two-gauge branch audit.

The actual area-four paths are fixed, but the present layer model has two
independent residual freedoms.  The already defined caps c=1,2 both preserve
stable calibration, positive layers and unit Ti jumps; they differ only on the
shallow-overflow cohort.  Independently, a three-cycle of J2, J3 and P(3;2,3)
preserves deep eligibility, quotas, full coverage and fixed-base lift, while
changing the aggregate baseline at orders three and four.  Neither gauge can
simulate the other.  Premise withdrawal alone therefore does not select a
sub-saturation repair or a deep-baseline reconstruction.

This module constructs no new repair, adopts no alternative baseline and reads
no saved target.  Its branch rule requires a new arbitrary-order path-sensitive
discriminant before local layer correction resumes; without one, round 154
should leave the local layer-correction framework.  This is an audit of the
current premise package, not an impossibility theorem for future geometry.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_deep_rank_geometry as adrg
from typeb.rowmotion import area_four_full_assignment_backlog as afab
from typeb.rowmotion import area_four_local_row_geometry as alg
from typeb.rowmotion import area_four_overflow_horizontal_age_invariance as hai
from typeb.rowmotion import area_four_overflow_top_layer_saturation as sat
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四前提撤回双规范审计.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
MAX_LAYER = 60
AGGREGATE_MAX_ORDER = 22
CAPS = (1, 2)
State = tuple[int, int, int]
Base = afab.Base


class VerificationError(ValueError):
    """A cap, deep-cycle, actual-path, gauge, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def validate_cap(cap: int) -> None:
    require(type(cap) is int and cap in CAPS, cap)


def cap_layer(i: int, j: int, age: int, cap: int) -> int:
    validate_cap(cap)
    return sat.cap_layer(i, j, age, cap)


def cycled_assignment(oldest: list[list[Base]]) -> list[list[Base]]:
    """Cycle J2:2->4, J3:3->2 and P(3;2,3):4->3.

    Only three base labels change.  Their base union, every layer quota and all
    eligibility inequalities are checked explicitly.  Since the global base
    union is unchanged, oldest-first full coverage is inherited.
    """
    require(len(oldest) >= 4, len(oldest))
    result = [list(layer) for layer in oldest]
    j2, j3, p3 = afab.j1(2), afab.j1(3), afab.pair(3, 2, 3)
    require(result[1] == [j2] and result[2][:2] == [j3, afab.j1(4)] and
            result[3][0] == p3, (result[1:4],))
    result[1] = [j3]
    result[2] = [p3] + result[2][1:]
    result[3] = [j2] + result[3][1:]
    for k, (before, after) in enumerate(zip(oldest, result), 1):
        require(len(after) == len(before) == k - 1 and
                len(set(after)) == len(after) and
                all(afab.minimum_layer(base) <= k for base in after),
                (k, before, after))
    require({base for layer in result for base in layer} ==
            {base for layer in oldest for base in layer}, "cycle base union")
    require((afab.minimum_layer(j2), afab.minimum_layer(j3),
             afab.minimum_layer(p3)) == (1, 2, 3), "cycle eligibility witnesses")
    return result


def assignment_layers(assignment: list[list[Base]]) -> dict[Base, int]:
    layers = {base: k for k, layer in enumerate(assignment, 1) for base in layer}
    require(len(layers) == sum(map(len, assignment)), "assignment collision")
    return layers


def validate_assignment_pair(oldest: list[list[Base]],
                             cycled: list[list[Base]]) -> dict:
    require(len(oldest) == len(cycled) == MAX_LAYER, "assignment lengths")
    old_layers = assignment_layers(oldest)
    new_layers = assignment_layers(cycled)
    changed = sorted((base, old_layers[base], new_layers[base])
                     for base in old_layers if old_layers[base] != new_layers[base])
    expected = [(afab.j1(2), 2, 4), (afab.j1(3), 3, 2),
                (afab.pair(3, 2, 3), 4, 3)]
    require(changed == expected, changed)
    require(set(old_layers) == set(new_layers), "global finite-prefix union")
    eligible = afab.eligible_bases(20)
    require(all(base in old_layers and base in new_layers for base in eligible),
            "coverage through minimum layer twenty")
    records = [{"base": afab.base_record(base), "oldest_layer": old,
                "cycled_layer": new} for base, old, new in changed]
    return {
        "max_layer": MAX_LAYER,
        "changed_base_count": len(changed),
        "changed_bases": records,
        "cycle": "J2:2->4; J3:3->2; P(3;2,3):4->3",
        "all_layer_quotas_preserved": True,
        "all_eligibility_bounds_preserved": True,
        "same_global_base_union_as_oldest_first": True,
        "full_coverage_inherited_from_oldest_first": True,
        "fixed_base_deep_lift_preserved": True,
        "eligible_bases_through_minimum_layer20_covered": len(eligible),
        "actual_target_assignment_identified": False,
        "alternative_adopted_as_new_baseline": False,
    }


def baseline_and_overflow(n: int, cap: int,
                          layers: dict[Base, int]) -> tuple[Counter[int], Counter[int], dict]:
    """Abstract nonrecursive model split into fixed baseline and overflow."""
    require(type(n) is int and 3 <= n <= AGGREGATE_MAX_ORDER, n)
    validate_cap(cap)
    baseline: Counter[int] = Counter()
    overflow: Counter[int] = Counter()
    for r in range(3, n + 1):
        baseline[r - 2] += 1
    stable_pairs = overflow_pairs = 0
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            age = n - j - 1
            if age > i:
                baseline[i + j] += 1
                stable_pairs += 1
            else:
                layer = cap_layer(i, j, age, cap)
                require(layer == n - cap, (n, i, j, age, cap, layer))
                overflow[layer] += 1
                overflow_pairs += 1
    deep = afab.eligible_bases(n - 2)
    for base in deep:
        require(base in layers, (n, base, "uncovered born base"))
        baseline[layers[base]] += 1
    expected_deep = afab.eligible_count(n - 2)
    require(len(deep) == expected_deep and
            stable_pairs == asow.stable_pair_count(n) and
            overflow_pairs == asow.overflow_pair_count(n),
            (n, len(deep), stable_pairs, overflow_pairs))
    require(sum(baseline.values()) + sum(overflow.values()) == 2 * n - 4 + math.comb(n - 1, 3),
            (n, "nonrecursive capacity"))
    for k in range(1, n - 1):
        require(baseline[k] == asf.fan_value(k),
                (n, k, baseline[k], asf.fan_value(k), "baseline stable fan"))
    counts = {"diagonal": n - 2, "stable_shallow_pair": stable_pairs,
              "deep": len(deep), "overflow_shallow_pair": overflow_pairs}
    return baseline, overflow, counts


def cap_formula_certificate() -> dict:
    states = stable = overflow = ti_edges = 0
    stable_differences = overflow_differences = 0
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                values = {}
                for cap in CAPS:
                    layer = cap_layer(i, j, age, cap)
                    correction = i + j - layer
                    require(layer == min(i + j, n - cap) >= 1 and
                            correction == sat.cap_correction(i, j, age, cap),
                            (state, cap, layer, correction))
                    observed_ti = hai.horizontal_jump(
                        lambda x, y, a, value=cap: cap_layer(x, y, a, value),
                        "T_i", state)
                    require(observed_ti == sat.cap_horizontal_formula(
                        "T_i", i, j, age, cap) == 1, (state, cap, observed_ti))
                    ti_edges += 1
                    if age > i:
                        require(layer == i + j and correction == 0,
                                (state, cap, "stable calibration"))
                    else:
                        floor = i - age + 1
                        require(layer == n - cap and correction == floor + cap - 2,
                                (state, cap, layer, correction, floor))
                    values[cap] = layer
                    states += 1
                difference = values[1] - values[2]
                if age > i:
                    stable += 1
                    require(difference == 0, (state, difference))
                    stable_differences += difference != 0
                else:
                    overflow += 1
                    require(difference == 1, (state, difference))
                    overflow_differences += difference != 0
    require(states == 2 * 32509 and ti_edges == 2 * 32509 and
            (stable, overflow) == (14238, 18271),
            (states, stable, overflow, ti_edges))
    last_state = (2, 4, 2)
    cross_state = (2, 4, 3)
    last_changes = {str(cap): sat.cap_age_change_formula(*last_state, cap)
                    for cap in CAPS}
    cross_changes = {str(cap): sat.cap_age_change_formula(*cross_state, cap)
                     for cap in CAPS}
    require(last_changes == {"1": 1, "2": 0} and
            cross_changes == {"1": 0, "2": 1},
            (last_changes, cross_changes))
    return {
        "orders": [3, FORMULA_MAX_ORDER],
        "cap_parameters": list(CAPS),
        "state_checks_including_both_caps": states,
        "stable_states_per_cap": stable,
        "overflow_states_per_cap": overflow,
        "unit_Ti_edges_checked": ti_edges,
        "stable_calibration_and_positive_layers_hold_for_both_caps": True,
        "overflow_layer_formula": "k_c=n-c throughout overflow; k_c=i+j in the stable region",
        "correction_formula": "H_c=D+c-2 throughout overflow; H_c=0 in the stable region",
        "cap1_minus_cap2_layer_differences_on_stable_states": stable_differences,
        "cap1_minus_cap2_layer_differences_on_overflow_states": overflow_differences,
        "last_overflow_Tj_age_change_at_(2,4,2)": last_changes,
        "stable_cross_Tj_age_change_at_(2,4,3)": cross_changes,
        "overflow_contained_Tj_symmetry_selects_cap2_not_cap1": True,
        "new_subsaturation_candidate_constructed": False,
        "actual_target_compatibility_tested": False,
    }


def base_from_descriptor(descriptor: dict) -> Base:
    kind = descriptor["kind"]
    if kind == "j1":
        return afab.j1(descriptor["birth_order"])
    require(kind == "pair", descriptor)
    return afab.pair(descriptor["birth_order"], descriptor["pair_i"],
                     descriptor["pair_j"])


def model_label(n: int, descriptor: dict, cap: int,
                layers: dict[Base, int]) -> dict:
    """Relabel only the conditional layer; actual path geometry is untouched."""
    kind = descriptor["kind"]
    result = {"kind": kind}
    if kind == "diagonal":
        layer = descriptor["r"] - 2
        result["r"] = descriptor["r"]
    elif kind == "shallow_pair":
        i, j = descriptor["pair_i"], descriptor["pair_j"]
        age = n - j - 1
        layer = cap_layer(i, j, age, cap)
        result.update({"pair_i": i, "pair_j": j, "age": age,
                       "overflow": age <= i})
    else:
        base = base_from_descriptor(descriptor)
        require(base in layers, (n, descriptor, base))
        layer = layers[base]
        result["base"] = afab.base_record(base)
    require(type(layer) is int and layer >= 1, (n, descriptor, layer))
    result.update({"layer": layer,
                   "candidate_exponent": alg.joint_exponent(n, layer)})
    return result


def direct_order_certificate(n: int, old_layers: dict[Base, int],
                             new_layers: dict[Base, int]) -> dict:
    require(type(n) is int and 3 <= n <= DIRECT_MAX_ORDER, n)
    direct = adrg.direct_order_certificate(n, include_records=True)
    actual_full = {(cap, name): Counter() for cap in CAPS for name in ("oldest", "cycled")}
    changed_deep_labels = 0
    firewall_shallow = 0
    records = []
    for record in direct["records"]:
        word = record["path_word"]
        target = tuple(record["target"])
        cells = frozenset(tuple(cell) for cell in record["area_cells"])
        require(research.area(word) == 4 and research.path_cells(word) == cells and
                gsp.root_filter_partition(n, word) == target and
                gsp.path_from_partition(n, target) == word and
                adrg.decode_word(word) == {key: value for key, value in record.items()
                                           if key not in ("n", "target", "path_word", "row_losses",
                                                          "area_cells")},
                (n, word, "actual path replay"))
        descriptor = {key: value for key, value in record.items()
                      if key not in ("n", "target", "path_word", "row_losses", "area_cells")}
        if descriptor["kind"] == "shallow_pair":
            rows = sorted({y for _, y in cells})
            require((0, 2) not in cells and len(rows) == 4 and rows[1] == 2 and
                    descriptor["height_h"] == 1,
                (n, word, "shallow type firewall"))
            firewall_shallow += 1
        labels = {}
        for cap in CAPS:
            for name, layers in (("oldest", old_layers), ("cycled", new_layers)):
                label = model_label(n, descriptor, cap, layers)
                actual_full[cap, name][label["layer"]] += 1
                labels[f"cap{cap}_{name}"] = label
        if descriptor["kind"] in ("j1", "pair"):
            base = base_from_descriptor(descriptor)
            if old_layers[base] != new_layers[base]:
                changed_deep_labels += 1
        if n == 4 and (descriptor["kind"] in ("j1", "pair") or
                       descriptor["kind"] == "shallow_pair"):
            records.append({"path_word": word, "target": list(target),
                            "area_cells": [list(cell) for cell in sorted(cells)],
                            "labels": labels})
    expected_baseline_overflow = {}
    for cap in CAPS:
        for name, layers in (("oldest", old_layers), ("cycled", new_layers)):
            baseline, overflow, counts = baseline_and_overflow(n, cap, layers)
            expected_baseline_overflow[cap, name] = (baseline, overflow, counts)
            require(actual_full[cap, name] == baseline + overflow,
                    (n, cap, name, "abstract/actual full distribution"))
    return {
        "order": n,
        "actual_nonrecursive_paths": len(direct["records"]),
        "class_counts": direct["class_counts"],
        "actual_path_cell_partition_inverse_checks": len(direct["records"]),
        "shallow_type_firewall_paths": firewall_shallow,
        "deep_labels_changed_by_cycle": changed_deep_labels,
        "model_assignments_checked": 4 * len(direct["records"]),
        "abstract_and_actual_distributions_match_for_all_four_models": True,
        "order4_certificates": records,
    }


def aggregate_certificate(old_layers: dict[Base, int],
                          new_layers: dict[Base, int]) -> dict:
    rows = []
    cycle_baseline_differences = []
    cycle_overflow_differences = []
    cap_baseline_differences = []
    cap_overflow_differences = []
    for n in range(3, AGGREGATE_MAX_ORDER + 1):
        entry = {"order": n, "models": []}
        values = {}
        for cap in CAPS:
            for name, layers in (("oldest", old_layers), ("cycled", new_layers)):
                baseline, overflow, counts = baseline_and_overflow(n, cap, layers)
                values[cap, name] = baseline, overflow
                entry["models"].append({
                    "cap": cap, "deep_assignment": name,
                    "baseline_layers": integer_items(baseline),
                    "overflow_layers": integer_items(overflow),
                    "class_counts": counts,
                })
        for cap in CAPS:
            if values[cap, "oldest"][0] != values[cap, "cycled"][0]:
                cycle_baseline_differences.append(n)
            if values[cap, "oldest"][1] != values[cap, "cycled"][1]:
                cycle_overflow_differences.append(n)
        for name in ("oldest", "cycled"):
            if values[1, name][0] != values[2, name][0]:
                cap_baseline_differences.append(n)
            if values[1, name][1] != values[2, name][1]:
                cap_overflow_differences.append(n)
        rows.append(entry)
    cycle_baseline_differences = sorted(set(cycle_baseline_differences))
    cycle_overflow_differences = sorted(set(cycle_overflow_differences))
    cap_baseline_differences = sorted(set(cap_baseline_differences))
    cap_overflow_differences = sorted(set(cap_overflow_differences))
    require(cycle_baseline_differences == [3, 4] and
            cycle_overflow_differences == [] and
            cap_baseline_differences == [] and
            cap_overflow_differences == list(range(4, AGGREGATE_MAX_ORDER + 1)),
            (cycle_baseline_differences, cycle_overflow_differences,
             cap_baseline_differences, cap_overflow_differences))
    fourth = next(row for row in rows if row["order"] == 4)
    fourth_values = {(m["cap"], m["deep_assignment"]): m for m in fourth["models"]}
    require(fourth_values[1, "oldest"]["baseline_layers"] == [[1, 1], [2, 2], [3, 1]] and
            fourth_values[1, "cycled"]["baseline_layers"] == [[1, 1], [2, 2], [4, 1]] and
            fourth_values[1, "oldest"]["overflow_layers"] == [[3, 1]] and
            fourth_values[2, "oldest"]["overflow_layers"] == [[2, 1]],
            fourth)
    return {
        "orders": [3, AGGREGATE_MAX_ORDER],
        "orders_checked": len(rows),
        "four_model_evaluations_per_order": 4,
        "baseline_stable_fan_preserved_in_every_model": True,
        "baseline_independent_of_cap_in_every_order": True,
        "overflow_independent_of_deep_assignment_in_every_order": True,
        "cycle_changes_baseline_distribution_orders": cycle_baseline_differences,
        "cycle_changes_overflow_distribution_orders": cycle_overflow_differences,
        "cap_changes_baseline_distribution_orders": cap_baseline_differences,
        "cap_changes_overflow_distribution_orders": cap_overflow_differences,
        "order4_separation": {
            "oldest_baseline_layers": fourth_values[1, "oldest"]["baseline_layers"],
            "cycled_baseline_layers": fourth_values[1, "cycled"]["baseline_layers"],
            "cap1_overflow_layers": fourth_values[1, "oldest"]["overflow_layers"],
            "cap2_overflow_layers": fourth_values[2, "cycled"]["overflow_layers"],
            "baseline_change_is_k3_to_k4": True,
            "overflow_change_is_k2_to_k3": True,
        },
        "rows": rows,
    }


def premise_matrix() -> list[dict]:
    return [
        {"premise": "actual path words, area ideals, age window and path-partition inverse",
         "source": "theorems 122.2-122.3, 125.1, 126.2-126.3, 127.1-127.4",
         "status": "actual_path_theorem", "withdrawn_in_round153": False},
        {"premise": "diagonal layer k=r-2",
         "source": "conditional theorem 122.4 and nonidentifiability theorems 123.1-123.3",
         "status": "conditional_on_one_per_layer_and_fixed_r_stability",
         "withdrawn_in_round153": False},
        {"premise": "stable shallow-pair calibration k=i+j",
         "source": "theorems 125.3 and 127.5",
         "status": "conditional_geometric_reading_with_fixed_cell_rigidity_if_retained",
         "withdrawn_in_round153": False},
        {"premise": "oldest-first deep rank assignment",
         "source": "theorems 119.1-119.4 and 126.1-126.5",
         "status": "one_full_coverage_choice_not_actual_target_identification",
         "withdrawn_in_round153": False},
        {"premise": "top cap c=2 and envelope H>=D",
         "source": "conditional uniqueness in section 154 and envelope construction in section 155",
         "status": "forced_only_after_stable_calibration_positivity_and_overflow_symmetry",
         "withdrawn_in_round153": False},
        {"premise": "overflow-contained internal and last Tj age symmetry",
         "source": "sections 153-155",
         "status": "additional_symmetry_assumption_cap1_cap2_separator",
         "withdrawn_in_round153": False},
        {"premise": "additive suffix north count",
         "source": "section 157",
         "status": "actual_letter_statistic_but_not_a_unique_or_target_forcing_premise",
         "withdrawn_in_round153": False},
    ]


def build_analysis() -> dict:
    oldest = afab.oldest_first_assignment(MAX_LAYER)
    cycled = cycled_assignment(oldest)
    cycle = validate_assignment_pair(oldest, cycled)
    old_layers, new_layers = assignment_layers(oldest), assignment_layers(cycled)
    cap = cap_formula_certificate()
    aggregate = aggregate_certificate(old_layers, new_layers)
    direct = [direct_order_certificate(n, old_layers, new_layers)
              for n in range(3, DIRECT_MAX_ORDER + 1)]
    total_paths = sum(row["actual_nonrecursive_paths"] for row in direct)
    total_firewall = sum(row["shallow_type_firewall_paths"] for row in direct)
    changed_deep = sum(row["deep_labels_changed_by_cycle"] for row in direct)
    require((total_paths, total_firewall, changed_deep) == (605, 165, 27),
            (total_paths, total_firewall, changed_deep))
    fourth_records = direct[1]["order4_certificates"]
    require(len(fourth_records) == 3, fourth_records)
    shallow = [row for row in fourth_records if row["labels"]["cap1_oldest"]["kind"] == "shallow_pair"]
    require(len(shallow) == 1 and shallow[0]["path_word"] == "NNENENEN", shallow)
    shallow_cert = shallow[0]
    require(shallow_cert["labels"]["cap1_oldest"]["layer"] == 3 and
            shallow_cert["labels"]["cap2_oldest"]["layer"] == 2 and
            shallow_cert["labels"]["cap1_oldest"] == shallow_cert["labels"]["cap1_cycled"] and
            shallow_cert["labels"]["cap2_oldest"] == shallow_cert["labels"]["cap2_cycled"],
            shallow_cert)
    deep_certs = [row for row in fourth_records if row is not shallow_cert]
    require(len(deep_certs) == 2 and all(
        row["labels"]["cap1_oldest"] == row["labels"]["cap2_oldest"] and
        row["labels"]["cap1_cycled"] == row["labels"]["cap2_cycled"] and
        row["labels"]["cap1_oldest"]["layer"] != row["labels"]["cap1_cycled"]["layer"]
        for row in deep_certs), deep_certs)
    direct_summary = [{key: value for key, value in row.items() if key != "order4_certificates"}
                      for row in direct]
    return {
        "metadata": {
            "witness_kind": "area-four-premise-retraction-two-gauge-audit-round153-v1",
            "round": 153, "date": "2026-12-05",
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "new_subsaturation_candidate_constructed": False,
            "fixed_baseline_changed_or_replaced": False,
            "formal_cap_models_are_existing_premise_audit_models_not_new_candidates": True,
            "formal_deep_cycle_is_not_adopted_as_natural_assignment": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "premise_matrix": premise_matrix(),
        "definitions": {
            "shallow_state": "(i,j,a), n=j+a+1; overflow iff 0<=a<=i",
            "cap_pair": "k_c=min(i+j,n-c), c=1,2; both are pre-existing formal cap models",
            "deep_cycle": "J2:2->4, J3:3->2, P(3;2,3):4->3; all other base labels fixed",
            "baseline": "diagonal + stable shallow pairs + every born deep base orbit; shallow overflow excluded",
            "overflow": "shallow pairs with 0<=a<=i only",
            "type_firewall": "shallow pairs have four rows, h=1 and no (0,2); deep relabeling cannot alter their decoded type",
            "two_gauge_split": "M(c,kappa)=B(kappa) disjoint-union O(c); B is cap-free and O is assignment-free",
        },
        "arbitrary_order_theorems": {
            "both_caps_are_stable_positive_and_unit_Ti": True,
            "cap_gauge_has_support_exactly_on_shallow_overflow": True,
            "deep_cycle_preserves_eligibility_quotas_full_coverage_and_fixed_base_lift": True,
            "deep_cycle_changes_aggregate_baseline_at_orders3_and4": True,
            "deep_cycle_has_no_effect_on_shallow_overflow": True,
            "two_gauges_cannot_simulate_each_other": True,
            "fixed_pair_only_rules_remain_rigid_if_stable_calibration_is_retained": True,
            "future_local_repair_requires_order_age_or_other_nonlocal_path_information": True,
        },
        "cap_certificate": cap,
        "deep_cycle_certificate": cycle,
        "aggregate_certificate": aggregate,
        "direct_orders": direct_summary,
        "minimum_certificates": {
            "order4_shallow_cap_separation": shallow_cert,
            "order4_deep_cycle_separation": deep_certs,
            "last_overflow_symmetry_separates_caps_at_state": [2, 4, 2],
            "stable_cross_symmetry_separates_caps_at_state": [2, 4, 3],
        },
        "branch_criterion": {
            "name": "target-free arbitrary-order discriminant gate",
            "subsaturation_resume_condition": "a path-sensitive arbitrary-order premise distinguishes cap-level freedoms without reading saved targets",
            "baseline_resume_condition": "a path-sensitive arbitrary-order premise selects among full-coverage deep assignments and tracks their aggregate effect",
            "leave_local_framework_condition": "no such discriminant is certified in the current premise package",
            "current_discriminant_certified": False,
            "round154_branch": "leave_local_layer_correction_framework",
            "reason": "premise withdrawal leaves two independent gauges; choosing either would be an additional assumption, not a forced repair",
            "local_route_may_resume_after_a_new_discriminant": True,
            "not_an_impossibility_theorem_for_future_path_geometry": True,
        },
        "summary": {
            "formula_shallow_states_per_cap": cap["stable_states_per_cap"] + cap["overflow_states_per_cap"],
            "formula_overflow_states_per_cap": cap["overflow_states_per_cap"],
            "cap_overflow_differing_states": cap["cap1_minus_cap2_layer_differences_on_overflow_states"],
            "cap_stable_differing_states": cap["cap1_minus_cap2_layer_differences_on_stable_states"],
            "deep_assignment_layers_checked": MAX_LAYER,
            "deep_cycle_changed_bases": cycle["changed_base_count"],
            "aggregate_orders": aggregate["orders_checked"],
            "aggregate_model_evaluations": 4 * aggregate["orders_checked"],
            "cycle_baseline_difference_orders": aggregate["cycle_changes_baseline_distribution_orders"],
            "direct_orders": len(direct),
            "direct_actual_paths": total_paths,
            "direct_shallow_type_firewall_paths": total_firewall,
            "direct_deep_path_labels_changed": changed_deep,
            "direct_four_model_assignments": 4 * total_paths,
            "target_file_read": False,
            "round154_branch": "leave_local_layer_correction_framework",
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_formulas_are_proved_not_inferred_from_finite_replay": True,
            "finite_replay_is_not_an_actual_target_theorem": True,
            "no_saved_residual_or_saved_target_was_read": True,
            "cap1_is_not_endorsed_and_cap2_is_not_replaced": True,
            "deep_cycle_is_not_endorsed_and_oldest_first_is_not_replaced": True,
            "no_target_free_naturalness_discriminant_has_been_constructed": True,
            "future_local_success_is_not_excluded": True,
            "no_actual_individual_exponent_or_complete_target_decomposition_claimed": True,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "witness differs from deterministic reconstruction")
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
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
