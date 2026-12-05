#!/usr/bin/env python3
"""Standard-library independent replay of the round-152 residual obstruction.

No project module or saved-target file is read.  The saved source string and the
six fixed residual distributions are literal isolated-audit inputs.  Every
actual overflow word, its four area cells, root-filter partition and inverse,
saturation floor, north-count/unit layers, all 49 records and all summaries are
independently reconstructed, then compared field by field and byte for byte.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区饱和地板残差障碍.json"
SOURCE = ("adjacent committed source_data records: published/cyclic n<=4, "
          "reported direct-computation n=5,6, conditional SL2-string "
          "completions n=7,8,9")
RESIDUAL_INPUT = {
    4: [[3, 1]],
    5: [[4, 2], [5, 1]],
    6: [[5, 3], [6, 2], [7, 1]],
    7: [[6, 1], [7, 4], [8, 3], [9, 1]],
    8: [[7, 2], [8, 1], [9, 5], [10, 3], [11, 2]],
    9: [[8, 3], [10, 1], [11, 6], [12, 4], [13, 2], [14, 1]],
}


class ReplayError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ReplayError(message)


def integer_items(values):
    return [[key, values[key]] for key in sorted(values) if values[key]]


def birth_word(i, j):
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))
    prefix = "NNENEN" if i == 2 else "NNENEEN" + "EN" * (i - 3) + "N"
    gap = j - i - 1
    return prefix + ("EN" if gap == 0 else "EEN" + "EN" * (gap - 1) + "N")


def suffix_text(age):
    require(type(age) is int and age >= 0, age)
    return "" if age == 0 else "EE" + "NE" * (age - 1)


def shallow_word(i, j, age):
    return birth_word(i, j) + suffix_text(age)


def path_cells(word):
    require(type(word) is str and len(word) % 2 == 0 and set(word) <= {"N", "E"}, word)
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            for left in range(x, capacity):
                cells.add((left, y))
            y += 1
        else:
            x += 1
        require(0 <= x <= y <= 2 * n, (word, step, x, y))
    require((x, y) in ((n - 1, n + 1), (n, n)), (word, x, y))
    return cells


def root_poset_cells(n):
    return {(left, right) for left in range(2 * n) for right in range(2 * n)
            if left < right and left + right <= 2 * n - 1}


def root_filter_partition(n, word):
    ideal = path_cells(word)
    triangular = root_poset_cells(n)
    require(ideal <= triangular, (n, word))
    transformed = {(left, 2 * n - 1 - right) for left, right in triangular - ideal}
    lengths = []
    row_index = 0
    while any(left == row_index for left, _ in transformed):
        row = sorted(right for left, right in transformed if left == row_index)
        require(row == list(range(row_index, row_index + len(row))), (n, word, row_index))
        lengths.append(len(row))
        row_index += 1
    partition = tuple(lengths)
    shifted = {(row, row + column) for row, part in enumerate(partition)
               for column in range(part)}
    require(shifted == transformed and sum(partition) == n * n - len(ideal),
            (n, word, partition))
    return partition


def word_from_ideal(n, ideal):
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [left for left, right in ideal if right == y]
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal, (n, result))
    return result


def path_from_partition(n, partition):
    shifted = {(row, row + column) for row, part in enumerate(partition)
               for column in range(part)}
    root_filter = {(row, 2 * n - 1 - column) for row, column in shifted}
    triangular = root_poset_cells(n)
    require(root_filter <= triangular, (n, partition))
    word = word_from_ideal(n, triangular - root_filter)
    require(root_filter_partition(n, word) == partition, (n, partition, word))
    return word


def expected_pair_partition(n, i, j):
    tail_order = n - 1
    staircase = tuple(range(2 * tail_order - 1, 0, -2))
    losses = [0] * tail_order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    tail = tuple(part - loss for part, loss in zip(staircase, losses)
                 if part - loss > 0)
    return (2 * n - 2,) + tail


def overflow_states(n):
    """Independent age-triangular enumeration in the committed path order."""
    states = []
    for i in range(n - 2, 1, -1):
        for j in range(n - 1, i, -1):
            age = n - j - 1
            if 0 <= age <= i:
                states.append((i, j, age))
    expected = math.comb(n - 2, 2) - max(n - 5, 0) ** 2 // 4
    require(len(states) == expected, (n, len(states), expected))
    return states


def audit_path(n, state, residual):
    i, j, age = state
    require(j + age + 1 == n and 2 <= i < j and 0 <= age <= i, (n, state))
    word = shallow_word(i, j, age)
    cells = path_cells(word)
    expected_cells = {(0, 1), (1, 2), (i, i + 1), (j, j + 1)}
    partition = expected_pair_partition(n, i, j)
    require(len(word) == 2 * n and len(cells) == 4 and cells == expected_cells and
            root_filter_partition(n, word) == partition and
            path_from_partition(n, partition) == word, (n, state, word))
    naive = i + j
    floor = max(0, i - age + 1)
    require(floor == i - age + 1, (n, state, floor))
    saturated = naive - floor
    suffix = suffix_text(age)
    count_h = floor + suffix.count("N")
    unit_h = floor + int("N" in suffix)
    count_k = naive - count_h
    unit_k = naive - unit_h
    required = [naive - layer for layer in sorted(residual)]
    require(saturated == j + age - 1 == n - 2 and
            count_h >= floor and unit_h >= floor and
            suffix.count("N") == max(0, age - 1), (n, state, saturated))
    return {
        "order": n,
        "state": list(state),
        "path_word": word,
        "partition": list(partition),
        "naive_layer": naive,
        "saturation_floor_D": floor,
        "saturation_layer": saturated,
        "required_corrections_from_residual_support": required,
        "envelope_feasible": any(value >= floor for value in required),
        "count_correction": count_h,
        "count_layer": count_k,
        "count_layer_in_residual_support": count_k in residual,
        "unit_correction": unit_h,
        "unit_layer": unit_k,
        "unit_layer_in_residual_support": unit_k in residual,
        "count_unit_different": count_k != unit_k,
    }


def audit_order(n, residual):
    paths = [audit_path(n, state, residual) for state in overflow_states(n)]
    require(sum(residual.values()) == len(paths), (n, len(paths), residual))
    count_layers = Counter(path["count_layer"] for path in paths)
    unit_layers = Counter(path["unit_layer"] for path in paths)
    positive_layers = Counter(path["count_layer"] for path in paths
                              if path["state"][2] >= 1)
    births = sum(path["state"][2] == 0 for path in paths)
    signed = {key: residual[key] - positive_layers[key]
              for key in set(residual) | set(positive_layers)}
    require(sum(signed.values()) == births, (n, signed, births))
    negative = {key: value for key, value in signed.items() if value < 0}
    support_min = min(residual)
    require(support_min == n - 1 and
            all(path["saturation_layer"] == n - 2 < support_min and
                not path["envelope_feasible"] and
                not path["count_layer_in_residual_support"] and
                not path["unit_layer_in_residual_support"] for path in paths),
            (n, "unified saturation ceiling"))
    return {
        "order": n,
        "overflow_paths": len(paths),
        "birth_paths": births,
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


def certificate_from_path(row, state):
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


def build_analysis():
    residuals = {n: Counter(dict(items)) for n, items in RESIDUAL_INPUT.items()}
    require(sorted(residuals) == list(range(4, 10)) and
            all(sum(residuals[n].values()) == len(overflow_states(n)) for n in residuals),
            "literal residual census")
    rows = [audit_order(n, residuals[n]) for n in range(4, 10)]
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
    require((fourth["path_word"], fourth["naive_layer"], fourth["saturation_floor_D"],
             fourth["required_corrections_from_residual_support"], fourth["count_layer"],
             fourth["unit_layer"]) == ("NNENENEN", 5, 3, [2], 2, 2), fourth)
    require((fifth["path_word"], fifth["naive_layer"], fifth["saturation_floor_D"],
             fifth["required_corrections_from_residual_support"], fifth["count_layer"],
             fifth["unit_layer"]) == ("NNENENENEE", 5, 2, [1, 0], 3, 3), fifth)
    require((eighth["path_word"], eighth["saturation_floor_D"], eighth["count_correction"],
             eighth["count_layer"], eighth["unit_correction"], eighth["unit_layer"],
             eighth["required_corrections_from_residual_support"]) ==
            ("NNENEENNENEENENE", 1, 3, 4, 2, 5, [0, -1, -2, -3, -4]), eighth)
    differing = sorted((row["order"], path["state"]) for row in rows for path in row["paths"]
                       if path["count_unit_different"])
    require(differing == [(8, [3, 4, 3]), (9, [3, 5, 3]), (9, [4, 5, 3])], differing)
    fourth.update({
        "saved_residual_layers": [[3, 1]],
        "class_obstruction": "required H=2 but every envelope has H>=D=3",
        "minimum_failure_order_for_full_count_rule": 4,
        "minimum_failure_order_for_whole_envelope_class": 4,
        "input_provenance": "published/cyclic order-four saved target",
    })
    fifth.update({
        "saved_residual_layers": [[4, 2], [5, 1]],
        "class_obstruction": "required H in {0,1} but positive-age envelope has H>=D=2",
        "minimum_failure_order_for_positive_age_count_with_free_births": 5,
        "input_provenance": "reported direct-computation order-five saved target",
    })
    eighth.update({
        "saved_residual_layers": integer_items(residuals[8]),
        "first_actual_overflow_state_where_count_differs_from_unit": True,
        "count_and_unit_both_below_residual_support": True,
        "input_provenance": "conditional SL2-string completion; supplementary only",
    })
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-saturation-floor-residual-obstruction-round152-v1",
            "round": 152,
            "date": "2026-12-05",
            "audit_only_no_target_free_main_witness": True,
            "target_file_read": True,
            "used_in_main_construction": False,
            "solver_used": False,
            "binary_assignment_variables_used": False,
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
            "C002_proved": False,
            "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "saved_target_source": SOURCE,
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
            "actual_overflow_paths": 49,
            "birth_paths": 21,
            "positive_age_paths": 28,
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


def serialized(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    path = Path(args.witness)
    raw = path.read_bytes()
    loaded = json.loads(raw)
    rebuilt = build_analysis()
    require(loaded == rebuilt, "field-by-field witness mismatch")
    require(raw == serialized(rebuilt), "byte-for-byte witness mismatch")
    digest = hashlib.sha256(raw).hexdigest()
    if args.sha256:
        require(digest == args.sha256, (digest, args.sha256))
    print(json.dumps({"verified": str(path), "bytes": len(raw), "sha256": digest,
                      "summary": rebuilt["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
