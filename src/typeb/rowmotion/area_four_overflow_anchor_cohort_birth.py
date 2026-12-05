#!/usr/bin/env python3
"""Round 142: anchor cohort splitting and calibrated signature generation.

For every age a>=3 and z>=0, the order-(2a+1+z) age-(a-1) row
P_s=(a-1+s,a+z+1), 0<=s<=z+1, crosses to order 2a+2+z by appending NE.
P_0 becomes stable; the other paths are exactly the new age-a row with
horizontal coordinates x=0,...,z.  Cohort birth is therefore a coordinate
reclassification of old paths, not the birth of new paths.

Path geometry alone assigns no numerical layer jump.  If one separately adopts
stable calibration k=i+j and a common jump on this splitting row, then the new
row is the old tail plus a constant.  This gives exact generation formulas for
the newborn layer, first-step difference, curvatures and canonical A,B tables.
An isolated saved-residual audit measures the finite identifying power of those
extra assumptions.  Neither assumption is claimed as an actual-target theorem.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_separable_cohorts as sc
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区锚点cohort分裂.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区锚点cohort分裂有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_AGE = 12
FORMULA_MAX_Z = 10
DIRECT_MAX_AGE = 8
DIRECT_MAX_Z = 6
SYNTHETIC_MAX_AGE = 10
SYNTHETIC_MAX_Z = 9
AUDIT_MAX_ORDER = 9


class VerificationError(ValueError):
    """An anchor-split, calibrated-signature, audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_anchor_age_z(age: int, z: int) -> None:
    require(type(age) is int and age >= 3 and type(z) is int and z >= 0,
            (age, z))


def anchor_split(age: int, z: int) -> dict:
    """The arbitrary-order actual-coordinate split at one cohort anchor."""
    validate_anchor_age_z(age, z)
    old_order = 2 * age + 1 + z
    new_order = old_order + 1
    old_age = age - 1
    j = age + z + 1
    require(sc.birth_order(age) + z == new_order and
            sc.birth_order(old_age) + z + 1 == old_order,
            (age, z, old_order, new_order))
    records = []
    for s in range(z + 2):
        i = age - 1 + s
        old_coordinates = asow.pair_coordinates(old_order, i, j)
        new_coordinates = asow.pair_coordinates(new_order, i, j)
        require(old_coordinates["age"] == old_age and
                old_coordinates["overflow"] and
                new_coordinates["age"] == age and
                new_coordinates["stable"] == (s == 0) and
                new_coordinates["overflow"] == (s > 0),
                (age, z, s, old_coordinates, new_coordinates))
        if s == 0:
            require(i + j == new_order - 2 == 2 * age + z,
                    (age, z, "stable boundary equality"))
            new_x = None
        else:
            new_x = s - 1
            require(0 <= new_x <= z and i == age + new_x and
                    j == age + z + 1, (age, z, s, new_x))
        records.append({
            "s": s, "pair_i": i, "pair_j": j,
            "old_order": old_order, "old_age": old_age,
            "old_x": s, "old_z": z + 1,
            "new_order": new_order, "new_age": age,
            "new_x": new_x, "new_z": z if s else None,
            "new_stable": s == 0, "new_overflow": s > 0,
            "word_suffix": "NE",
        })
    require([row["new_x"] for row in records[1:]] == list(range(z + 1)),
            (age, z, "new cohort coordinates"))
    return {
        "age": age, "z": z, "old_order": old_order,
        "new_order": new_order, "old_age": old_age,
        "old_row_length": z + 2, "new_row_length": z + 1,
        "stable_calibrated_layer": 2 * age + z,
        "records": records,
    }


def calibrated_row(old_layers: list[int] | tuple[int, ...],
                   age: int, z: int) -> list[int]:
    """Old tail plus the stable-end-calibrated common jump.

    This function implements two explicit assumptions; it is not a theorem
    forced by path geometry alone.
    """
    validate_anchor_age_z(age, z)
    require(type(old_layers) in (list, tuple) and len(old_layers) == z + 2 and
            all(type(value) is int for value in old_layers), (age, z, old_layers))
    jump = 2 * age + z - old_layers[0]
    layers = [value + jump for value in old_layers[1:]]
    require(layers == [2 * age + z + old_layers[x + 1] - old_layers[0]
                       for x in range(z + 1)], (age, z, old_layers, layers))
    return layers


def generated_signature(age: int, z: int, old_w: int,
                        old_curvatures: list[int] | tuple[int, ...]) -> dict:
    """Generate the complete new-age signature from an old-age signature."""
    validate_anchor_age_z(age, z)
    require(type(old_w) is int and type(old_curvatures) in (list, tuple) and
            len(old_curvatures) >= max(1, z) and
            all(type(value) is int for value in old_curvatures[:max(1, z)]),
            (age, z, old_w, old_curvatures))
    u = [2 * age + row + old_w for row in range(z + 1)]
    w = old_w + old_curvatures[0]
    curvatures = list(old_curvatures[1:z])
    row = sc.signature_row(age, z, u, w, curvatures)
    require(row["B"] == [1 - old_w] * (z + 1), (age, z, row["B"], old_w))
    if z == 0:
        require(row["layers"] == [2 * age + old_w], (age, z, row))
    else:
        require(row["w"] == w and row["curvatures"] == curvatures,
                (age, z, row, w, curvatures))
    return row


def formula_anchor_certificate() -> dict:
    splits = paths = stable = overflow = positions = 0
    for age in range(3, FORMULA_MAX_AGE + 1):
        for z in range(FORMULA_MAX_Z + 1):
            split = anchor_split(age, z)
            splits += 1
            paths += len(split["records"])
            stable += sum(row["new_stable"] for row in split["records"])
            overflow += sum(row["new_overflow"] for row in split["records"])
            positions += split["new_row_length"]
    require((splits, paths, stable, overflow, positions) ==
            (110, 770, 110, 660, 660),
            (splits, paths, stable, overflow, positions))
    return {
        "ages": [3, FORMULA_MAX_AGE], "z_values": [0, FORMULA_MAX_Z],
        "anchor_splits_checked": splits, "old_paths_checked": paths,
        "stable_destinations_checked": stable,
        "new_overflow_positions_checked": overflow,
        "new_cohort_positions_checked": positions,
        "every_split_has_one_stable_and_z_plus_1_overflow_destinations": True,
        "cohort_birth_is_path_reclassification": True,
        "numerical_jump_forced_by_geometry": False,
        "saved_target_read": False,
    }


def direct_anchor_certificate() -> dict:
    splits = paths = stable = overflow = word_pairs = 0
    example = None
    for age in range(3, DIRECT_MAX_AGE + 1):
        for z in range(DIRECT_MAX_Z + 1):
            split = anchor_split(age, z)
            splits += 1
            for record in split["records"]:
                i, j = record["pair_i"], record["pair_j"]
                old_order, new_order = record["old_order"], record["new_order"]
                old_word = asow.shallow_pair_word(i, j, age - 1)
                new_word = asow.shallow_pair_word(i, j, age)
                require(new_word == old_word + "NE", (record, old_word, new_word))
                cells = asow.pair_cells(i, j)
                for n, word in ((old_order, old_word), (new_order, new_word)):
                    target = asf.cross_pair_target(n, i, j)
                    gsp.validate_word(n, word)
                    require(research.area(word) == 4 and
                            research.path_cells(word) == cells and
                            gsp.path_from_partition(n, target) == word and
                            gsp.root_filter_partition(n, word) == target,
                            (record, n, word, target, cells))
                    word_pairs += 1
                paths += 1
                stable += record["new_stable"]
                overflow += record["new_overflow"]
                if age == 3 and z == 1:
                    if example is None:
                        example = {"stable_end": [], "overflow_members": []}
                    item = {"pair": [i, j], "old_word": old_word,
                            "new_word": new_word,
                            "new_stable": record["new_stable"],
                            "new_x": record["new_x"]}
                    example["stable_end" if record["new_stable"] else
                            "overflow_members"].append(item)
    require((splits, paths, stable, overflow, word_pairs) ==
            (42, 210, 42, 168, 420),
            (splits, paths, stable, overflow, word_pairs))
    require(example is not None and len(example["stable_end"]) == 1 and
            len(example["overflow_members"]) == 2, example)
    return {
        "ages": [3, DIRECT_MAX_AGE], "z_values": [0, DIRECT_MAX_Z],
        "anchor_splits_checked": splits, "actual_old_paths_checked": paths,
        "actual_old_and_new_words_checked": word_pairs,
        "stable_destinations_checked": stable,
        "overflow_destinations_checked": overflow,
        "every_new_word_is_old_word_plus_NE": True,
        "area_cells_and_root_filter_partition_inverse_checked": True,
        "age3_z1_example": example,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def synthetic_signature_certificate() -> dict:
    rows = positions = births = inverse_evaluations = 0
    for age in range(3, SYNTHETIC_MAX_AGE + 1):
        old_age = age - 1
        old_w = 2 * age - 5
        old_c = [(-1 if h % 2 else 1) * (age + 2 * h)
                 for h in range(1, 13)]
        for z in range(SYNTHETIC_MAX_Z + 1):
            old_z = z + 1
            old_u = [3 * old_age + q * q - q for q in range(old_z + 1)]
            old = sc.signature_row(old_age, old_z, old_u, old_w, old_c)
            direct = calibrated_row(old["layers"], age, z)
            new = generated_signature(age, z, old_w, old_c)
            require(new["layers"] == direct, (age, z, new["layers"], direct))
            require(new["B"] == [1 - old_w] * (z + 1), (age, z, new["B"]))
            for x, layer in enumerate(direct):
                require(sc.layer_from_AB(age, x, z, new["A"], new["B"]) == layer,
                        (age, z, x, layer, new))
                inverse_evaluations += 1
            births += z == 0
            rows += 1
            positions += z + 1
    require((rows, positions, births, inverse_evaluations) ==
            (80, 440, 8, 440), (rows, positions, births, inverse_evaluations))
    return {
        "ages": [3, SYNTHETIC_MAX_AGE], "z_values": [0, SYNTHETIC_MAX_Z],
        "generated_rows_checked": rows, "generated_positions_checked": positions,
        "birth_rows_checked": births,
        "canonical_AB_inverse_evaluations": inverse_evaluations,
        "direct_old_tail_formula_equals_signature_reconstruction": True,
        "new_B_is_constant_one_minus_old_w": True,
        "all_inputs_are_target_free_synthetic_signatures": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build only target-free geometry and conditional signature generation."""
    formula = formula_anchor_certificate()
    direct = direct_anchor_certificate()
    synthetic = synthetic_signature_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-anchor-cohort-split-round142-v1",
            "round": 142, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "arbitrary_order_anchor_path_split_proved": True,
            "stable_i_plus_j_calibration_is_an_explicit_assumption": True,
            "common_age_jump_is_an_explicit_naturalness_assumption": True,
            "path_geometry_alone_forces_common_age_jump": False,
            "conditional_signature_generation_proved": True,
            "finite_saved_target_audit_in_main_witness": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "domain": "a>=3, z>=0, N=2a+2+z, P_s=(a-1+s,a+z+1), 0<=s<=z+1",
            "old_coordinates": "order N-1, age a-1, row z+1, horizontal coordinate s",
            "actual_path_transition": "every P_s appends NE and preserves its four area cells",
            "split": "P_0 becomes stable at N; P_(x+1), 0<=x<=z, is exactly new age a, row z, coordinate x",
            "stable_boundary": "P_0 has i+j=N-2=2a+z",
            "cohort_birth_meaning": "a coordinate reclassification of old paths, not creation of paths",
            "geometry_does_not_assign_numerical_layer_jumps": True,
            "extra_assumptions": ["stable layer calibration k=i+j",
                                  "one common layer jump J_(a,z) on the whole old splitting row"],
            "conditional_common_jump": "J_(a,z)=2a+z-K_0",
            "conditional_new_row": "L_x=2a+z+K_(x+1)-K_0",
            "conditional_signature": "u_z^a=2a+z+w_(a-1); w_a=w_(a-1)+c_1^(a-1); c_h^a=c_(h+1)^(a-1)",
            "conditional_B": "B^a(z)=1-w_(a-1), constant in z",
            "conditional_birth_layer": "nu_a=2a+w_(a-1)",
            "next_two_point_row": "(2a+1+w_(a-1),2a+1+2w_(a-1)+c_1^(a-1))",
            "actual_target_rule_identified": False,
        },
        "formula_anchor_certificate": formula,
        "direct_anchor_certificate": direct,
        "synthetic_signature_certificate": synthetic,
        "summary": {
            "formula_anchor_splits": formula["anchor_splits_checked"],
            "formula_old_paths": formula["old_paths_checked"],
            "direct_actual_old_paths": direct["actual_old_paths_checked"],
            "direct_old_and_new_words": direct["actual_old_and_new_words_checked"],
            "synthetic_generated_rows": synthetic["generated_rows_checked"],
            "synthetic_generated_positions": synthetic["generated_positions_checked"],
            "path_geometry_alone_forces_common_age_jump": False,
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_geometry_is_only_coordinate_split_and_NE_transport": True,
            "signature_formulas_require_both_explicit_calibration_assumptions": True,
            "finite_replay_ranges_are_not_theorem_bounds": True,
            "saved_residual_counts_are_not_in_main_witness": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


ANCHOR_HISTORY = {
    4: {0: (3,)},
    5: {0: (4, 5), 1: (4,)},
    6: {0: (5, 6, 7), 1: (5, 5), 2: (6,)},
    7: {0: (6, 7, 8, 8), 1: (7, 7, 7), 2: (8, 9)},
    8: {0: (7, 8, 9, 9, 10), 1: (9, 9, 9, 10),
        2: (10, 11, 11), 3: (7,)},
    9: {0: (11, 12, 13, 13, 14, 8), 1: (11, 11, 11, 12, 10),
        2: (11, 12, 12, 11), 3: (8, 8)},
}


def predicted_age3_rows(parent: dict[int, tuple[int, ...]]) -> tuple[int, tuple[int, int]]:
    """The calibrated age-three birth and its forced two-point next row."""
    require(type(parent) is dict and set(parent) == {0, 1, 2, 3}, parent)
    old = parent[2]
    require(type(old) is tuple and len(old) == 3 and
            type(parent[3]) is tuple and len(parent[3]) == 1, parent)
    w = old[1] - old[0]
    curvature = old[2] - 2 * old[1] + old[0]
    birth = 6 + w
    row = (7 + w, 7 + 2 * w + curvature)
    require(row == (7 + w, 7 + old[2] - old[0]), (parent, row))
    return birth, row


def global_anchor_audit(states_by_order: dict[int, list[dict]],
                        residual: Counter[int]) -> dict:
    """Exhaust the anchored order-nine transitions from all reachable parents."""
    parents = states_by_order[8]
    require(len(parents) == 84025, len(parents))
    birth_census: Counter[int] = Counter()
    compatible = 0
    predicted_in_support = 0
    cartesian = direct = recursive = 0
    parent_histogram: Counter[int] = Counter()
    age3_census: Counter[tuple[int, int]] = Counter()
    unique_states = {}
    for parent in parents:
        birth, predicted = predicted_age3_rows(parent)
        if parent[3][0] != birth:
            continue
        compatible += 1
        birth_census[birth] += 1
        if not sc.counter_leq(Counter(predicted), residual):
            continue
        predicted_in_support += 1
        candidates = {age: sc.candidate_rows(parent[age], residual)
                      for age in (0, 1, 2)}
        candidates[3] = [predicted]
        solutions = sc.combine_exact((0, 1, 2, 3), candidates, residual)
        local_cartesian = local_direct = 0
        for rows in itertools.product(*(candidates[age] for age in (0, 1, 2, 3))):
            local_cartesian += 1
            joined = Counter(itertools.chain.from_iterable(rows))
            local_direct += joined == residual
        require(local_direct == len(solutions),
                (parent, predicted, local_cartesian, local_direct, len(solutions)))
        cartesian += local_cartesian
        direct += local_direct
        recursive += len(solutions)
        if solutions:
            parent_histogram[len(solutions)] += 1
        for state in solutions:
            age3_census[state[3]] += 1
            unique_states[sc.row_key(state)] = state
    require((compatible, predicted_in_support) == (8055, 1464),
            (compatible, predicted_in_support))
    require(birth_census == Counter({7: 6540, 8: 1356, 9: 159}), birth_census)
    require(cartesian == 1497412, cartesian)
    require(direct == recursive == len(unique_states) == 3507,
            (direct, recursive, len(unique_states)))
    require(parent_histogram == Counter({3: 171, 6: 269, 9: 76, 12: 58}),
            parent_histogram)
    require(sum(count * parents_for_count
                for count, parents_for_count in parent_histogram.items()) == 3507,
            parent_histogram)
    require(age3_census == Counter({(8, 8): 3144, (8, 10): 327, (10, 8): 36}),
            age3_census)
    return {
        "scope": "all exact order-nine transitions from deduplicated reachable order-eight current states satisfying the explicit anchor assumptions",
        "order8_reachable_current_states": len(parents),
        "anchor_birth_compatible_current_states": compatible,
        "birth_layer_census": sc.counter_items(birth_census),
        "predicted_age3_row_contained_in_residual_parents": predicted_in_support,
        "parents_with_at_least_one_exact_completion": sum(parent_histogram.values()),
        "parents_by_exact_completion_count": [[count, parent_histogram[count]]
                                               for count in sorted(parent_histogram)],
        "cartesian_candidates_checked": cartesian,
        "direct_full_cartesian_exact_completions": direct,
        "recursive_capacity_exact_completions": recursive,
        "unique_order9_current_states": len(unique_states),
        "age3_row_census": [
            {"layers": list(row), "first_step_difference": row[1] - row[0],
             "exact_completion_count": age3_census[row]}
            for row in sorted(age3_census)
        ],
        "recursive_and_direct_counts_agree": True,
        "current_states_not_historical_rule_tables": True,
        "whole_order9_general_separable_class_exhausted": False,
        "saved_target_read": True,
    }


def explicit_history_certificate(residuals: dict[int, Counter[int]],
                                 states_by_order: dict[int, list[dict]]) -> dict:
    rows = []
    path_records = []
    census_keys = {n: {sc.row_key(state) for state in states_by_order[n]}
                   for n in range(4, 9)}
    for n in range(4, AUDIT_MAX_ORDER + 1):
        state = ANCHOR_HISTORY[n]
        require(set(state) == set(sc.active_ages(n)), (n, state.keys()))
        require(all(len(state[age]) == sc.cohort_length(n, age) for age in state),
                (n, state))
        if n <= 8:
            require(sc.row_key(state) in census_keys[n],
                    (n, "anchor history absent from exhaustive census"))
        joined = Counter(itertools.chain.from_iterable(state.values()))
        require(joined == residuals[n], (n, joined, residuals[n]))
        if n > 4:
            previous = ANCHOR_HISTORY[n - 1]
            for age in previous:
                new = state[age]
                old = previous[age]
                shift = new[0] - old[0]
                require(len(new) == len(old) + 1 and
                        new[:-1] == tuple(value + shift for value in old),
                        (n, age, old, new, shift))
        for record in aors.overflow_records(n, direct=True):
            i, j, age = record["pair_i"], record["pair_j"], record["age"]
            r = sc.anchor(age)
            x, z = i - r, j - r - 1
            layer = state[age][x]
            word = record["path_word"]
            target = asf.cross_pair_target(n, i, j)
            require(research.area(word) == 4 and
                    research.path_cells(word) == asow.pair_cells(i, j) and
                    gsp.path_from_partition(n, target) == word and
                    gsp.root_filter_partition(n, word) == target,
                    (n, i, j, word, target))
            path_records.append({
                "order": n, "pair_i": i, "pair_j": j, "age": age,
                "x": x, "z": z, "layer": layer, "path_word": word,
                "target": list(target),
            })
        rows.append({"order": n,
                     "layers": {str(age): list(state[age]) for age in sorted(state)},
                     "residual_counter": sc.counter_items(joined)})
    require(len(path_records) == 49, len(path_records))
    require(Counter(record["layer"] for record in path_records) ==
            Counter(itertools.chain.from_iterable(
                residuals[n].elements() for n in range(4, 10))),
            "anchor explicit path records")
    birth = calibrated_row(ANCHOR_HISTORY[7][2], 3, 0)
    next_row = calibrated_row(ANCHOR_HISTORY[8][2], 3, 1)
    require(birth == list(ANCHOR_HISTORY[8][3]) == [7] and
            next_row == list(ANCHOR_HISTORY[9][3]) == [8, 8],
            (birth, next_row))
    parent_birth, parent_prediction = predicted_age3_rows(ANCHOR_HISTORY[8])
    require(parent_birth == 7 and parent_prediction == (8, 8),
            (parent_birth, parent_prediction))
    signatures = sc.history_signatures(ANCHOR_HISTORY)
    for record in path_records:
        signature = signatures[str(record["age"])]
        require(sc.layer_from_AB(record["age"], record["x"], record["z"],
                                 signature["A"], signature["B"]) == record["layer"],
                record)
    require(signatures["3"]["u"] == [7, 8] and signatures["3"]["w"] == 0 and
            signatures["3"]["A"] == [0, 1] and signatures["3"]["B"] == [0, 0],
            signatures["3"])
    return {
        "orders": [4, AUDIT_MAX_ORDER], "rows": rows,
        "canonical_signatures": signatures,
        "actual_path_records": path_records,
        "total_actual_overflow_paths_represented": len(path_records),
        "every_old_cohort_prefix_is_a_uniform_translation": True,
        "age3_anchor_birth_and_first_step_generation_checked": True,
        "age3_birth_row": birth, "age3_next_row": next_row,
        "every_mixed_defect_is_zero_by_A_plus_B_form": True,
        "area_cells_and_partition_inverse_checked_for_all_49_paths": True,
        "orders7_through9_are_conditional_saved_targets": True,
        "history_is_one_completion_not_the_identified_actual_rule": True,
    }


def round141_fixed_parent_contrast(residual: Counter[int]) -> dict:
    """Filter the old ninety completions without calling them globally invalid."""
    parent = sc.EXPLICIT_HISTORY[8]
    birth, predicted = predicted_age3_rows(parent)
    require(parent[3][0] == birth == 7 and predicted == (8, 4),
            (parent, birth, predicted))
    candidates = {age: sc.candidate_rows(parent[age], residual)
                  for age in (0, 1, 2, 3)}
    completions = sc.combine_exact((0, 1, 2, 3), candidates, residual)
    cartesian = 0
    for _ in itertools.product(*(candidates[age] for age in (0, 1, 2, 3))):
        cartesian += 1
    require(len(completions) == 90 and cartesian == 51000,
            (len(completions), cartesian))
    retained = [state for state in completions if state[3] == predicted]
    require(not retained and 4 not in residual, (retained, residual))
    require(completions[0][3] == (13, 14) and completions[1][3] == (14, 13),
            completions[:2])
    return {
        "scope": "only the fixed round-141 order-eight parent and its ninety old completions",
        "parent_age2_layers": list(parent[2]),
        "calibrated_birth_layer": birth,
        "existing_birth_layer_matches_calibration": True,
        "forced_order9_age3_row": list(predicted),
        "round141_cartesian_candidates": cartesian,
        "round141_exact_completions": len(completions),
        "old_completions_retained_by_new_anchor_subclass": len(retained),
        "forced_second_value_4_absent_from_order9_residual_support": True,
        "old_first_two_age3_rows": [list(completions[0][3]), list(completions[1][3])],
        "general_separable_class_falsified": False,
        "actual_target_excluded": False,
        "whole_order9_general_separable_class_exhausted": False,
    }


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Isolated finite audit; the main construction never calls this function."""
    source, residuals = sc.saved_residuals(target_path)
    census, states_by_order = sc.reachable_census(residuals)
    global_audit = global_anchor_audit(states_by_order, residuals[9])
    explicit = explicit_history_certificate(residuals, states_by_order)
    contrast = round141_fixed_parent_contrast(residuals[9])
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-anchor-cohort-split-finite-audit-round142-v1",
            "round": 142, "date": "2026-12-05",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "orders7_through9_conditional_saved_targets_used": True,
            "global_reachable_current_row_state_census_orders": [4, 8],
            "order8_reachable_current_states": 84025,
            "order9_anchor_subclass_from_reachable_parents_exhausted": True,
            "whole_order9_general_separable_class_exhausted": False,
            "whole_order9_current_state_census_performed": False,
            "stable_i_plus_j_calibration_is_an_explicit_assumption": True,
            "common_age_jump_is_an_explicit_naturalness_assumption": True,
            "path_geometry_alone_forces_common_age_jump": False,
            "exact_completion_count_is_not_historical_rule_table_count": True,
            "order10_saved_residual_available": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "saved_target_source": source,
        "saved_residual_layers": {str(n): sc.counter_items(residuals[n])
                                  for n in sorted(residuals)},
        "global_current_row_state_census": {
            "rows": census,
            "meaning": "distinct current-order layer tables reachable by some stable history; not historical rule counts",
            "no_order9_global_census_claimed": True,
        },
        "global_anchor_order9_audit": global_audit,
        "explicit_anchor_completion": explicit,
        "round141_fixed_parent_contrast": contrast,
        "conclusion": {
            "common_jump_compresses_but_does_not_uniquely_identify_first_step_difference": True,
            "exact_age3_first_step_differences": [-2, 0, 2],
            "anchor_subclass_has_3507_exact_transitions_or_current_states_in_the_stated_scope": True,
            "3507_is_not_a_count_of_actual_candidate_rules": True,
            "round141_old_90_completions_do_not_satisfy_the_new_subclass_at_that_parent": True,
            "general_separable_class_excluded": False,
            "actual_target_rule_identified": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def verify_audit_witness(path: str | Path = DEFAULT_AUDIT_WITNESS,
                         target_path: str | Path = DEFAULT_TARGETS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_saved_target_audit(target_path)
    require(raw == rebuilt, "saved audit witness differs from deterministic reconstruction")
    audit = rebuilt["global_anchor_order9_audit"]
    return {
        "order8_reachable_current_states": audit["order8_reachable_current_states"],
        "anchor_birth_compatible_current_states":
            audit["anchor_birth_compatible_current_states"],
        "anchor_exact_transitions_or_current_states":
            audit["recursive_capacity_exact_completions"],
        "parents_with_solutions": audit["parents_with_at_least_one_exact_completion"],
        "whole_order9_general_separable_class_exhausted": False,
        "path_geometry_alone_forces_common_age_jump": False,
        "original_problem_solved": False,
    }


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
    action.add_argument("--audit-output")
    action.add_argument("--verify-audit", nargs="?", const=str(DEFAULT_AUDIT_WITNESS))
    action.add_argument("--target-audit", nargs="?", const=str(DEFAULT_TARGETS))
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
    elif args.verify_audit is not None:
        print(json.dumps(verify_audit_witness(args.verify_audit), ensure_ascii=False, indent=2))
    elif args.target_audit is not None:
        print(json.dumps(build_saved_target_audit(args.target_audit), ensure_ascii=False, indent=2))
    elif args.audit_output:
        write_new(build_saved_target_audit(), Path(args.audit_output))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
