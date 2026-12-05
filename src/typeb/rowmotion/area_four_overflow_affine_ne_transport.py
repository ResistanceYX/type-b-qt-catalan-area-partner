#!/usr/bin/env python3
"""Round 144: longitudinal affine NE updates and nonzero anchor defects.

A positive-age NE jump is required to equal u_a+i*v_a, where i is the moving
area-cell coordinate.  Stable calibration then determines every positive-age
correction by a finite telescoping sum.  At an anchor split this update equation,
rather than a common-jump assumption, gives jump u_b+(b+s)v_b and defect s*v_b.
Thus nonzero slopes independently generate nonzero anchor defects.

The main construction is target-free.  A separate saved-residual audit gives an
explicit infinite two-age rule completing orders four through eight and proves
that the whole longitudinal affine class first fails at order nine in the stated
fixed-baseline residual.  The order-nine input is conditional; no actual target,
natural area partner, or individual target exponent is identified.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_adaptive_terminal_decoding as aat
from typeb.rowmotion import area_four_overflow_anchor_cohort_birth as ac
from typeb.rowmotion import area_four_overflow_anchor_transport_defect as atd
from typeb.rowmotion import area_four_overflow_separable_cohorts as sc
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区仿射NE输运.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区仿射NE输运有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 60
FORMULA_MAX_AGE = 12
FORMULA_MAX_Z = 8
DIRECT_MAX_ORDER = 12
AUDIT_MAX_ORDER = 9
RELAXATION_MAX_ORDER = 8


class VerificationError(ValueError):
    """An affine-update, path, residual-audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_i_age(i: int, age: int) -> None:
    require(type(i) is int and i >= 2 and type(age) is int and age >= 1,
            (i, age))


def parameter_value(table: dict[int, int], age: int) -> int:
    require(type(table) is dict and age in table and type(table[age]) is int,
            (table, age))
    return table[age]


def demo_u(age: int) -> int:
    require(type(age) is int and age >= 1, age)
    return age * age - 3 * age + 2


def demo_v(age: int) -> int:
    require(type(age) is int and age >= 1, age)
    return (-1) ** age * (2 * age - 1)


def demo_tables(max_age: int = FORMULA_MAX_ORDER + 1) -> tuple[dict[int, int], dict[int, int]]:
    require(type(max_age) is int and max_age >= 1, max_age)
    return ({age: demo_u(age) for age in range(1, max_age + 1)},
            {age: demo_v(age) for age in range(1, max_age + 1)})


def two_bump_u(age: int) -> int:
    require(type(age) is int and age >= 1, age)
    return -2 if age == 1 else 2 if age == 2 else 0


def two_bump_v(age: int) -> int:
    require(type(age) is int and age >= 1, age)
    return 1 if age == 1 else -1 if age == 2 else 0


def two_bump_tables(max_age: int = FORMULA_MAX_ORDER + 1) -> tuple[dict[int, int], dict[int, int]]:
    require(type(max_age) is int and max_age >= 1, max_age)
    return ({age: two_bump_u(age) for age in range(1, max_age + 1)},
            {age: two_bump_v(age) for age in range(1, max_age + 1)})


def ne_jump(i: int, age: int, u: dict[int, int], v: dict[int, int]) -> int:
    validate_i_age(i, age)
    return parameter_value(u, age) + i * parameter_value(v, age)


def correction(i: int, age: int, u: dict[int, int], v: dict[int, int]) -> int:
    """H_a(i)=sum_{ell=a}^i(u_ell+i*v_ell), with stable boundary H=0."""
    validate_i_age(i, age)
    if age >= i + 1:
        return 0
    return sum(ne_jump(i, ell, u, v) for ell in range(age, i + 1))


def layer(i: int, j: int, age: int, u: dict[int, int], v: dict[int, int]) -> int:
    asow.validate_pair(i, j)
    validate_i_age(i, age)
    return i + j - correction(i, age, u, v)


def two_bump_correction(i: int, age: int) -> int:
    validate_i_age(i, age)
    if age >= i + 1 or age >= 3 or age == 1:
        return 0
    require(age == 2 and 2 <= i, (i, age))
    return 2 - i


def two_bump_layer(i: int, j: int, age: int) -> int:
    asow.validate_pair(i, j)
    return i + j - two_bump_correction(i, age)


def two_bump_closed_form_certificate() -> dict:
    positions = 0
    for i in range(2, 41):
        for age in range(1, i + 2):
            observed = two_bump_correction(i, age)
            expected = 0 if age == 1 or age >= 3 else 2 - i
            require(observed == expected, (i, age, observed, expected))
            if age <= i:
                nxt = two_bump_correction(i, age + 1)
                require(observed - nxt == two_bump_u(age) + i * two_bump_v(age),
                        (i, age, observed, nxt))
            positions += 1
    return {"i_values": [2, 40], "positions_checked": positions,
            "H_age1": 0, "H_age2": "2-i", "H_age_at_least3": 0,
            "stable_boundary_checked": True, "saved_target_read": False}


def anchor_rule_certificate(age: int, z: int, u: dict[int, int], v: dict[int, int],
                            *, actual_paths: bool = False) -> dict:
    split = ac.anchor_split(age, z)
    old_layers, new_layers, path_records = [], [], []
    b = age - 1
    for s, record in enumerate(split["records"]):
        i, j = record["pair_i"], record["pair_j"]
        old_layer = layer(i, j, b, u, v)
        old_layers.append(old_layer)
        if s == 0:
            new_layer = i + j
            require(new_layer == split["stable_calibrated_layer"], (age, z, new_layer))
        else:
            new_layer = layer(i, j, age, u, v)
            new_layers.append(new_layer)
        if actual_paths:
            old_word = asow.shallow_pair_word(i, j, b)
            new_word = asow.shallow_pair_word(i, j, age)
            require(new_word == old_word + "NE" and aat.decode_age(old_word) == b and
                    aat.decode_age(new_word) == age, (age, z, s, old_word, new_word))
            for n, word in ((record["old_order"], old_word), (record["new_order"], new_word)):
                target = asf.cross_pair_target(n, i, j)
                require(research.area(word) == 4 and
                        research.path_cells(word) == asow.pair_cells(i, j) and
                        gsp.path_from_partition(n, target) == word and
                        gsp.root_filter_partition(n, word) == target,
                        (age, z, s, n, word))
            path_records.append({"s": s, "pair_i": i, "pair_j": j,
                                 "old_word": old_word, "new_word": new_word,
                                 "old_layer": old_layer, "new_layer": new_layer,
                                 "new_stable": s == 0})
    checked = atd.transport_certificate(age, z, old_layers, new_layers)
    expected_jumps = [ne_jump(age - 1 + s, b, u, v) for s in range(z + 2)]
    require(checked["all_jumps"] == expected_jumps,
            (age, z, checked["all_jumps"], expected_jumps))
    require(checked["defects"] == [s * parameter_value(v, b) for s in range(1, z + 2)],
            (age, z, checked["defects"], v[b]))
    require(new_layers == [checked["common_calibrated_row"][x] + (x + 1) * v[b]
                           for x in range(z + 1)], (age, z, checked))
    checked["jump_parameters"] = {"u_old_age": u[b], "v_old_age": v[b]}
    checked["defect_law"] = "D_s=s*v_(a-1)"
    if actual_paths:
        checked["path_records"] = path_records
    return checked


def formula_update_certificate() -> dict:
    u, v = demo_tables()
    positions = transitions = stable = overflow = 0
    nonzero_jump_positions = nonzero_slope_ages = 0
    for n in range(4, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                coordinates = asow.pair_coordinates(n, i, j)
                age = coordinates["age"]
                if age == 0:
                    continue
                k = layer(i, j, age, u, v)
                require(k == i + j - correction(i, age, u, v), (n, i, j, age, k))
                positions += 1
                stable += coordinates["stable"]
                overflow += coordinates["overflow"]
                if coordinates["overflow"]:
                    next_k = layer(i, j, age + 1, u, v)
                    jump = ne_jump(i, age, u, v)
                    require(next_k - k == jump, (n, i, j, age, k, next_k, jump))
                    require(asow.shallow_pair_word(i, j, age + 1) ==
                            asow.shallow_pair_word(i, j, age) + "NE",
                            (n, i, j, age))
                    transitions += 1
                    nonzero_jump_positions += jump != 0
                else:
                    require(k == i + j, (n, i, j, age, k))
    nonzero_slope_ages = sum(demo_v(age) != 0 for age in range(1, FORMULA_MAX_ORDER + 1))
    require(nonzero_slope_ages == FORMULA_MAX_ORDER, nonzero_slope_ages)
    return {"orders": [4, FORMULA_MAX_ORDER],
            "positive_age_positions_checked": positions,
            "stable_positions_checked": stable, "positive_overflow_positions_checked": overflow,
            "NE_transitions_checked": transitions, "nonzero_NE_jumps_checked": nonzero_jump_positions,
            "nonzero_slope_ages_checked": nonzero_slope_ages,
            "stable_calibration_and_NE_jump_formula_hold": True,
            "saved_target_read": False}


def anchor_formula_certificate() -> dict:
    u, v = demo_tables()
    splits = old_positions = new_positions = nonzero_defect_splits = 0
    for age in range(3, FORMULA_MAX_AGE + 1):
        for z in range(FORMULA_MAX_Z + 1):
            checked = anchor_rule_certificate(age, z, u, v)
            splits += 1
            old_positions += z + 2
            new_positions += z + 1
            nonzero_defect_splits += not checked["common_jump"]
    require((splits, old_positions, new_positions) == (90, 540, 450),
            (splits, old_positions, new_positions))
    require(nonzero_defect_splits == splits, nonzero_defect_splits)
    return {"ages": [3, FORMULA_MAX_AGE], "z_values": [0, FORMULA_MAX_Z],
            "anchor_splits_checked": splits, "old_path_positions_checked": old_positions,
            "new_overflow_positions_checked": new_positions,
            "nonzero_defect_splits_checked": nonzero_defect_splits,
            "defect_equals_s_times_old_age_slope": True,
            "common_jump_iff_old_age_slope_zero": True,
            "saved_target_read": False}


def separable_row_certificate() -> dict:
    u, v = demo_tables()
    rows = positions = 0
    for age in range(1, FORMULA_MAX_AGE + 1):
        r = sc.anchor(age)
        for z in range(FORMULA_MAX_Z + 1):
            H = [correction(r + x, age, u, v) for x in range(z + 1)]
            A = [value - H[0] for value in H]
            B = [H[0]] * (z + 1)
            layers = [layer(r + x, r + z + 1, age, u, v) for x in range(z + 1)]
            require(layers == [sc.layer_from_AB(age, x, z, A, B) for x in range(z + 1)],
                    (age, z, layers, A, B))
            require(all(sc.separable_H(x, z, A, B) == H[x] for x in range(z + 1)),
                    (age, z, H, A, B))
            rows += 1
            positions += z + 1
    return {"ages": [1, FORMULA_MAX_AGE], "z_values": [0, FORMULA_MAX_Z],
            "rows_checked": rows, "positions_checked": positions,
            "B_is_constant_in_z": True, "A_normalization": "A(0)=0",
            "saved_target_read": False}


def direct_path_certificate() -> dict:
    u, v = demo_tables()
    positions = positive = stable = overflow = transitions = 0
    for n in range(4, DIRECT_MAX_ORDER + 1):
        census = asow.pair_census(n, direct=True, include_records=True)
        for record in census["records"]:
            i, j, age, word = (record["pair_i"], record["pair_j"],
                               record["age"], record["path_word"])
            require(aat.decode_age(word) == age, (n, i, j, age, word))
            positions += 1
            if age == 0:
                continue
            positive += 1
            observed = layer(i, j, age, u, v)
            require(observed == i + j - correction(i, age, u, v), (n, record))
            stable += record["stable"]
            overflow += record["overflow"]
            if record["overflow"]:
                next_word = asow.shallow_pair_word(i, j, age + 1)
                require(next_word == word + "NE", (n, i, j, age, word, next_word))
                require(layer(i, j, age + 1, u, v) - observed == ne_jump(i, age, u, v),
                        (n, i, j, age))
                transitions += 1
    zero = anchor_rule_certificate(3, 0, *two_bump_tables(), actual_paths=True)
    one = anchor_rule_certificate(3, 1, *two_bump_tables(), actual_paths=True)
    require((zero["old_layers"], zero["new_layers"], zero["all_jumps"], zero["defects"]) ==
            ([6, 8], [7], [0, -1], [-1]), zero)
    require((one["old_layers"], one["new_layers"], one["all_jumps"], one["defects"]) ==
            ([7, 9, 11], [8, 9], [0, -1, -2], [-1, -2]), one)
    return {"orders": [4, DIRECT_MAX_ORDER], "actual_shallow_paths_checked": positions,
            "positive_age_paths_checked": positive, "stable_positive_paths_checked": stable,
            "positive_overflow_paths_checked": overflow, "direct_NE_transitions_checked": transitions,
            "two_bump_anchor_z0": zero, "two_bump_anchor_z1": one,
            "explicit_infinite_rule_has_nonzero_anchor_defects": True,
            "path_cells_area_and_partition_inverse_checked": True,
            "saved_target_read": False}


def build_analysis() -> dict:
    """Build only target-free affine-update and actual-path certificates."""
    update = formula_update_certificate()
    anchors = anchor_formula_certificate()
    separable = separable_row_certificate()
    direct = direct_path_certificate()
    bump = two_bump_closed_form_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-affine-NE-transport-round144-v1",
            "round": 144, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "longitudinal_affine_NE_update_theorem_proved": True,
            "nonzero_anchor_defects_generated_by_update_equation": True,
            "stable_i_plus_j_calibration_remains_an_assumption": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "NE_jump": "k_(i,j)(a+1)-k_(i,j)(a)=u_a+i*v_a for 1<=a<=i",
            "stable_boundary": "k_(i,j)(i+1)=i+j",
            "positive_overflow_correction": "H_a(i)=sum_(ell=a)^i(u_ell+i*v_ell), 1<=a<=i",
            "stable_correction": "H_a(i)=0 for a>=i+1",
            "layer": "k_(i,j)(a)=i+j-H_a(i)",
            "anchor_old_age": "b=a-1, i_s=b+s",
            "anchor_jump": "J_s=u_b+(b+s)*v_b",
            "anchor_defect": "D_s=J_s-J_0=s*v_b",
            "common_jump": "D_s=0 for every s iff v_b=0",
            "two_bump_parameters": "(u1,v1)=(-2,1), (u2,v2)=(2,-1), all later parameters zero",
        },
        "arbitrary_order_theorems": {
            "stable_calibration_determines_all_positive_age_corrections": True,
            "every_integer_parameter_sequence_gives_a_stable_calibrated_rule": True,
            "anchor_jump_is_derived_not_assumed": True,
            "anchor_defect_is_s_times_v_old_age": True,
            "nonzero_v_old_age_selects_nonzero_anchor_defects": True,
            "zero_v_old_age_gives_common_jump_with_possibly_nonzero_public_jump": True,
            "positive_age_rules_are_separable_with_B_constant_in_z": True,
            "birth_age_zero_is_not_constrained_by_the_NE_update": True,
            "actual_target_rule_follows": False,
        },
        "formula_update_certificate": update,
        "anchor_formula_certificate": anchors,
        "separable_row_certificate": separable,
        "direct_path_certificate": direct,
        "two_bump_closed_form_certificate": bump,
        "summary": {
            "formula_positive_age_positions": update["positive_age_positions_checked"],
            "formula_NE_transitions": update["NE_transitions_checked"],
            "formula_anchor_splits": anchors["anchor_splits_checked"],
            "formula_nonzero_defect_splits": anchors["nonzero_defect_splits_checked"],
            "separable_rows": separable["rows_checked"],
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_positive_age_paths": direct["positive_age_paths_checked"],
            "two_bump_positions": bump["positions_checked"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "new_object_is_a_cross_age_update_constraint_not_another_arbitrary_age_table": True,
            "parameter_sequences_are_not_selected_by_saved_targets_in_main_construction": True,
            "two_bump_rule_is_an_explicit_formal_example_not_a_naturalness_claim": True,
            "finite_replay_ranges_are_not_theorem_bounds": True,
            "saved_residual_audit_is_not_in_main_witness": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def counter_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def signed_items(values: dict[int, int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def validate_actual_path(n: int, record: dict) -> dict:
    i, j, age, word = (record["pair_i"], record["pair_j"],
                       record["age"], record["path_word"])
    target = asf.cross_pair_target(n, i, j)
    require(word == asow.shallow_pair_word(i, j, age) and research.area(word) == 4 and
            research.path_cells(word) == asow.pair_cells(i, j) and
            gsp.path_from_partition(n, target) == word and
            gsp.root_filter_partition(n, word) == target,
            (n, record, target))
    return {"order": n, "pair_i": i, "pair_j": j, "age": age,
            "naive_layer": i + j, "layer": record["layer"],
            "correction": i + j - record["layer"], "path_word": word,
            "target": list(target)}


def explicit_rule_order(n: int, residual: Counter[int], *, assign_births: bool) -> dict:
    _, overflow = asow.baseline_and_overflow(n)
    forced = Counter()
    positive_records, birth_paths = [], []
    for record in overflow:
        i, j, age = record["pair_i"], record["pair_j"], record["age"]
        if age >= 1:
            k = two_bump_layer(i, j, age)
            forced[k] += 1
            positive_records.append(validate_actual_path(n, {
                "pair_i": i, "pair_j": j, "age": age,
                "layer": k, "path_word": record["path_word"]}))
        else:
            birth_paths.append(record)
    keys = set(residual) | set(forced)
    signed = {key: residual[key] - forced[key] for key in keys}
    negative = {key: value for key, value in signed.items() if value < 0}
    require(sum(signed.values()) == len(birth_paths), (n, signed, len(birth_paths)))
    birth_records = []
    if assign_births:
        require(not negative, (n, negative))
        remaining = []
        for layer_value, multiplicity in sorted(signed.items()):
            require(multiplicity >= 0, (n, layer_value, multiplicity))
            remaining.extend([layer_value] * multiplicity)
        require(len(remaining) == len(birth_paths), (n, len(remaining), len(birth_paths)))
        for record, k in zip(birth_paths, remaining):
            birth_records.append(validate_actual_path(n, {
                "pair_i": record["pair_i"], "pair_j": record["pair_j"], "age": 0,
                "layer": k, "path_word": record["path_word"]}))
        joined = Counter(record["layer"] for record in positive_records + birth_records)
        require(joined == residual, (n, joined, residual))
    return {"order": n, "overflow_paths": len(overflow),
            "positive_age_forced_paths": len(positive_records),
            "free_birth_paths": len(birth_paths),
            "forced_layers": counter_items(forced),
            "saved_residual_layers": counter_items(residual),
            "signed_remainder_layers": signed_items(signed),
            "negative_capacities": signed_items(negative),
            "aggregate_birth_completion_possible": not negative,
            "positive_path_records": positive_records,
            "birth_path_records": birth_records}


def correction_domains(overflow: dict[int, list[dict]], residuals: dict[int, Counter[int]],
                       max_order: int) -> dict[tuple[int, int], list[int]]:
    positions: dict[tuple[int, int], list[tuple[int, int, int]]] = {}
    for n in range(4, max_order + 1):
        for record in overflow[n]:
            age, i, j = record["age"], record["pair_i"], record["pair_j"]
            if age >= 1:
                positions.setdefault((age, i), []).append((n, j, i + j))
    domains = {}
    for key, records in positions.items():
        candidates = []
        for n, j, naive in records:
            support = sorted(residuals[n])
            require(support, (n, "empty residual support"))
            candidates.append({naive - layer_value for layer_value in support})
        domains[key] = sorted(set.intersection(*candidates))
        require(domains[key], (key, records, "empty correction domain"))
    return domains


def relaxation_audit(residuals: dict[int, Counter[int]],
                     overflow: dict[int, list[dict]]) -> dict:
    """Exhaust necessary order-eight H tables without any artificial coefficient bound."""
    domains = correction_domains(overflow, residuals, RELAXATION_MAX_ORDER)
    keys = sorted(domains)
    expected_domains = {
        (1, 2): [0, 1], (1, 3): [0, 1, 2],
        (1, 4): [0, 1, 2, 3], (1, 5): [0, 1, 2, 3, 4],
        (2, 2): [-2, -1, 0], (2, 3): [-2, -1, 0, 1],
        (2, 4): [-2, -1, 0, 1, 2], (3, 3): [-4, -3, -2, -1, 0],
    }
    require(domains == expected_domains, domains)
    positive_by_order = {
        n: [((record["age"], record["pair_i"]), record["naive_layer"])
            for record in overflow[n] if record["age"] >= 1]
        for n in range(4, RELAXATION_MAX_ORDER + 1)
    }
    product_size = 1
    for key in keys:
        product_size *= len(domains[key])
    require(product_size == 36000, product_size)
    compatible = 0
    triple_counts = Counter()
    obstruction_patterns = Counter()
    for values in itertools.product(*(domains[key] for key in keys)):
        h = dict(zip(keys, values))
        # At age one, three completely observed jumps close one second difference.
        differences = [h[1, i] - h[2, i] for i in (2, 3, 4)]
        if 2 * differences[1] != differences[0] + differences[2]:
            continue
        possible = True
        for n in range(4, RELAXATION_MAX_ORDER + 1):
            forced = Counter(naive - h[key] for key, naive in positive_by_order[n])
            if any(forced[layer_value] > residuals[n][layer_value]
                   for layer_value in forced):
                possible = False
                break
        if not possible:
            continue
        compatible += 1
        triple = (h[1, 2], h[2, 2], h[1, 3])
        triple_counts[triple] += 1
        # The three possible order-nine old-path layers; layer nine has zero capacity.
        candidates = (("H1_i2", 9 - h[1, 2]),
                      ("H1_i3", 10 - h[1, 3]),
                      ("H2_i2", 8 - h[2, 2]))
        blocked = tuple(name for name, layer_value in candidates if layer_value == 9)
        obstruction_patterns[blocked] += 1
    require(compatible == 100, compatible)
    require(triple_counts == Counter({(0, 0, 0): 29, (1, -2, 1): 42, (1, -1, 0): 29}),
            triple_counts)
    require(obstruction_patterns == Counter({("H1_i2",): 29, ("H1_i3",): 42, ("H2_i2",): 29}),
            obstruction_patterns)
    branch_data = [
        ((0, 0, 0), "H1_i2", 2, 7, 1, 0, 9),
        ((1, -2, 1), "H1_i3", 3, 7, 1, 1, 9),
        ((1, -1, 0), "H2_i2", 2, 6, 2, -1, 9),
    ]
    branches = []
    for triple, name, i, j, age, correction_value, forced_layer in branch_data:
        word = asow.shallow_pair_word(i, j, age)
        path_record = validate_actual_path(9, {"pair_i": i, "pair_j": j, "age": age,
                                               "layer": forced_layer, "path_word": word})
        require(path_record["correction"] == correction_value and
                residuals[9][9] == 0 and 9 not in residuals[9], path_record)
        branches.append({"triple_H1i2_H2i2_H1i3": list(triple),
                         "relaxed_order8_table_count": triple_counts[triple],
                         "blocked_old_coordinate": name,
                         "order9_path": path_record,
                         "order9_residual_layer9_capacity": residuals[9][9]})
    return {
        "scope": "necessary finite H-table relaxation of every longitudinal affine NE rule",
        "orders_used_for_domains_and_capacities": [4, RELAXATION_MAX_ORDER],
        "correction_domains": {f"{age},{i}": domains[age, i] for age, i in keys},
        "domain_cartesian_product_size": product_size,
        "affine_second_difference": "(H1(4)-H2(4))-2*(H1(3)-H2(3))+(H1(2)-H2(2))=0",
        "signed_capacity_orders_checked": [4, RELAXATION_MAX_ORDER],
        "compatible_relaxed_order8_tables": compatible,
        "this_is_not_a_global_rule_count": True,
        "triple_counts": [{"triple_H1i2_H2i2_H1i3": list(triple), "count": count}
                          for triple, count in sorted(triple_counts.items())],
        "order9_branch_obstructions": branches,
        "every_relaxed_order8_table_has_an_order9_layer9_obstruction": True,
        "order9_residual_support": sorted(residuals[9]),
        "no_artificial_H_or_parameter_bound_used": True,
        "whole_affine_class_cannot_extend_to_order9_in_this_residual": True,
    }


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Isolated finite audit; never called by the target-free main construction."""
    source, residuals = sc.saved_residuals(target_path)
    overflow = {}
    for n in range(4, AUDIT_MAX_ORDER + 1):
        _, overflow[n] = asow.baseline_and_overflow(n)
    rows = [explicit_rule_order(n, residuals[n], assign_births=n <= 8)
            for n in range(4, AUDIT_MAX_ORDER + 1)]
    require(all(not row["negative_capacities"] for row in rows[:5]), rows)
    require(rows[5]["negative_capacities"] == [[9, -2], [10, -1]], rows[5])
    explicit_paths = sum(len(row["positive_path_records"]) + len(row["birth_path_records"])
                         for row in rows[:5])
    require(explicit_paths == sum(len(overflow[n]) for n in range(4, 9)), explicit_paths)
    relaxation = relaxation_audit(residuals, overflow)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-affine-NE-transport-finite-audit-round144-v1",
            "round": 144, "date": "2026-12-05",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "orders7_through9_conditional_saved_targets_used": True,
            "scope": "fixed round-121 diagonal/deep/stable baseline and overflow residual",
            "rule_class": "stable calibration and positive-age NE jump u_a+i*v_a; birth corrections free",
            "explicit_infinite_rule_completes_orders": [4, 8],
            "whole_affine_class_first_failure_order_in_stated_residual": 9,
            "whole_general_separable_class_excluded": False,
            "j_dependent_or_nonaffine_updates_excluded": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "order10_saved_residual_available": False,
            "original_problem_solved": False,
        },
        "saved_target_source": source,
        "explicit_two_bump_rule": {
            "parameters": {"u1": -2, "v1": 1, "u2": 2, "v2": -1,
                           "all_ages_at_least3": {"u": 0, "v": 0}},
            "closed_positive_corrections": {"age1": 0, "age2": "2-i", "age_at_least3": 0},
            "nonzero_anchor_defect_at_age3": "D_s=-s",
            "orders": rows,
            "first_failure_order": 9,
            "explicit_path_assignments_orders4_through8": explicit_paths,
        },
        "whole_class_order8_relaxation": relaxation,
        "conclusion": {
            "nonzero_anchor_defect_rule_matches_saved_residual_through_order8": True,
            "whole_affine_NE_class_first_fails_at_order9_in_stated_residual": True,
            "order9_obstruction_is_absence_of_layer9_in_all_three_branches": True,
            "this_is_a_finite_conditional_class_falsification": True,
            "does_not_exclude_general_separable_or_nonaffine_rules": True,
            "does_not_identify_actual_individual_target_exponents": True,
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
    relaxation = rebuilt["whole_class_order8_relaxation"]
    return {"explicit_infinite_rule_completes_through_order": 8,
            "explicit_rule_has_nonzero_anchor_defects": True,
            "relaxed_order8_tables": relaxation["compatible_relaxed_order8_tables"],
            "whole_affine_class_first_failure_order": 9,
            "whole_general_separable_class_excluded": False,
            "original_problem_solved": False}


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
