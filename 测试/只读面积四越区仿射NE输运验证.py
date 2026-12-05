#!/usr/bin/env python3
"""Standard-library independent replay of both round-144 witnesses.

No project module or saved-target file is read.  Path words, area cells,
root-filter partitions, affine NE updates, anchor defects, explicit birth
assignments and the exhaustive finite H-table relaxation are independently
reconstructed.  Saved residuals and their source string are literal audit inputs.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区仿射NE输运.json"
DEFAULT_AUDIT = ROOT / "见证" / "行运动" / "面积四越区仿射NE输运有限审计.json"
FORMULA_MAX_ORDER = 60
FORMULA_MAX_AGE = 12
FORMULA_MAX_Z = 8
DIRECT_MAX_ORDER = 12
AUDIT_MAX_ORDER = 9
RELAXATION_MAX_ORDER = 8
SOURCE = ("adjacent committed source_data records: published/cyclic n<=4, "
          "reported direct-computation n=5,6, conditional SL2-string completions n=7,8,9")
RESIDUAL_INPUT = {
    4: [[3, 1]], 5: [[4, 2], [5, 1]],
    6: [[5, 3], [6, 2], [7, 1]],
    7: [[6, 1], [7, 4], [8, 3], [9, 1]],
    8: [[7, 2], [8, 1], [9, 5], [10, 3], [11, 2]],
    9: [[8, 3], [10, 1], [11, 6], [12, 4], [13, 2], [14, 1]],
}


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def anchor(age: int) -> int:
    return max(2, age)


def birth_prefix(i: int) -> str:
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"


def birth_word(i: int, j: int) -> str:
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        return prefix + "EN"
    return prefix + "EEN" + "EN" * (gap - 1) + "N"


def shallow_pair_word(i: int, j: int, age: int) -> str:
    birth = birth_word(i, j)
    return birth if age == 0 else birth + "EE" + "NE" * (age - 1)


def decode_age(word: str) -> int:
    if word[-1] == "N":
        return 0
    end, run = len(word), 0
    while end >= 2 and word[end - 2:end] == "NE":
        run += 1
        end -= 2
    require(end >= 2 and word[end - 2:end] == "EE", word)
    return run + 1


def path_cells(word: str) -> set[tuple[int, int]]:
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            for i in range(x, capacity):
                cells.add((i, y))
            y += 1
        else:
            x += 1
        require(0 <= x <= y <= 2 * n, (word, step, x, y))
    return cells


def root_poset_cells(n: int) -> set[tuple[int, int]]:
    return {(i, j) for i in range(2 * n) for j in range(2 * n)
            if i < j and i + j <= 2 * n - 1}


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    ideal = path_cells(word)
    triangular = root_poset_cells(n)
    require(ideal <= triangular, (n, word))
    transformed = {(i, 2 * n - 1 - j) for i, j in triangular - ideal}
    lengths, a = [], 0
    while any(left == a for left, _ in transformed):
        row = sorted(right for left, right in transformed if left == a)
        require(row == list(range(a, a + len(row))), (n, word, a))
        lengths.append(len(row))
        a += 1
    partition = tuple(lengths)
    shifted = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    require(shifted == transformed and sum(partition) == n * n - len(ideal),
            (n, word, partition))
    return partition


def word_from_ideal(n: int, ideal: set[tuple[int, int]]) -> str:
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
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


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    shifted = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    root_filter = {(a, 2 * n - 1 - b) for a, b in shifted}
    triangular = root_poset_cells(n)
    require(root_filter <= triangular, (n, partition))
    word = word_from_ideal(n, triangular - root_filter)
    require(root_filter_partition(n, word) == partition, (n, partition, word))
    return word


def expected_pair_partition(n: int, i: int, j: int) -> tuple[int, ...]:
    order = n - 1
    staircase = tuple(range(2 * order - 1, 0, -2))
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    tail = tuple(part - loss for part, loss in zip(staircase, losses) if part - loss > 0)
    return (2 * n - 2,) + tail


def validate_direct_word(n: int, i: int, j: int, age: int) -> tuple[str, tuple[int, ...]]:
    word = shallow_pair_word(i, j, age)
    cells = path_cells(word)
    require(len(word) == 2 * n and decode_age(word) == age and len(cells) == 4,
            (n, i, j, age, word))
    require(cells == {(0, 1), (1, 2), (i, i + 1), (j, j + 1)},
            (n, i, j, age, word))
    partition = root_filter_partition(n, word)
    require(partition == expected_pair_partition(n, i, j) and
            path_from_partition(n, partition) == word,
            (n, i, j, age, partition))
    return word, partition


def pair_coordinates(n: int, i: int, j: int) -> dict:
    age = n - j - 1
    stable = i + j <= n - 2
    require(age >= 0 and stable == (age >= i + 1), (n, i, j, age))
    return {"age": age, "stable": stable, "overflow": not stable,
            "naive_layer": i + j}


def demo_u(age: int) -> int:
    return age * age - 3 * age + 2


def demo_v(age: int) -> int:
    return (-1) ** age * (2 * age - 1)


def demo_tables(max_age: int = FORMULA_MAX_ORDER + 1) -> tuple[dict[int, int], dict[int, int]]:
    return ({age: demo_u(age) for age in range(1, max_age + 1)},
            {age: demo_v(age) for age in range(1, max_age + 1)})


def two_bump_u(age: int) -> int:
    return -2 if age == 1 else 2 if age == 2 else 0


def two_bump_v(age: int) -> int:
    return 1 if age == 1 else -1 if age == 2 else 0


def two_bump_tables(max_age: int = FORMULA_MAX_ORDER + 1) -> tuple[dict[int, int], dict[int, int]]:
    return ({age: two_bump_u(age) for age in range(1, max_age + 1)},
            {age: two_bump_v(age) for age in range(1, max_age + 1)})


def ne_jump(i: int, age: int, u: dict[int, int], v: dict[int, int]) -> int:
    return u[age] + i * v[age]


def correction(i: int, age: int, u: dict[int, int], v: dict[int, int]) -> int:
    if age >= i + 1:
        return 0
    return sum(ne_jump(i, ell, u, v) for ell in range(age, i + 1))


def layer(i: int, j: int, age: int, u: dict[int, int], v: dict[int, int]) -> int:
    return i + j - correction(i, age, u, v)


def two_bump_correction(i: int, age: int) -> int:
    if age >= i + 1 or age >= 3 or age == 1:
        return 0
    return 2 - i


def two_bump_layer(i: int, j: int, age: int) -> int:
    return i + j - two_bump_correction(i, age)


def calibrated_row(old_layers: list[int], age: int, z: int) -> list[int]:
    jump = 2 * age + z - old_layers[0]
    return [value + jump for value in old_layers[1:]]


def transport_certificate(age: int, z: int, old_layers: list[int],
                          new_layers: list[int]) -> dict:
    old_h = [2 * age + z + s - old_layers[s] for s in range(z + 2)]
    new_eta = [2 * age + 1 + x + z - new_layers[x] for x in range(z + 1)]
    endpoint = 2 * age + z - old_layers[0]
    jumps = [endpoint] + [new_layers[s - 1] - old_layers[s]
                          for s in range(1, z + 2)]
    defects = [jumps[s] - endpoint for s in range(1, z + 2)]
    require(defects == [old_h[s] - new_eta[s - 1] - old_h[0]
                        for s in range(1, z + 2)], (age, z, defects))
    common = calibrated_row(old_layers, age, z)
    require(new_layers == [common[x] + defects[x] for x in range(z + 1)],
            (age, z, common, defects, new_layers))
    return {"age": age, "z": z, "old_layers": old_layers,
            "new_layers": new_layers, "old_h": old_h, "new_eta": new_eta,
            "stable_layer": 2 * age + z, "endpoint_jump": endpoint,
            "all_jumps": jumps, "defects": defects,
            "common_calibrated_row": common,
            "common_jump": all(value == 0 for value in defects),
            "zero_jump": endpoint == 0 and all(value == 0 for value in defects)}


def anchor_rule_certificate(age: int, z: int, u: dict[int, int], v: dict[int, int],
                            *, actual_paths: bool = False) -> dict:
    old_order, new_order = 2 * age + 1 + z, 2 * age + 2 + z
    j = age + z + 1
    b = age - 1
    old_layers, new_layers, path_records = [], [], []
    for s in range(z + 2):
        i = age - 1 + s
        old_coord = pair_coordinates(old_order, i, j)
        new_coord = pair_coordinates(new_order, i, j)
        require(old_coord["age"] == b and old_coord["overflow"] and
                new_coord["age"] == age and new_coord["stable"] == (s == 0),
                (age, z, s, old_coord, new_coord))
        old_layer = layer(i, j, b, u, v)
        old_layers.append(old_layer)
        new_layer = i + j if s == 0 else layer(i, j, age, u, v)
        if s:
            new_layers.append(new_layer)
        if actual_paths:
            old_word, old_partition = validate_direct_word(old_order, i, j, b)
            new_word, new_partition = validate_direct_word(new_order, i, j, age)
            require(new_word == old_word + "NE", (age, z, s))
            path_records.append({"s": s, "pair_i": i, "pair_j": j,
                                 "old_word": old_word, "new_word": new_word,
                                 "old_layer": old_layer, "new_layer": new_layer,
                                 "new_stable": s == 0})
    checked = transport_certificate(age, z, old_layers, new_layers)
    expected_jumps = [ne_jump(age - 1 + s, b, u, v) for s in range(z + 2)]
    require(checked["all_jumps"] == expected_jumps, (age, z, checked, expected_jumps))
    require(checked["defects"] == [s * v[b] for s in range(1, z + 2)],
            (age, z, checked, v[b]))
    checked["jump_parameters"] = {"u_old_age": u[b], "v_old_age": v[b]}
    checked["defect_law"] = "D_s=s*v_(a-1)"
    if actual_paths:
        checked["path_records"] = path_records
    return checked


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


def formula_update_certificate() -> dict:
    u, v = demo_tables()
    positions = transitions = stable = overflow = nonzero_jump_positions = 0
    for n in range(4, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                coordinates = pair_coordinates(n, i, j)
                age = coordinates["age"]
                if age == 0:
                    continue
                k = layer(i, j, age, u, v)
                positions += 1
                stable += coordinates["stable"]
                overflow += coordinates["overflow"]
                if coordinates["overflow"]:
                    next_k = layer(i, j, age + 1, u, v)
                    jump = ne_jump(i, age, u, v)
                    require(next_k - k == jump, (n, i, j, age, k, next_k, jump))
                    require(shallow_pair_word(i, j, age + 1) ==
                            shallow_pair_word(i, j, age) + "NE", (n, i, j, age))
                    transitions += 1
                    nonzero_jump_positions += jump != 0
                else:
                    require(k == i + j, (n, i, j, age, k))
    nonzero_slope_ages = sum(demo_v(age) != 0 for age in range(1, FORMULA_MAX_ORDER + 1))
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
    require((splits, old_positions, new_positions, nonzero_defect_splits) ==
            (90, 540, 450, 90), (splits, old_positions, new_positions, nonzero_defect_splits))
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
        r = anchor(age)
        for z in range(FORMULA_MAX_Z + 1):
            H = [correction(r + x, age, u, v) for x in range(z + 1)]
            A = [value - H[0] for value in H]
            B = [H[0]] * (z + 1)
            layers = [layer(r + x, r + z + 1, age, u, v) for x in range(z + 1)]
            rebuilt = [2 * r + 1 + x + z - A[x] - B[z] for x in range(z + 1)]
            require(layers == rebuilt and all(A[x] + B[z] == H[x] for x in range(z + 1)),
                    (age, z, layers, rebuilt, A, B))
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
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                coordinates = pair_coordinates(n, i, j)
                age = coordinates["age"]
                word, _ = validate_direct_word(n, i, j, age)
                positions += 1
                if age == 0:
                    continue
                positive += 1
                observed = layer(i, j, age, u, v)
                stable += coordinates["stable"]
                overflow += coordinates["overflow"]
                if coordinates["overflow"]:
                    next_word = shallow_pair_word(i, j, age + 1)
                    require(next_word == word + "NE" and
                            layer(i, j, age + 1, u, v) - observed == ne_jump(i, age, u, v),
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


def overflow_records(max_order: int) -> dict[int, list[dict]]:
    result = {}
    for n in range(4, max_order + 1):
        rows = []
        # The project engine lists descending i, then descending j.
        for i in range(n - 2, 1, -1):
            for j in range(n - 1, i, -1):
                coordinates = pair_coordinates(n, i, j)
                if coordinates["overflow"]:
                    word, _ = validate_direct_word(n, i, j, coordinates["age"])
                    rows.append({"pair_i": i, "pair_j": j, **coordinates,
                                 "path_word": word})
        result[n] = rows
    return result


def validate_actual_path(n: int, record: dict) -> dict:
    i, j, age = record["pair_i"], record["pair_j"], record["age"]
    word, target = validate_direct_word(n, i, j, age)
    require(word == record["path_word"], (n, record, word))
    return {"order": n, "pair_i": i, "pair_j": j, "age": age,
            "naive_layer": i + j, "layer": record["layer"],
            "correction": i + j - record["layer"], "path_word": word,
            "target": list(target)}


def explicit_rule_order(n: int, residual: Counter[int], overflow: list[dict],
                        *, assign_births: bool) -> dict:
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
            remaining.extend([layer_value] * multiplicity)
        for record, k in zip(birth_paths, remaining):
            birth_records.append(validate_actual_path(n, {
                "pair_i": record["pair_i"], "pair_j": record["pair_j"], "age": 0,
                "layer": k, "path_word": record["path_word"]}))
        require(Counter(record["layer"] for record in positive_records + birth_records) == residual,
                (n, "explicit assignment"))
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
    positions = {}
    for n in range(4, max_order + 1):
        for record in overflow[n]:
            age, i, j = record["age"], record["pair_i"], record["pair_j"]
            if age >= 1:
                positions.setdefault((age, i), []).append((n, i + j))
    domains = {}
    for key, records in positions.items():
        candidates = [{naive - layer_value for layer_value in residuals[n]}
                      for n, naive in records]
        domains[key] = sorted(set.intersection(*candidates))
        require(domains[key], (key, "empty correction domain"))
    return domains


def relaxation_audit(residuals: dict[int, Counter[int]],
                     overflow: dict[int, list[dict]]) -> dict:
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
    compatible = 0
    triple_counts = Counter()
    obstruction_patterns = Counter()
    for values in itertools.product(*(domains[key] for key in keys)):
        h = dict(zip(keys, values))
        differences = [h[1, i] - h[2, i] for i in (2, 3, 4)]
        if 2 * differences[1] != differences[0] + differences[2]:
            continue
        possible = True
        for n in range(4, RELAXATION_MAX_ORDER + 1):
            forced = Counter(naive - h[key] for key, naive in positive_by_order[n])
            if any(forced[layer_value] > residuals[n][layer_value] for layer_value in forced):
                possible = False
                break
        if not possible:
            continue
        compatible += 1
        triple = (h[1, 2], h[2, 2], h[1, 3])
        triple_counts[triple] += 1
        candidates = (("H1_i2", 9 - h[1, 2]),
                      ("H1_i3", 10 - h[1, 3]),
                      ("H2_i2", 8 - h[2, 2]))
        blocked = tuple(name for name, layer_value in candidates if layer_value == 9)
        obstruction_patterns[blocked] += 1
    require((product_size, compatible) == (36000, 100), (product_size, compatible))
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
        word = shallow_pair_word(i, j, age)
        path_record = validate_actual_path(9, {"pair_i": i, "pair_j": j, "age": age,
                                               "layer": forced_layer, "path_word": word})
        require(path_record["correction"] == correction_value and residuals[9][9] == 0,
                path_record)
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


def build_saved_target_audit() -> dict:
    residuals = {n: Counter({key: value for key, value in RESIDUAL_INPUT[n]})
                 for n in RESIDUAL_INPUT}
    overflow = overflow_records(AUDIT_MAX_ORDER)
    rows = [explicit_rule_order(n, residuals[n], overflow[n], assign_births=n <= 8)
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
        "saved_target_source": SOURCE,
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


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--audit-witness", default=str(DEFAULT_AUDIT))
    parser.add_argument("--sha256")
    parser.add_argument("--audit-sha256")
    args = parser.parse_args()
    main_result = build_analysis()
    audit_result = build_saved_target_audit()
    main_bytes, audit_bytes = serialized(main_result), serialized(audit_result)
    witness_path, audit_path = Path(args.witness), Path(args.audit_witness)
    require(witness_path.read_bytes() == main_bytes, "main witness bytes differ")
    require(audit_path.read_bytes() == audit_bytes, "audit witness bytes differ")
    require(json.loads(witness_path.read_text(encoding="utf-8")) == main_result,
            "main witness fields differ")
    require(json.loads(audit_path.read_text(encoding="utf-8")) == audit_result,
            "audit witness fields differ")
    if args.sha256:
        require(hashlib.sha256(main_bytes).hexdigest() == args.sha256, "main SHA-256 differs")
    if args.audit_sha256:
        require(hashlib.sha256(audit_bytes).hexdigest() == args.audit_sha256,
                "audit SHA-256 differs")
    require(not any(name == "typeb" or name.startswith("typeb.") for name in sys.modules),
            "project module was imported")
    print(json.dumps({
        "field_identical": True, "byte_identical": True,
        "audit_field_identical": True, "audit_byte_identical": True,
        "project_module_imported": False, "target_file_read": False,
        "saved_residuals_are_literal_audit_inputs": True,
        "explicit_infinite_rule_completes_through_order": 8,
        "explicit_rule_has_nonzero_anchor_defects": True,
        "whole_affine_NE_first_failure_order": 9,
        "relaxed_order8_tables_not_global_rule_count":
            main_result["metadata"]["round"] == 144 and
            audit_result["whole_class_order8_relaxation"]["this_is_not_a_global_rule_count"],
        "whole_general_separable_class_excluded": False,
        "original_problem_solved": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
