#!/usr/bin/env python3
"""Standard-library independent replay of both round-143 witnesses.

No project module or saved-target file is read.  Path words, area cells,
root-filter partitions, separable signatures, anchor defects and the finite
NE-invariance audit are independently reconstructed.  Saved residuals and their
source string are explicit literal audit inputs, not re-provenanced.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区锚点输运缺陷.json"
DEFAULT_AUDIT = ROOT / "见证" / "行运动" / "面积四越区锚点输运缺陷有限审计.json"
FORMULA_MAX_AGE = 12
FORMULA_MAX_Z = 8
DIRECT_MAX_ORDER = 12
NE_FORMULA_MAX_ORDER = 60
AUDIT_MAX_ORDER = 9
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


def active_ages(n: int) -> tuple[int, ...]:
    return tuple(age for age in range(n - 3) if age + anchor(age) + 2 <= n)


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


def validate_direct_word(n: int, i: int, j: int, age: int) -> str:
    word = shallow_pair_word(i, j, age)
    require(len(word) == 2 * n and decode_age(word) == age and len(path_cells(word)) == 4,
            (n, i, j, age, word))
    require(path_cells(word) == {(0, 1), (1, 2), (i, i + 1), (j, j + 1)},
            (n, i, j, age, word))
    partition = root_filter_partition(n, word)
    require(partition == expected_pair_partition(n, i, j) and
            path_from_partition(n, partition) == word,
            (n, i, j, age, partition))
    return word


def signature_row(age: int, z: int, u: list[int], w: int,
                  curvatures: list[int]) -> dict:
    r = anchor(age)
    A = [0]
    if z >= 1:
        A.append(1 - w)
    for x in range(1, z):
        A.append(2 * A[x] - A[x - 1] - curvatures[x - 1])
    B = [2 * r + 1 + row - u[row] for row in range(z + 1)]
    layers = [u[z] + w * x + sum((x - h) * curvatures[h - 1]
                                 for h in range(1, x))
              for x in range(z + 1)]
    require(layers == [2 * r + 1 + x + z - A[x] - B[z] for x in range(z + 1)],
            (age, z, layers, A, B))
    observed = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                for x in range(1, z)]
    require(observed == curvatures[:max(0, z - 1)], (age, z, observed, curvatures))
    return {"layers": layers, "u": u[z], "w": w if z else None,
            "curvatures": observed, "A": A, "B": B,
            "tail": layers[-1], "layer_sum": sum(layers), "mixed_defect": 0}


def generated_signature(age: int, z: int, old_w: int,
                        old_curvatures: list[int]) -> dict:
    u = [2 * age + row + old_w for row in range(z + 1)]
    row = signature_row(age, z, u, old_w + old_curvatures[0],
                        list(old_curvatures[1:z]))
    require(row["B"] == [1 - old_w] * (z + 1), (age, z, row))
    return row


def calibrated_row(old_layers: list[int], age: int, z: int) -> list[int]:
    jump = 2 * age + z - old_layers[0]
    return [value + jump for value in old_layers[1:]]


def transport_certificate(age: int, z: int, old_layers: list[int],
                          new_layers: list[int]) -> dict:
    require(len(old_layers) == z + 2 and len(new_layers) == z + 1,
            (age, z, old_layers, new_layers))
    old_h = [2 * age + z + s - old_layers[s] for s in range(z + 2)]
    new_eta = [2 * age + 1 + x + z - new_layers[x] for x in range(z + 1)]
    endpoint = 2 * age + z - old_layers[0]
    require(endpoint == old_h[0], (age, z, endpoint, old_h))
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


def layers_with_defects(age: int, z: int, old_layers: list[int],
                        defects: list[int]) -> list[int]:
    common = calibrated_row(old_layers, age, z)
    result = [common[x] + defects[x] for x in range(z + 1)]
    require(transport_certificate(age, z, old_layers, result)["defects"] == defects,
            (age, z, defects))
    return result


def zero_rule(i: int, j: int, age: int) -> int:
    return 0


def bullet_rule(i: int, j: int, age: int) -> int:
    return max(0, i - 3) if age == 3 else 0


def circ_rule(i: int, j: int, age: int) -> int:
    return -2 if age == 2 else 0


def ne_birth_rule(i: int, j: int, age: int) -> int:
    return 2 if age == 0 else 0


RULES = {"zero": zero_rule, "bullet": bullet_rule,
         "circ": circ_rule, "ne_birth": ne_birth_rule}


def rule_layer(i: int, j: int, age: int, rule) -> int:
    return i + j - rule(i, j, age)


def formula_defect_certificate() -> dict:
    anchors = old_positions = new_positions = inverse_positions = 0
    common_anchors = nonzero_defect_anchors = 0
    for age in range(3, FORMULA_MAX_AGE + 1):
        old_w = 3 - age
        old_c = [(-1) ** h * (age + h) for h in range(1, FORMULA_MAX_Z + 4)]
        new_w = age - 5
        new_c = [(-1) ** (h + 1) * (2 * age + h)
                 for h in range(1, FORMULA_MAX_Z + 3)]
        for z in range(FORMULA_MAX_Z + 1):
            old = signature_row(age - 1, z + 1,
                                [age + q * q for q in range(z + 2)], old_w, old_c)
            new = signature_row(age, z,
                                [2 * age - q * q for q in range(z + 1)], new_w, new_c)
            checked = transport_certificate(age, z, old["layers"], new["layers"])
            defects = [old["A"][s] - new["A"][s - 1] - new["B"][z]
                       for s in range(1, z + 2)]
            require(checked["defects"] == defects, (age, z, checked, defects))
            generated = generated_signature(age, z, old_w, old_c)
            require(checked["common_calibrated_row"] == generated["layers"] and
                    generated["B"] == [old["A"][1]] * (z + 1), (age, z))
            require(generated["A"] == [old["A"][x + 1] - old["A"][1]
                                       for x in range(z + 1)], (age, z))
            require(layers_with_defects(age, z, old["layers"], defects) == new["layers"],
                    (age, z))
            eta = [checked["old_h"][x + 1] - checked["old_h"][0] - defects[x]
                   for x in range(z + 1)]
            require(eta == checked["new_eta"], (age, z, eta))
            anchors += 1
            old_positions += z + 2
            new_positions += z + 1
            inverse_positions += z + 1
            common_anchors += checked["common_jump"]
            nonzero_defect_anchors += not checked["common_jump"]
    require((anchors, old_positions, new_positions, inverse_positions) ==
            (90, 540, 450, 450), (anchors, old_positions, new_positions))
    return {
        "ages": [3, FORMULA_MAX_AGE], "z_values": [0, FORMULA_MAX_Z],
        "anchor_splits_checked": anchors,
        "old_path_positions_checked": old_positions,
        "new_overflow_positions_checked": new_positions,
        "arbitrary_integer_defect_inversions_checked": inverse_positions,
        "canonical_separable_defect_evaluations": new_positions,
        "common_calibrated_rows_checked": anchors,
        "common_jump_anchors_in_synthetic_sample": common_anchors,
        "nonzero_defect_anchors_in_synthetic_sample": nonzero_defect_anchors,
        "stable_calibration_leaves_z_plus_1_integer_defects": True,
        "zero_mixed_defect_does_not_force_zero_anchor_defect": True,
        "saved_target_read": False,
    }


def anchor_rule_example(age: int, z: int, rule) -> dict:
    N = 2 * age + 2 + z
    old_layers, new_layers, records = [], [], []
    for s in range(z + 2):
        i, j = age - 1 + s, age + z + 1
        old_word = validate_direct_word(N - 1, i, j, age - 1)
        new_word = validate_direct_word(N, i, j, age)
        require(new_word == old_word + "NE", (age, z, s))
        old_layer = rule_layer(i, j, age - 1, rule)
        old_layers.append(old_layer)
        if s == 0:
            require(i + j == 2 * age + z, (age, z, i, j))
            new_layer = 2 * age + z
        else:
            new_layer = rule_layer(i, j, age, rule)
            new_layers.append(new_layer)
        records.append({"s": s, "pair_i": i, "pair_j": j,
                        "old_word": old_word, "new_word": new_word,
                        "old_layer": old_layer, "new_layer": new_layer,
                        "new_stable": s == 0})
    result = transport_certificate(age, z, old_layers, new_layers)
    result["path_records"] = records
    return result


def direct_rule_certificate() -> dict:
    positions = stable = overflow = cohort_rows = 0
    evaluations = Counter()
    for n in range(4, DIRECT_MAX_ORDER + 1):
        overflow_records = []
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                word = validate_direct_word(n, i, j, age)
                is_stable = i + j <= n - 2
                for name, rule in RULES.items():
                    correction = rule(i, j, age)
                    if is_stable:
                        require(correction == 0 and rule_layer(i, j, age, rule) == i + j,
                                (name, n, i, j, age))
                    evaluations[name] += 1
                positions += 1
                stable += is_stable
                overflow += not is_stable
                if not is_stable:
                    overflow_records.append({"pair_i": i, "pair_j": j, "age": age,
                                             "naive_layer": i + j, "path_word": word})
        for cohort in overflow_records:
            require(cohort["age"] == n - cohort["pair_j"] - 1, (n, cohort))
        for age in active_ages(n):
            rows = {name: [] for name in RULES}
            records = sorted((r for r in overflow_records if r["age"] == age),
                             key=lambda r: r["pair_i"])
            for x, record in enumerate(records):
                i, j = record["pair_i"], record["pair_j"]
                r = anchor(age)
                z = j - r - 1
                require(i - r == x and 0 <= x <= z and len(records) == z + 1,
                        (n, age, x, z, record))
                for name, rule in RULES.items():
                    rows[name].append(rule(i, j, age))
            for name, corrections in rows.items():
                if name == "bullet" and age == 3:
                    require(corrections == list(range(len(corrections))), (n, age))
                elif name == "circ" and age == 2:
                    require(corrections == [-2] * len(corrections), (n, age))
                elif name == "ne_birth" and age == 0:
                    require(corrections == [2] * len(corrections), (n, age))
                else:
                    require(corrections == [0] * len(corrections), (n, age, name))
                if corrections:
                    A = [value - corrections[0] for value in corrections]
                    require(corrections == [value + corrections[0] for value in A],
                            (n, age, name))
            cohort_rows += 1
    require((positions, stable, overflow) == (165, 34, 131), (positions, stable, overflow))
    require(all(evaluations[name] == positions for name in RULES), evaluations)
    zero = anchor_rule_example(3, 1, zero_rule)
    bullet = anchor_rule_example(3, 1, bullet_rule)
    circ = anchor_rule_example(3, 0, circ_rule)
    require(zero["old_layers"] == [7, 8, 9] and zero["new_layers"] == [8, 9] and
            zero["all_jumps"] == [0, 0, 0] and zero["defects"] == [0, 0], zero)
    require(bullet["old_layers"] == [7, 8, 9] and bullet["new_layers"] == [8, 8] and
            bullet["all_jumps"] == [0, 0, -1] and bullet["defects"] == [0, -1] and
            not bullet["common_jump"], bullet)
    require(circ["old_layers"] == [8, 9] and circ["new_layers"] == [7] and
            circ["all_jumps"] == [-2, -2] and circ["defects"] == [0] and
            circ["common_jump"] and not circ["zero_jump"], circ)
    return {
        "orders": [4, DIRECT_MAX_ORDER], "actual_paths_checked": positions,
        "stable_paths_checked": stable, "overflow_paths_checked": overflow,
        "target_free_rule_evaluations": {name: evaluations[name] for name in sorted(evaluations)},
        "separable_overflow_cohort_rows_checked": cohort_rows,
        "all_four_rules_are_stable_compatible": True,
        "all_four_rules_are_functions_of_fixed_cells_and_actual_path_word": True,
        "zero_rule_anchor": zero, "bullet_rule_anchor": bullet,
        "circ_rule_anchor": circ,
        "stable_calibration_without_common_jump_explicitly_realized": True,
        "nonzero_common_jump_explicitly_realized": True,
        "common_jump_does_not_imply_NE_layer_invariance": True,
        "saved_target_read": False,
    }


def ne_invariance_certificate() -> dict:
    positions = positive_overflow = birth_overflow = stable = 0
    for n in range(4, NE_FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                correction = ne_birth_rule(i, j, age)
                is_stable = i + j <= n - 2
                positions += 1
                if is_stable:
                    stable += 1
                    require(correction == 0 and age >= i + 1, (n, i, j, age))
                elif age == 0:
                    birth_overflow += 1
                    require(correction == 2, (n, i, j, age))
                else:
                    positive_overflow += 1
                    require(1 <= age <= i and correction == 0 and
                            rule_layer(i, j, age, ne_birth_rule) == i + j,
                            (n, i, j, age))
                    stable_age = i + 1
                    require(shallow_pair_word(i, j, stable_age) ==
                            shallow_pair_word(i, j, age) + "NE" * (stable_age - age),
                            (n, i, j, age, stable_age))
    require(positions == 32509, positions)
    return {
        "orders": [4, NE_FORMULA_MAX_ORDER], "shallow_pair_positions_checked": positions,
        "stable_positions_checked": stable,
        "positive_age_overflow_positions_checked": positive_overflow,
        "birth_overflow_positions_left_free": birth_overflow,
        "positive_age_NE_chains_to_stability_checked": positive_overflow,
        "stable_calibration_plus_NE_invariance_forces_H_zero_at_positive_age": True,
        "birth_age_zero_is_not_constrained_by_NE_invariance": True,
        "at_anchor_common_jump_and_zero_jump_follow": True,
        "fixed_cell_EE_plus_NE_rigidity_is_stronger": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    formula = formula_defect_certificate()
    direct = direct_rule_certificate()
    ne = ne_invariance_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-anchor-transport-defect-round143-v1",
            "round": 143, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "arbitrary_order_anchor_defect_parametrization_proved": True,
            "stable_calibration_does_not_force_common_jump": True,
            "general_separability_does_not_force_common_jump": True,
            "common_jump_is_not_NE_layer_invariance": True,
            "stable_i_plus_j_calibration_remains_an_assumption": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "old_naive_layers": "K_s^0=2a+z+s, 0<=s<=z+1",
            "new_naive_layers": "L_x^0=2a+z+x+1, 0<=x<=z",
            "stable_layer": "2a+z",
            "old_corrections": "h_s=K_s^0-K_s",
            "new_corrections": "eta_x=L_x^0-L_x",
            "endpoint_jump": "J=h_0=2a+z-K_0",
            "jump_defect": "D_s=h_s-eta_(s-1)-h_0=(L_(s-1)-K_s)-J",
            "general_calibrated_row": "L_x=2a+z+K_(x+1)-K_0+D_(x+1)",
            "common_jump": "D_1=...=D_(z+1)=0",
            "NE_invariance_additional_requirement": "J=0 and D_s=0 at the anchor",
            "separable_defect": "D_(x+1)=A_b(x+1)-A_a(x)-B_a(z), b=a-1",
            "separable_common_jump": "B_a(z)=A_b(1), A_a(x)=A_b(x+1)-A_b(1)",
        },
        "arbitrary_order_theorems": {
            "stable_calibration_fixes_only_the_endpoint_jump": True,
            "all_integer_defect_sequences_are_realizable": True,
            "common_jump_is_exactly_zero_anchor_defect": True,
            "zero_mixed_defect_is_not_zero_anchor_defect": True,
            "common_jump_can_be_nonzero": True,
            "path_geometry_and_stable_calibration_alone_force_common_jump": False,
            "positive_age_NE_invariance_forces_zero_H_and_zero_common_jump": True,
            "birth_correction_remains_free_under_NE_invariance": True,
            "actual_target_rule_follows": False,
        },
        "formula_defect_certificate": formula,
        "direct_rule_certificate": direct,
        "NE_invariance_certificate": ne,
        "summary": {
            "formula_anchor_splits": formula["anchor_splits_checked"],
            "formula_old_path_positions": formula["old_path_positions_checked"],
            "formula_new_overflow_positions": formula["new_overflow_positions_checked"],
            "arbitrary_integer_defect_inversions": formula["arbitrary_integer_defect_inversions_checked"],
            "direct_actual_paths": direct["actual_paths_checked"],
            "direct_target_free_rule_evaluations": sum(direct["target_free_rule_evaluations"].values()),
            "positive_age_overflow_NE_chains": ne["positive_age_overflow_positions_checked"],
            "path_geometry_and_stable_calibration_alone_force_common_jump": False,
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "formal_path_rules_prove_logical_independence_only": True,
            "no_future_additional_naturalness_principle_is_excluded": True,
            "finite_replay_ranges_are_not_theorem_bounds": True,
            "saved_residual_audit_is_not_in_main_witness": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def counter_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def signed_items(values: dict[int, int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def build_saved_target_audit() -> dict:
    residuals = {n: Counter({key: value for key, value in RESIDUAL_INPUT[n]})
                 for n in RESIDUAL_INPUT}
    rows, first_failure = [], None
    for n in range(4, AUDIT_MAX_ORDER + 1):
        forced, birth, overflow = Counter(), [], []
        # The round-121 direct decoder enumerates i and j descending.
        for i in range(n - 2, 1, -1):
            for j in range(n - 1, i, -1):
                age = n - j - 1
                if not 0 <= age <= i:
                    continue
                word = validate_direct_word(n, i, j, age)
                record = {"pair_i": i, "pair_j": j, "age": age,
                          "naive_layer": i + j, "path_word": word}
                overflow.append(record)
                if age >= 1:
                    forced[i + j] += 1
                else:
                    birth.append({"pair_i": i, "pair_j": j,
                                  "naive_layer": i + j, "path_word": word})
        keys = set(residuals[n]) | set(forced)
        signed = {key: residuals[n][key] - forced[key] for key in keys}
        negative = {key: value for key, value in signed.items() if value < 0}
        require(sum(signed.values()) == len(birth), (n, signed, len(birth)))
        row = {
            "order": n, "overflow_paths": len(overflow),
            "positive_age_forced_paths": sum(forced.values()),
            "free_birth_paths": len(birth),
            "forced_layers": counter_items(forced),
            "saved_residual_layers": counter_items(residuals[n]),
            "signed_remainder_layers": signed_items(signed),
            "negative_capacities": signed_items(negative),
            "aggregate_birth_completion_possible": not negative,
            "birth_paths": birth,
        }
        rows.append(row)
        if negative and first_failure is None:
            first_failure = n
    require(first_failure == 8, first_failure)
    require(all(not row["negative_capacities"] for row in rows if row["order"] <= 7), rows)
    eighth = rows[4]
    require(eighth["negative_capacities"] == [[8, -1]] and
            eighth["forced_layers"] == [[7, 2], [8, 2], [9, 2], [10, 1], [11, 1]],
            eighth)
    witnesses = []
    for i in range(6, 1, -1):
        for j in range(7, i, -1):
            age = 8 - j - 1
            if not 0 <= age <= i:
                continue
            word = validate_direct_word(8, i, j, age)
            if age >= 1 and i + j == 8:
                target = expected_pair_partition(8, i, j)
                require(root_filter_partition(8, word) == target and
                        path_from_partition(8, target) == word, (i, j, word))
                witnesses.append({"pair_i": i, "pair_j": j, "age": age,
                                  "forced_layer": 8, "path_word": word,
                                  "target": list(target)})
    require(len(witnesses) == 2 and residuals[8][8] == 1, witnesses)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-anchor-transport-defect-finite-audit-round143-v1",
            "round": 143, "date": "2026-12-05",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "orders7_through9_conditional_saved_targets_used": True,
            "scope": "fixed round-121 diagonal/deep/stable baseline and overflow residual",
            "rule_class": "stable calibration plus layer invariance on every positive-age NE lift; birth corrections free",
            "first_negative_capacity_order": 8,
            "whole_general_separable_class_excluded": False,
            "common_jump_subclass_excluded": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "order10_saved_residual_available": False,
            "original_problem_solved": False,
        },
        "saved_target_source": SOURCE,
        "orders": rows,
        "order8_minimal_obstruction": {
            "layer": 8, "forced_path_count": 2,
            "saved_residual_capacity": residuals[8][8],
            "signed_deficit": -1, "actual_paths": witnesses,
            "both_paths_have_age_at_least_one": True,
            "first_failure_order": 8,
        },
        "conclusion": {
            "NE_invariance_has_aggregate_birth_completions_through_order7": True,
            "NE_invariance_first_fails_at_order8_in_the_stated_residual": True,
            "this_is_a_finite_conditional_subclass_falsification": True,
            "does_not_exclude_nonzero_common_jump_or_general_separable_rules": True,
            "does_not_identify_actual_individual_target_exponents": True,
            "mechanical_cohort_signature_extension_is_not_identification_progress": True,
            "original_problem_solved": False,
        },
    }


def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def verify(path: Path, rebuilt: dict) -> tuple[bool, bool]:
    raw_bytes = path.read_bytes()
    raw = json.loads(raw_bytes.decode("utf-8"))
    return raw == rebuilt, raw_bytes == serialized(rebuilt)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--audit-witness", default=str(DEFAULT_AUDIT))
    parser.add_argument("--sha256")
    parser.add_argument("--audit-sha256")
    args = parser.parse_args()
    require("typeb" not in sys.modules, "project module was imported")
    witness_path, audit_path = Path(args.witness), Path(args.audit_witness)
    main_rebuilt = build_analysis()
    audit_rebuilt = build_saved_target_audit()
    field_identical, byte_identical = verify(witness_path, main_rebuilt)
    audit_field_identical, audit_byte_identical = verify(audit_path, audit_rebuilt)
    require(field_identical and byte_identical and
            audit_field_identical and audit_byte_identical,
            (field_identical, byte_identical, audit_field_identical, audit_byte_identical))
    digest = hashlib.sha256(witness_path.read_bytes()).hexdigest()
    audit_digest = hashlib.sha256(audit_path.read_bytes()).hexdigest()
    if args.sha256:
        require(digest == args.sha256, (digest, args.sha256))
    if args.audit_sha256:
        require(audit_digest == args.audit_sha256, (audit_digest, args.audit_sha256))
    require(RESIDUAL_INPUT == {n: counter_items(Counter({key: value
                for key, value in RESIDUAL_INPUT[n]})) for n in RESIDUAL_INPUT},
            "literal residual normalization")
    print(json.dumps({
        "field_identical": field_identical, "byte_identical": byte_identical,
        "audit_field_identical": audit_field_identical,
        "audit_byte_identical": audit_byte_identical,
        "project_module_imported": False, "target_file_read": False,
        "saved_residuals_are_literal_audit_inputs": True,
        "NE_invariance_first_failure_order": 8,
        "path_geometry_and_stable_calibration_alone_force_common_jump": False,
        "original_problem_solved": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
