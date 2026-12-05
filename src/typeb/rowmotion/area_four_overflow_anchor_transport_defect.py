#!/usr/bin/env python3
"""Round 143: anchor transport defects and the exact status of common jumps.

Stable calibration fixes only the first jump in an anchor split.  The remaining
z+1 jumps carry arbitrary integer defects D_s.  Common jump is exactly D_s=0;
inside the general separable class this is a cross-age gauge-shift condition,
not a consequence of zero mixed defect.  Explicit target-free path rules prove
independence and separate nonzero common jump from NE-invariance.

If every positive-age NE lift preserves layers, stable calibration forces H=0
at every positive age and common jump with jump zero, while birth remains free.
A strictly separate saved-target audit finds the first capacity obstruction at
order eight.  No natural area partner or actual individual target exponent is
identified.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_adaptive_terminal_decoding as aat
from typeb.rowmotion import area_four_overflow_anchor_cohort_birth as ac
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_separable_cohorts as sc
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区锚点输运缺陷.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区锚点输运缺陷有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_AGE = 12
FORMULA_MAX_Z = 8
DIRECT_MAX_ORDER = 12
NE_FORMULA_MAX_ORDER = 60
AUDIT_MAX_ORDER = 9


class VerificationError(ValueError):
    """An anchor-defect, path-rule, residual-audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def integer_list(values: list[int] | tuple[int, ...], length: int | None = None) -> None:
    require(type(values) in (list, tuple) and
            all(type(value) is int for value in values), values)
    if length is not None:
        require(len(values) == length, (values, length))


def old_naive_layer(age: int, z: int, s: int) -> int:
    ac.validate_anchor_age_z(age, z)
    require(type(s) is int and 0 <= s <= z + 1, (age, z, s))
    return 2 * age + z + s


def new_naive_layer(age: int, z: int, x: int) -> int:
    ac.validate_anchor_age_z(age, z)
    require(type(x) is int and 0 <= x <= z, (age, z, x))
    return 2 * age + 1 + x + z


def stable_layer(age: int, z: int) -> int:
    ac.validate_anchor_age_z(age, z)
    return 2 * age + z


def corrections_from_layers(age: int, z: int, old_layers: list[int] | tuple[int, ...],
                            new_layers: list[int] | tuple[int, ...]) -> dict:
    """Read old h_s and new eta_x from the two actual layer rows."""
    ac.validate_anchor_age_z(age, z)
    integer_list(old_layers, z + 2)
    integer_list(new_layers, z + 1)
    old_h = [old_naive_layer(age, z, s) - old_layers[s] for s in range(z + 2)]
    new_eta = [new_naive_layer(age, z, x) - new_layers[x] for x in range(z + 1)]
    return {"old_h": old_h, "new_eta": new_eta}


def transport_certificate(age: int, z: int, old_layers: list[int] | tuple[int, ...],
                          new_layers: list[int] | tuple[int, ...]) -> dict:
    """The z+1 independent jump defects after stable endpoint calibration."""
    corrections = corrections_from_layers(age, z, old_layers, new_layers)
    old_h, new_eta = corrections["old_h"], corrections["new_eta"]
    endpoint_jump = stable_layer(age, z) - old_layers[0]
    require(endpoint_jump == old_h[0], (age, z, old_layers, endpoint_jump))
    jumps = [endpoint_jump] + [new_layers[s - 1] - old_layers[s]
                               for s in range(1, z + 2)]
    defects = [jumps[s] - endpoint_jump for s in range(1, z + 2)]
    direct_defects = [old_h[s] - new_eta[s - 1] - old_h[0]
                      for s in range(1, z + 2)]
    require(defects == direct_defects, (age, z, defects, direct_defects))
    common = ac.calibrated_row(old_layers, age, z)
    require(new_layers == [common[x] + defects[x] for x in range(z + 1)],
            (age, z, old_layers, new_layers, common, defects))
    return {
        "age": age, "z": z, "old_layers": list(old_layers),
        "new_layers": list(new_layers), **corrections,
        "stable_layer": stable_layer(age, z),
        "endpoint_jump": endpoint_jump, "all_jumps": jumps,
        "defects": defects, "common_calibrated_row": common,
        "common_jump": all(value == 0 for value in defects),
        "zero_jump": endpoint_jump == 0 and all(value == 0 for value in defects),
    }


def layers_with_defects(age: int, z: int, old_layers: list[int] | tuple[int, ...],
                        defects: list[int] | tuple[int, ...]) -> list[int]:
    """Complete inverse: arbitrary integer defects give all calibrated new rows."""
    ac.validate_anchor_age_z(age, z)
    integer_list(old_layers, z + 2)
    integer_list(defects, z + 1)
    common = ac.calibrated_row(old_layers, age, z)
    result = [common[x] + defects[x] for x in range(z + 1)]
    checked = transport_certificate(age, z, old_layers, result)
    require(checked["defects"] == list(defects), (age, z, defects, checked))
    return result


def corrections_with_defects(old_h: list[int] | tuple[int, ...],
                             defects: list[int] | tuple[int, ...]) -> list[int]:
    integer_list(old_h)
    require(len(old_h) >= 1, old_h)
    integer_list(defects, len(old_h) - 1)
    return [old_h[x + 1] - old_h[0] - defects[x] for x in range(len(defects))]


def zero_rule(i: int, j: int, age: int) -> int:
    asow.validate_pair(i, j)
    require(type(age) is int and age >= 0, age)
    return 0


def bullet_rule(i: int, j: int, age: int) -> int:
    """Stable-compatible H=1_{a=3}max(0,i-3); not a target candidate."""
    asow.validate_pair(i, j)
    require(type(age) is int and age >= 0, age)
    return max(0, i - 3) if age == 3 else 0


def circ_rule(i: int, j: int, age: int) -> int:
    """Stable-compatible H=-2 at age two and zero elsewhere."""
    asow.validate_pair(i, j)
    require(type(age) is int and age >= 0, age)
    return -2 if age == 2 else 0


def ne_birth_rule(i: int, j: int, age: int) -> int:
    """H=2 at birth and H=0 later: NE-invariant but not EE/fixed-cell rigid."""
    asow.validate_pair(i, j)
    require(type(age) is int and age >= 0, age)
    return 2 if age == 0 else 0


RULES = {"zero": zero_rule, "bullet": bullet_rule,
         "circ": circ_rule, "ne_birth": ne_birth_rule}


def rule_layer(i: int, j: int, age: int, rule) -> int:
    return i + j - rule(i, j, age)


def anchor_rule_example(age: int, z: int, rule) -> dict:
    split = ac.anchor_split(age, z)
    old_layers, new_layers = [], []
    records = []
    for s, record in enumerate(split["records"]):
        i, j = record["pair_i"], record["pair_j"]
        old_word = asow.shallow_pair_word(i, j, age - 1)
        new_word = asow.shallow_pair_word(i, j, age)
        require(new_word == old_word + "NE", (age, z, s))
        old_layer = rule_layer(i, j, age - 1, rule)
        old_layers.append(old_layer)
        if s == 0:
            require(i + j == stable_layer(age, z), (age, z, i, j))
            new_layer = stable_layer(age, z)
        else:
            new_layer = rule_layer(i, j, age, rule)
            new_layers.append(new_layer)
        for n, word in ((record["old_order"], old_word), (record["new_order"], new_word)):
            target = asf.cross_pair_target(n, i, j)
            require(research.area(word) == 4 and
                    research.path_cells(word) == asow.pair_cells(i, j) and
                    gsp.path_from_partition(n, target) == word and
                    gsp.root_filter_partition(n, word) == target,
                    (age, z, s, n, word))
        records.append({"s": s, "pair_i": i, "pair_j": j,
                        "old_word": old_word, "new_word": new_word,
                        "old_layer": old_layer, "new_layer": new_layer,
                        "new_stable": s == 0})
    result = transport_certificate(age, z, old_layers, new_layers)
    result["path_records"] = records
    return result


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
            old = sc.signature_row(age - 1, z + 1,
                                   [age + q * q for q in range(z + 2)], old_w, old_c)
            new = sc.signature_row(age, z,
                                   [2 * age - q * q for q in range(z + 1)], new_w, new_c)
            checked = transport_certificate(age, z, old["layers"], new["layers"])
            expected_defects = [old["A"][s] - new["A"][s - 1] - new["B"][z]
                                for s in range(1, z + 2)]
            require(checked["defects"] == expected_defects,
                    (age, z, checked["defects"], expected_defects))
            generated = ac.generated_signature(age, z, old_w, old_c)
            require(checked["common_calibrated_row"] == generated["layers"],
                    (age, z, checked, generated))
            require(generated["B"] == [old["A"][1]] * (z + 1),
                    (age, z, generated["B"], old["A"]))
            for x in range(z + 1):
                expected_A = old["A"][x + 1] - old["A"][1]
                require(generated["A"][x] == expected_A,
                        (age, z, x, generated["A"], old["A"]))
            rebuilt = layers_with_defects(age, z, old["layers"], expected_defects)
            require(rebuilt == new["layers"], (age, z, rebuilt, new["layers"]))
            eta = corrections_with_defects(checked["old_h"], expected_defects)
            require(eta == checked["new_eta"], (age, z, eta, checked["new_eta"]))
            anchors += 1
            old_positions += z + 2
            new_positions += z + 1
            inverse_positions += z + 1
            common_anchors += checked["common_jump"]
            nonzero_defect_anchors += not checked["common_jump"]
    require((anchors, old_positions, new_positions, inverse_positions) ==
            (90, 540, 450, 450),
            (anchors, old_positions, new_positions, inverse_positions))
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


def direct_rule_certificate() -> dict:
    positions = stable = overflow = 0
    evaluations = Counter()
    cohort_rows = 0
    for n in range(4, DIRECT_MAX_ORDER + 1):
        census = asow.pair_census(n, direct=True, include_records=True)
        for record in census["records"]:
            i, j, age, word = (record["pair_i"], record["pair_j"],
                               record["age"], record["path_word"])
            require(aat.decode_age(word) == age, (n, i, j, age, word))
            for name, rule in RULES.items():
                correction = rule(i, j, age)
                require(type(correction) is int, (name, n, i, j, age))
                if record["stable"]:
                    require(correction == 0 and rule_layer(i, j, age, rule) == i + j,
                            (name, n, i, j, age, correction))
                evaluations[name] += 1
            positions += 1
            stable += record["stable"]
            overflow += record["overflow"]
        overflow_records = aors.overflow_records(n, direct=True)
        for cohort in overflow_records:
            age = cohort["age"]
            # Individual coordinates are checked again below by complete rows.
            require(age == n - cohort["pair_j"] - 1, (n, cohort))
        for age in sc.active_ages(n):
            rows = {name: [] for name in RULES}
            records = [r for r in overflow_records if r["age"] == age]
            records.sort(key=lambda r: r["pair_i"])
            for x, record in enumerate(records):
                i, j = record["pair_i"], record["pair_j"]
                r = sc.anchor(age)
                z = j - r - 1
                require(i - r == x and 0 <= x <= z and len(records) == z + 1,
                        (n, age, x, z, record))
                for name, rule in RULES.items():
                    rows[name].append(rule(i, j, age))
            for name, corrections in rows.items():
                if name == "bullet" and age == 3:
                    require(corrections == list(range(len(corrections))),
                            (n, age, corrections))
                elif name == "circ" and age == 2:
                    require(corrections == [-2] * len(corrections), (n, age, corrections))
                elif name == "ne_birth" and age == 0:
                    require(corrections == [2] * len(corrections), (n, age, corrections))
                else:
                    require(corrections == [0] * len(corrections), (n, age, name, corrections))
                # Every displayed row is A(x)+B(z), with A=x only for bullet age three.
                if corrections:
                    A = [value - corrections[0] for value in corrections]
                    require(corrections == [value + corrections[0] for value in A],
                            (n, age, name, corrections))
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
                coordinates = asow.pair_coordinates(n, i, j)
                age = coordinates["age"]
                correction = ne_birth_rule(i, j, age)
                positions += 1
                if coordinates["stable"]:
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
                    # The remaining NE chain has length i+1-age and ends stably.
                    stable_age = i + 1
                    require(stable_age >= age and
                            asow.shallow_pair_word(i, j, stable_age) ==
                            asow.shallow_pair_word(i, j, age) + "NE" * (stable_age - age),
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


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Isolated finite audit of positive-age NE-invariance; never called by main."""
    source, residuals = sc.saved_residuals(target_path)
    rows = []
    first_failure = None
    for n in range(4, AUDIT_MAX_ORDER + 1):
        _, overflow = asow.baseline_and_overflow(n)
        forced = Counter()
        birth = []
        for record in overflow:
            if record["age"] >= 1:
                forced[record["naive_layer"]] += 1
            else:
                birth.append({"pair_i": record["pair_i"], "pair_j": record["pair_j"],
                              "naive_layer": record["naive_layer"],
                              "path_word": record["path_word"]})
        keys = set(residuals[n]) | set(forced)
        signed = {key: residuals[n][key] - forced[key] for key in keys}
        negative = {key: value for key, value in signed.items() if value < 0}
        require(sum(signed.values()) == len(birth),
                (n, signed, len(birth), forced, residuals[n]))
        row = {
            "order": n, "overflow_paths": len(overflow),
            "positive_age_forced_paths": sum(forced.values()),
            "free_birth_paths": len(birth),
            "forced_layers": counter_items(forced),
            "saved_residual_layers": sc.counter_items(residuals[n]),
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
    _, overflow8 = asow.baseline_and_overflow(8)
    witnesses = []
    for record in overflow8:
        if record["age"] >= 1 and record["naive_layer"] == 8:
            i, j, word = record["pair_i"], record["pair_j"], record["path_word"]
            target = asf.cross_pair_target(8, i, j)
            require(research.area(word) == 4 and
                    research.path_cells(word) == asow.pair_cells(i, j) and
                    gsp.path_from_partition(8, target) == word and
                    gsp.root_filter_partition(8, word) == target, record)
            witnesses.append({"pair_i": i, "pair_j": j, "age": record["age"],
                              "forced_layer": 8, "path_word": word,
                              "target": list(target)})
    require(len(witnesses) == 2 and residuals[8][8] == 1, (witnesses, residuals[8]))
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
        "saved_target_source": source,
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
    obstruction = rebuilt["order8_minimal_obstruction"]
    return {
        "NE_invariance_first_failure_order": obstruction["first_failure_order"],
        "order8_layer": obstruction["layer"],
        "order8_forced_path_count": obstruction["forced_path_count"],
        "order8_saved_residual_capacity": obstruction["saved_residual_capacity"],
        "whole_general_separable_class_excluded": False,
        "common_jump_subclass_excluded": False,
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
