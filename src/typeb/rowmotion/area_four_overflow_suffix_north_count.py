#!/usr/bin/env python3
"""Round 151: additive north-count amplitude and last-edge concentration.

The round-150 Boolean activation records only whether the actual suffix contains
N.  This round instead uses its additive north-step count c#(a)=#_N(S_a)=(a-1)_+.
On positive-age overflow the correction collapses to i and the layer to j.  Thus
all positive-age interior NE jumps vanish, while the last-overflow edge at i=a
has jump a.  The rule remains positive, stable-calibrated and Ti-unit, lies in
the round-146 class, and is outside the round-144 longitudinal affine class.

The amplitude is an actual additive path-letter statistic, not a fitted target
coefficient.  It is not proved to be the unique natural amplitude or the saved
target rule.  No saved target is read and no solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_boundary_symmetry as obs
from typeb.rowmotion import area_four_overflow_horizontal_age_invariance as hai
from typeb.rowmotion import area_four_overflow_horizontal_ne_commutation as hnc
from typeb.rowmotion import area_four_overflow_nonaffine_saturation_envelope as nse
from typeb.rowmotion import area_four_overflow_suffix_north_activation as sna
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区后缀北步计数.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
DIRECT_SQUARE_MAX_ORDER = 11
KINDS = obs.KINDS
State = tuple[int, int, int]


class VerificationError(ValueError):
    """A count, transport, actual path, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def suffix_text(age: int) -> str:
    return sna.suffix_text(age)


def suffix_north_count(age: int) -> int:
    return suffix_text(age).count("N")


def count_c(age: int) -> int:
    """The additive amplitude #_N(S_a), expressed without target data."""
    hai.validate_age(age)
    return max(0, age - 1)


def count_omega(age: int) -> int:
    return sna.base_omega(age, count_c)


def count_correction(i: int, j: int, age: int) -> int:
    return sna.controlled_correction(i, j, age, count_c)


def collapsed_correction(i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    if age > i:
        return 0
    return i + 1 if age == 0 else i


def count_layer(i: int, j: int, age: int) -> int:
    return sna.controlled_layer(i, j, age, count_c)


def collapsed_layer(i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    if age > i:
        return i + j
    return j - int(age == 0)


def concentrated_vertical_formula(i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    if age == 0:
        return 1
    if age == i:
        require(age >= 2, (i, j, age))
        return age
    return 0


def count_vertical_formula(i: int, j: int, age: int) -> int:
    return sna.vertical_formula(i, j, age, count_c)


def count_horizontal_formula(motion: str, i: int, j: int, age: int) -> int:
    hai.validate_state(i, j, age)
    require(motion in hnc.MOTIONS, motion)
    if motion == "T_i":
        return 1
    if motion == "T_j":
        kind = obs.tj_square_kind(i, j, age)
        return {"interior": 0, "last": 0,
                "cross": 1 - age, "stable": 1}[kind]
    if age <= i:
        return 1
    if age == i + 1:
        return 2 - age
    return 2


def count_tj_age_change_formula(i: int, j: int, age: int) -> int:
    kind = obs.tj_square_kind(i, j, age)
    return {"interior": 0, "last": -age,
            "cross": age, "stable": 0}[kind]


def unit_contrast(i: int, j: int, age: int) -> int:
    """k_count-k_unit: zero except at overflow ages at least three."""
    hai.validate_state(i, j, age)
    return 2 - age if 2 <= age <= i else 0


def plain_counts(values: Counter) -> dict:
    return {str(key): values[key] for key in sorted(values)}


def expected_formula_counts() -> tuple[Counter, Counter, Counter, dict]:
    vertical = Counter({0: 30072, 1: 1653})
    vertical.update({age: 59 - 2 * age for age in range(2, 30)})
    tj = Counter({0: 17374, 1: 12753})
    tj.update({1 - age: 59 - 2 * age for age in range(3, 30)})
    tg = Counter({1: 18271, 2: 13482})
    tg.update({2 - age: 60 - 2 * age for age in range(3, 30)})
    changes = {
        "interior": Counter({0: 16618}),
        "last": Counter({-age: 58 - 2 * age for age in range(2, 29)}),
        "cross": Counter({age: 59 - 2 * age for age in range(3, 30)}),
        "stable": Counter({0: 12753}),
    }
    return vertical, tj, tg, changes


def formula_certificate() -> dict:
    states = overflow_states = stable_states = support_states = 0
    overflow_north_excess_sum = unit_differing_states = 0
    envelope_checks = stable_checks = vertical_checks = 0
    ti_checks = tj_checks = tg_checks = 0
    vertical_counts: Counter = Counter()
    tj_jump_counts: Counter = Counter()
    tg_jump_counts: Counter = Counter()
    changes = {kind: Counter() for kind in KINDS}
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                state = i, j, age
                states += 1
                overflow_states += age <= i
                stable_states += age > i
                activated = age <= i and count_c(age) > 0
                support_states += activated
                overflow_north_excess_sum += count_c(age) if age <= i else 0
                require(count_c(age) == suffix_north_count(age) and
                        activated == (2 <= age <= i), (state, "count support"))
                value = count_layer(*state)
                require(value == collapsed_layer(*state) ==
                        nse.envelope_layer(i, j, age, count_omega, sna.one) >= 1,
                        (state, value, "collapsed positive envelope"))
                require(count_correction(*state) == collapsed_correction(*state) ==
                        nse.envelope_correction(i, j, age, count_omega, sna.one),
                        (state, "collapsed correction"))
                require(value - sna.north_layer(*state) == unit_contrast(*state),
                        (state, "unit contrast"))
                unit_differing_states += value != sna.north_layer(*state)
                envelope_checks += 1
                if age > i:
                    require((value, count_correction(*state)) == (i + j, 0),
                            (state, "stable calibration"))
                    stable_checks += 1
                observed_vertical = hai.vertical_jump(count_layer, state)
                expected_vertical = count_vertical_formula(*state)
                require(observed_vertical == expected_vertical ==
                        concentrated_vertical_formula(*state) ==
                        nse.generic_vertical_formula(i, j, age, count_omega, sna.one),
                        (state, observed_vertical, expected_vertical))
                vertical_counts[observed_vertical] += 1
                vertical_checks += 1
                require(hai.horizontal_jump(count_layer, "T_i", state) ==
                        count_horizontal_formula("T_i", *state) == 1 and
                        hai.horizontal_age_change(count_layer, "T_i", state) == 0,
                        (state, "Ti"))
                ti_checks += 1
                observed_tg = hai.horizontal_jump(count_layer, "T_g", state)
                require(observed_tg == count_horizontal_formula("T_g", *state) ==
                        sna.horizontal_formula("T_g", *state, count_c) ==
                        nse.generic_horizontal_formula("T_g", i, j, age,
                                                       count_omega, sna.one),
                        (state, "Tg", observed_tg))
                tg_jump_counts[observed_tg] += 1
                tg_checks += 1
                if j >= i + 2:
                    kind = obs.tj_square_kind(*state)
                    observed_tj = hai.horizontal_jump(count_layer, "T_j", state)
                    change = obs.observed_tj_age_change(count_layer, state)
                    require(observed_tj == count_horizontal_formula("T_j", *state) ==
                            sna.horizontal_formula("T_j", *state, count_c) and
                            change == count_tj_age_change_formula(*state) ==
                            sna.tj_age_change_formula(*state, count_c) ==
                            nse.generic_tj_age_change(i, j, age, count_omega, sna.one),
                            (state, "Tj", observed_tj, change))
                    require(hai.horizontal_age_change(count_layer, "T_g", state) == change,
                            (state, "Tg/Tj age change"))
                    tj_jump_counts[observed_tj] += 1
                    changes[kind][change] += 1
                    tj_checks += 1
    require((states, overflow_states, stable_states, support_states) ==
            (32509, 18271, 14238, 15022), "state census")
    require((overflow_north_excess_sum, unit_differing_states) == (113680, 13482),
            "excess and unit contrast census")
    require((envelope_checks, stable_checks, vertical_checks, ti_checks,
             tj_checks, tg_checks) ==
            (32509, 14238, 32509, 32509, 30856, 32509), "edge census")
    expected_v, expected_tj, expected_tg, expected_changes = expected_formula_counts()
    require(vertical_counts == expected_v, vertical_counts)
    require(tj_jump_counts == expected_tj, tj_jump_counts)
    require(tg_jump_counts == expected_tg, tg_jump_counts)
    require(changes == expected_changes, changes)

    nonaffine_triples = []
    for age in range(2, 29):
        j = age + 3
        triple = [count_vertical_formula(i, j, age)
                  for i in (age, age + 1, age + 2)]
        observed = [hai.vertical_jump(count_layer, (i, j, age))
                    for i in (age, age + 1, age + 2)]
        pairs = [[count_layer(i, j, age), count_layer(i, j, age + 1)]
                 for i in (age, age + 1, age + 2)]
        require(triple == observed == [age, 0, 0] and
                triple[0] - 2 * triple[1] + triple[2] == age and
                pairs == [[j, j + age], [j, j], [j, j]],
                (age, triple, observed, pairs))
        nonaffine_triples.append({"age": age, "j": j, "vertical_jumps": triple,
                                  "layers_before_after": pairs})
    require([count_omega(age) for age in range(8)] == [3, 2, 2, 3, 4, 5, 6, 7],
            "round-146 omega sequence")
    require(all(sna.positive_at_age(age, count_c) for age in range(61)),
            "count positivity")
    require([sna.round144_affine_age(age, count_c) for age in range(9)] ==
            [True, True, False, False, False, False, False, False, False],
            "count nonaffine ages")
    return {
        "source_orders": [3, FORMULA_MAX_ORDER],
        "states": states, "overflow_states": overflow_states,
        "stable_states": stable_states,
        "north_activated_support_states": support_states,
        "overflow_north_excess_sum": overflow_north_excess_sum,
        "unit_activation_differing_states": unit_differing_states,
        "envelope_layer_checks": envelope_checks,
        "stable_calibration_checks": stable_checks,
        "vertical_edges_checked": vertical_checks,
        "Ti_edges_checked": ti_checks, "Tj_squares_checked": tj_checks,
        "Tg_squares_checked": tg_checks,
        "vertical_jump_counts": plain_counts(vertical_counts),
        "Tj_jump_counts": plain_counts(tj_jump_counts),
        "Tg_jump_counts": plain_counts(tg_jump_counts),
        "Tj_age_changes_by_kind": {kind: plain_counts(value)
                                   for kind, value in changes.items()},
        "north_count_nonaffine_triples": nonaffine_triples,
        "round146_omega_ages_0_through_7": [count_omega(age) for age in range(8)],
        "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    paths: dict[State, dict] = {}
    support_paths = overflow_north_excess_sum = 0
    vertical_counts: Counter = Counter()
    for n in range(3, DIRECT_MAX_ORDER + 1):
        census = asow.pair_census(n, direct=True, include_records=True)
        for record in census["records"]:
            state = record["pair_i"], record["pair_j"], record["age"]
            i, j, age = state
            word = record["path_word"]
            suffix = suffix_text(age)
            north_count = suffix.count("N")
            target = asf.cross_pair_target(n, i, j)
            activated = age <= i and north_count > 0
            require(hnc.order(state) == n and research.area(word) == 4 and
                    research.path_cells(word) == asow.pair_cells(i, j) and
                    word == asow.shallow_pair_word(i, j, age) ==
                    asow.birth_word(i, j) + suffix and
                    gsp.path_from_partition(n, target) == word and
                    gsp.root_filter_partition(n, word) == target and
                    north_count == count_c(age) and
                    activated == (2 <= age <= i) and
                    count_layer(*state) == collapsed_layer(*state) ==
                    nse.envelope_layer(i, j, age, count_omega, sna.one) >= 1,
                    (state, word))
            paths[state] = {**record, "suffix": suffix,
                            "suffix_north_count": north_count,
                            "overflow": age <= i, "activated": activated,
                            "overflow_north_excess": north_count if age <= i else 0}
            support_paths += activated
            overflow_north_excess_sum += north_count if age <= i else 0
            vertical_counts[hai.vertical_jump(count_layer, state)] += 1
    require((len(paths), support_paths, overflow_north_excess_sum) == (165, 50, 80),
            (len(paths), support_paths, overflow_north_excess_sum))
    require(vertical_counts == Counter({0: 104, 1: 45, 2: 7, 3: 5, 4: 3, 5: 1}),
            vertical_counts)

    counts = {kind: 0 for kind in KINDS}
    changes = {kind: Counter() for kind in KINDS}
    birth_squares = ne_squares = 0
    for n in range(3, DIRECT_SQUARE_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 2, n):
                age = n - j - 1
                p, h, u, end = ((i, j, age), (i + 1, j, age),
                                (i, j, age + 1), (i + 1, j, age + 1))
                require(all(state in paths for state in (p, h, u, end)),
                        (p, h, u, end))
                wp, wh, wu, we = (paths[state]["path_word"] for state in (p, h, u, end))
                extension = "EE" if age == 0 else "NE"
                birth_squares += age == 0
                ne_squares += age >= 1
                require(wu == wp + extension and we == wh + extension,
                        (p, "actual suffix square"))
                kind = obs.tj_square_kind(*p)
                before = count_layer(*h) - count_layer(*p)
                after = count_layer(*end) - count_layer(*u)
                change = after - before
                require(change == count_tj_age_change_formula(*p),
                        (p, change, "actual square"))
                counts[kind] += 1
                changes[kind][change] += 1
    require(counts == {"interior": 62, "last": 9, "cross": 6, "stable": 7} and
            (birth_squares, ne_squares) == (28, 56), counts)
    require(changes == {
        "interior": Counter({0: 62}),
        "last": Counter({-4: 1, -3: 3, -2: 5}),
        "cross": Counter({3: 4, 4: 2}),
        "stable": Counter({0: 7})}, changes)

    def path_record(state: State) -> dict:
        item = paths[state]
        return {"state": list(state), "order": hnc.order(state),
                "word": item["path_word"], "suffix": item["suffix"],
                "suffix_north_count": item["suffix_north_count"],
                "overflow": item["overflow"], "activated": item["activated"],
                "overflow_north_excess": item["overflow_north_excess"]}

    vertical_triple = []
    for i in range(2, 5):
        source, target = (i, 6, 2), (i, 6, 3)
        before, after = count_layer(*source), count_layer(*target)
        vertical_triple.append({
            "source": path_record(source), "target": path_record(target),
            "layers_before_after": [before, after],
            "vertical_jump": after - before})
    require([item["vertical_jump"] for item in vertical_triple] == [2, 0, 0] and
            [item["layers_before_after"] for item in vertical_triple] ==
            [[6, 8], [6, 6], [6, 6]], vertical_triple)

    def square_record(state: State) -> dict:
        i, j, age = state
        states = [(i, j, age), (i + 1, j, age),
                  (i, j, age + 1), (i + 1, j, age + 1)]
        layers = [count_layer(*item) for item in states]
        unit_layers = [sna.north_layer(*item) for item in states]
        return {"kind": obs.tj_square_kind(*state),
                "paths_P_H_UP_UH": [path_record(item) for item in states],
                "layers_P_H_UP_UH": layers,
                "round150_unit_layers_P_H_UP_UH": unit_layers,
                "Tj_jump_before_after_U": [layers[1] - layers[0],
                                             layers[3] - layers[2]],
                "Tj_age_change": layers[3] - layers[2] - layers[1] + layers[0]}

    interior = square_record((2, 4, 1))
    last = square_record((2, 4, 2))
    cross = square_record((2, 4, 3))
    require(interior["layers_P_H_UP_UH"] == [4, 4, 4, 4] and
            interior["round150_unit_layers_P_H_UP_UH"] == [4, 4, 4, 4] and
            interior["Tj_age_change"] == 0, interior)
    require(last["layers_P_H_UP_UH"] == [4, 4, 6, 4] and
            last["round150_unit_layers_P_H_UP_UH"] == [4, 4, 6, 5] and
            last["Tj_age_change"] == -2, last)
    require(cross["layers_P_H_UP_UH"] == [6, 4, 6, 7] and
            cross["round150_unit_layers_P_H_UP_UH"] == [6, 5, 6, 7] and
            cross["Tj_age_change"] == 3, cross)
    return {
        "path_orders_validated": [3, DIRECT_MAX_ORDER],
        "square_source_orders": [3, DIRECT_SQUARE_MAX_ORDER],
        "actual_shallow_paths_checked": len(paths),
        "actual_north_activated_paths": support_paths,
        "actual_overflow_north_excess_sum": overflow_north_excess_sum,
        "actual_vertical_jump_counts": plain_counts(vertical_counts),
        "actual_complete_Tj_squares_checked": sum(counts.values()),
        "actual_birth_EE_squares": birth_squares,
        "actual_positive_NE_squares": ne_squares,
        "actual_squares_by_kind": counts,
        "actual_Tj_age_changes_by_kind": {kind: plain_counts(value)
                                          for kind, value in changes.items()},
        "path_word_suffix_area_cells_and_partition_inverse_checked": True,
        "north_count_nonaffine_vertical_actual_path_triple": vertical_triple,
        "north_count_interior_invariant_square": interior,
        "north_count_last_overflow_failure_square": last,
        "north_count_cross_change_three_square": cross,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    formula = formula_certificate()
    direct = direct_path_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-suffix-north-count-round151-v1",
            "round": 151, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "saved_residual_audit_performed": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "north_count_amplitude_defined_by_actual_suffix_geometry": True,
            "north_count_amplitude_unique_or_target_forced": False,
            "round150_unit_activation_is_not_the_additive_north_count": True,
            "positive_overflow_correction_is_i_and_layer_is_j": True,
            "all_positive_age_interior_NE_jumps_vanish": True,
            "last_overflow_jump_at_age_a_is_a": True,
            "north_count_rule_inside_round146_fixed_age_affine_class": True,
            "north_count_rule_outside_round144_longitudinal_affine_class": True,
            "north_count_rule_preserves_all_interior_Tj_age_invariance": True,
            "north_count_rule_fails_last_overflow_and_cross_symmetry": True,
            "round149_symmetric_collapse_hypotheses_hold_for_count_rule": False,
            "old_round144_order9_obstruction_covers_count_rule": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "state": "(i,j,a), i>=2, j>i, a>=0; n=j+a+1",
            "suffix": "S(0) empty; S(a)=EE(NE)^(a-1) for a>=1",
            "north_count_amplitude": "c#(a)=#_N(S(a))=(a-1)_+",
            "collapsed_correction": "i+1 at age zero overflow; i at positive-age overflow; zero stable",
            "collapsed_layer": "j-1 at age zero; j at positive-age overflow; i+j stable",
            "round146_parameters": "alpha(a)=1; omega=(3,2,2,3,4,5,...)",
            "vertical_concentration": "V(0)=1; V(a,i)=a on i=a>=2 and zero otherwise",
            "unit_activation_contrast": "k_count-k_unit=2-a for 2<=a<=i and zero otherwise",
        },
        "arbitrary_order_theorems": {
            "suffix_north_count_is_age_minus_1_positive_part": True,
            "count_rule_is_positive_stable_calibrated_and_Ti_unit": True,
            "positive_age_overflow_correction_is_i_and_layer_is_j": True,
            "all_positive_age_interior_NE_jumps_vanish": True,
            "last_overflow_jump_is_a_and_each_age_gives_a_0_0": True,
            "count_rule_is_inside_round146_but_outside_round144": True,
            "Tj_jumps_are_0_0_1_minus_a_1_in_the_four_regions": True,
            "Tg_jumps_are_1_1_2_minus_a_2_in_the_four_regions": True,
            "Tj_age_changes_are_0_minus_a_a_0_in_the_four_regions": True,
            "interior_symmetry_survives_but_last_and_cross_symmetry_fail": True,
            "additive_count_does_not_identify_actual_target_rule": False,
        },
        "formula_certificate": formula,
        "direct_path_certificate": direct,
        "summary": {
            "formula_states": formula["states"],
            "formula_north_activated_support_states": formula[
                "north_activated_support_states"],
            "formula_overflow_north_excess_sum": formula["overflow_north_excess_sum"],
            "formula_unit_activation_differing_states": formula[
                "unit_activation_differing_states"],
            "formula_nonaffine_age_triples": len(formula["north_count_nonaffine_triples"]),
            "direct_actual_shallow_paths": direct["actual_shallow_paths_checked"],
            "direct_north_activated_paths": direct["actual_north_activated_paths"],
            "direct_actual_complete_Tj_squares": direct[
                "actual_complete_Tj_squares_checked"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "unit_N_weight_is_an_additive_path_statistic_not_a_target_fit": True,
            "additive_count_is_not_claimed_to_be_the_unique_natural_amplitude": True,
            "round150_unit_activation_and_round151_count_are_different_rules": True,
            "last_overflow_stable_truncation_remains_the_nonaffine_mechanism": True,
            "old_order9_obstruction_is_not_rerun_and_does_not_cover_this_nonmember": True,
            "stable_calibration_remains_an_assumption_for_original_problem": True,
            "no_saved_target_viability_or_residual_match_claim": True,
            "finite_replay_ranges_are_not_theorem_bounds": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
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
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
