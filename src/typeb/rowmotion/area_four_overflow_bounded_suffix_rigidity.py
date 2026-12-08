#!/usr/bin/env python3
"""Round 137: bounded-suffix saturation and exact overflow-age support.

A stable-compatible correction may read the four fixed area cells and a bounded
word suffix.  For window q=0 it must vanish at every age.  For q>=1 it must
vanish at every age a>=floor(q/2)+1.  On those high ages the diagonal H face is
zero, every diagonal transport increment is two, and every cohort layer sum is
an explicit arithmetic-cohort formula.  The age bound is sharp inside the
frozen vertical-curvature class: a separable H=A(x) realizes every lower age.

The construction is target-free.  It neither selects the low-age corrections
nor constructs an independent natural rule for the actual saved target.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import area_four_shallow_overflow_window as asow

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区有界后缀刚性.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
MAX_WINDOW = 12
MAX_MINIMAL_AGE = 6
HIGH_AGE_EXTRA = 4
HIGH_MAX_Z = 8


class VerificationError(ValueError):
    """A suffix, age-support, diagonal, layer-sum or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_window(q: int) -> None:
    require(type(q) is int and q >= 0, q)


def suffix(word: str, q: int) -> str:
    require(type(word) is str and word, word)
    validate_window(q)
    return word[-q:] if q else ""


def saturation_age(q: int) -> int:
    """First age with a universal q-letter suffix; q=0 saturates at birth."""
    validate_window(q)
    return 0 if q == 0 else q // 2 + 1


def universal_suffix(q: int) -> str:
    validate_window(q)
    if q == 0:
        return ""
    s = q // 2
    return "NE" * s if q % 2 == 0 else "E" + "NE" * s


def anchor(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return max(2, age)


def base_layer(age: int, x: int, z: int) -> int:
    r = anchor(age)
    require(type(x) is int and type(z) is int and 0 <= x <= z, (x, z))
    return 2 * r + 1 + x + z


def base_layer_sum(age: int, z: int) -> int:
    require(type(z) is int and z >= 0, z)
    r = anchor(age)
    value = (z + 1) * (4 * r + 2 + 3 * z)
    require(value % 2 == 0, (age, z, value))
    return value // 2


def sharp_A(x: int, h: int) -> int:
    require(type(x) is int and x >= 0 and type(h) is int and h >= 1, (x, h))
    return max(0, x - h + 1)


def validate_sharp_age(q: int, age: int) -> None:
    validate_window(q)
    require(q >= 1 and type(age) is int and 0 <= age <= q // 2, (q, age))


def sharp_rule_correction(q: int, age: int, i: int, j: int,
                          actual_age: int) -> int:
    """A stable-compatible q-suffix rule with H=A(x) at the designated age.

    Fixed area cells determine (i,j).  The special suffix is a lookup keyed by
    those cells, so this really is a function of cells and suffix alone.
    """
    validate_sharp_age(q, age)
    asow.validate_pair(i, j)
    require(type(actual_age) is int and actual_age >= 0, actual_age)
    h = saturation_age(q)
    x = i - anchor(age)
    require(x >= 0, (q, age, i, j, x))
    if x < h:
        return 0
    special = suffix(asow.shallow_pair_word(i, j, age), q)
    observed = suffix(asow.shallow_pair_word(i, j, actual_age), q)
    return sharp_A(x, h) if observed == special else 0


def sharp_row(age: int, h: int, z: int) -> dict:
    r = anchor(age)
    require(h >= 1 and type(z) is int and z >= 0, (age, h, z))
    corrections = [sharp_A(x, h) for x in range(z + 1)]
    layers = [base_layer(age, x, z) - corrections[x] for x in range(z + 1)]
    eta = sharp_A(z, h)
    deviation = (z - h + 2) * (z - h + 1) // 2 if z >= h else 0
    require(sum(corrections) == deviation, (age, h, z, corrections, deviation))
    result = {
        "layers": layers,
        "A": corrections,
        "eta": eta,
        "tau": 2 * r + 2 * z + 1 - eta,
        "layer_sum": sum(layers),
        "base_layer_sum": base_layer_sum(age, z),
        "sum_deviation": deviation,
    }
    require(result["layer_sum"] == result["base_layer_sum"] - deviation, result)
    if z >= 1:
        previous_eta = sharp_A(z - 1, h)
        result["g"] = result["tau"] - (2 * r + 2 * (z - 1) + 1 - previous_eta)
        require(result["g"] == (2 if z < h else 1), (age, h, z, result))
    return result


def formula_path_certificate() -> dict:
    positions = 0
    saturated = [0] * (MAX_WINDOW + 1)
    saturated_stable = [0] * (MAX_WINDOW + 1)
    saturated_overflow = [0] * (MAX_WINDOW + 1)
    for n in range(4, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                coordinates = asow.pair_coordinates(n, i, j)
                age = coordinates["age"]
                word = asow.shallow_pair_word(i, j, age)
                require(word == asow.shallow_pair_word(i, j, n - j - 1), (n, i, j))
                positions += 1
                for q in range(MAX_WINDOW + 1):
                    if age >= saturation_age(q):
                        require(suffix(word, q) == universal_suffix(q), (n, i, j, q))
                        saturated[q] += 1
                        key = saturated_stable if coordinates["stable"] else saturated_overflow
                        key[q] += 1
    require(all(saturated_stable[q] + saturated_overflow[q] == saturated[q]
                for q in range(MAX_WINDOW + 1)), "stable/overflow saturation partition")
    return {
        "orders": [4, FORMULA_MAX_ORDER],
        "windows": [0, MAX_WINDOW],
        "shallow_pair_positions": positions,
        "saturated_positions_by_q": saturated,
        "saturated_stable_positions_by_q": saturated_stable,
        "saturated_overflow_positions_by_q": saturated_overflow,
        "universal_suffixes": [universal_suffix(q) for q in range(MAX_WINDOW + 1)],
        "saturation_ages": [saturation_age(q) for q in range(MAX_WINDOW + 1)],
        "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    positions = stable = overflow = 0
    saturated = [0] * (MAX_WINDOW + 1)
    for n in range(4, DIRECT_MAX_ORDER + 1):
        census = asow.pair_census(n, direct=True, include_records=True)
        for record in census["records"]:
            i, j, age = record["pair_i"], record["pair_j"], record["age"]
            word = record["path_word"]
            require(word == asow.shallow_pair_word(i, j, age), (n, i, j))
            positions += 1
            stable += record["stable"]
            overflow += record["overflow"]
            for q in range(MAX_WINDOW + 1):
                if age >= saturation_age(q):
                    require(suffix(word, q) == universal_suffix(q), (n, i, j, q))
                    saturated[q] += 1
    require((positions, stable, overflow) == (165, 34, 131), (positions, stable, overflow))
    return {
        "orders": [4, DIRECT_MAX_ORDER],
        "actual_paths_checked": positions,
        "stable_paths_checked": stable,
        "overflow_paths_checked": overflow,
        "saturated_actual_path_checks_by_q": saturated,
        "path_cells_and_partition_inverse_checked_by_round121_engine": True,
        "saved_target_read": False,
    }


def high_age_certificate() -> dict:
    rows = increments = prefix_edges = curvature_entries = 0
    examples = []
    for q in range(MAX_WINDOW + 1):
        first = saturation_age(q)
        for age in range(first, first + HIGH_AGE_EXTRA + 1):
            r = anchor(age)
            for z in range(HIGH_MAX_Z + 1):
                layers = [base_layer(age, x, z) for x in range(z + 1)]
                require(layers == [2 * r + 1 + z + x for x in range(z + 1)], layers)
                eta = 0
                tau = 2 * r + 2 * z + 1 - eta
                require(layers[-1] == tau and sum(layers) == base_layer_sum(age, z),
                        (q, age, z, layers))
                curvature = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                             for x in range(1, z)]
                require(not any(curvature), (q, age, z, curvature))
                curvature_entries += len(curvature)
                rows += 1
                if z >= 1:
                    previous = [base_layer(age, x, z - 1) for x in range(z)]
                    require(layers[:-1] == [value + 1 for value in previous],
                            (q, age, z, layers, previous))
                    prefix_edges += z
                    increments += 1
                    require(tau - previous[-1] == 2, (q, age, z, tau, previous[-1]))
                if (q, age, z) in {(0, 0, 2), (4, 3, 2), (12, 7, 2)}:
                    examples.append({"q": q, "age": age, "z": z, "layers": layers,
                                     "eta": eta, "tau": tau,
                                     "S": base_layer_sum(age, z)})
    require(len(examples) == 3, examples)
    return {
        "windows": [0, MAX_WINDOW],
        "extra_ages_after_saturation": HIGH_AGE_EXTRA,
        "z_range": [0, HIGH_MAX_Z],
        "high_age_rows_checked": rows,
        "diagonal_increments_equal_two_checked": increments,
        "prefix_T_i_increments_equal_one_checked": prefix_edges,
        "zero_curvature_entries_checked": curvature_entries,
        "examples": examples,
        "formulas": {
            "H": 0, "eta_z": 0, "tau_z": "2*r+2*z+1", "g_z": 2,
            "S_z": "(z+1)*(4*r+2+3*z)/2",
            "T_i_prefix_increment": 1, "new_curvature": 0,
        },
    }


def sharpness_certificate() -> dict:
    families = designated_positions = stable_positions = high_age_positions = 0
    row_checks = increment_checks = 0
    examples = []
    for q in range(1, MAX_WINDOW + 1):
        h = saturation_age(q)
        universal = universal_suffix(q)
        for age in range(q // 2 + 1):
            r = anchor(age)
            families += 1
            for z in range(h + 4):
                expected = sharp_row(age, h, z)
                observed_layers = []
                for x in range(z + 1):
                    i, j = r + x, r + z + 1
                    correction = sharp_rule_correction(q, age, i, j, age)
                    require(correction == sharp_A(x, h), (q, age, x, z, correction))
                    observed_layers.append(base_layer(age, x, z) - correction)
                    stable_age = i + 1
                    coordinates = asow.pair_coordinates(j + 1 + stable_age, i, j)
                    require(coordinates["stable"], (q, age, i, j, stable_age))
                    require(sharp_rule_correction(q, age, i, j, stable_age) == 0,
                            (q, age, i, j, "stable correction"))
                    stable_positions += 1
                    require(sharp_rule_correction(q, age, i, j, h) == 0,
                            (q, age, i, j, "high-age correction"))
                    high_age_positions += 1
                    designated_positions += 1
                require(observed_layers == expected["layers"],
                        (q, age, z, observed_layers, expected["layers"]))
                row_checks += 1
                if z >= 1:
                    increment_checks += 1
            # A nonzero diagonal correction at z=h, hence g_h=1 and S_h=S^0-1.
            z = h
            i, j = r + z, r + z + 1
            special = suffix(asow.shallow_pair_word(i, j, age), q)
            require(special != universal, (q, age, special, universal))
            require(sharp_rule_correction(q, age, i, j, age) == 1, (q, age, i, j))
            row = sharp_row(age, h, z)
            require(row["eta"] == 1 and row["g"] == 1 and row["sum_deviation"] == 1,
                    (q, age, row))
            if (q, age) in {(1, 0), (2, 1), (4, 2), (12, 6)}:
                examples.append({
                    "q": q, "designated_age": age, "saturation_age": h,
                    "r": r, "nonzero_diagonal_z": z,
                    "nonzero_diagonal_n_i_j": [j + 1 + age, i, j],
                    "special_suffix": special, "universal_suffix": universal,
                    "eta_previous": sharp_A(z - 1, h), "eta": row["eta"],
                    "g": row["g"], "S": row["layer_sum"],
                    "base_S": row["base_layer_sum"], "layers": row["layers"],
                    "A_formula": "max(0,x-h+1)", "B": 0, "D": 0,
                })
    require(families == 48 and len(examples) == 4, (families, examples))
    return {
        "q_range": [1, MAX_WINDOW],
        "families_checked": families,
        "designated_age_positions_checked": designated_positions,
        "stable_positions_with_zero_correction_checked": stable_positions,
        "first_high_age_positions_with_zero_correction_checked": high_age_positions,
        "nontrivial_rows_checked": row_checks,
        "nontrivial_diagonal_increments_checked": increment_checks,
        "allowed_age_support_is_exact": True,
        "sharp_family_belongs_to_separable_vertical_curvature_class": True,
        "examples": examples,
    }


def minimal_window_certificate() -> dict:
    rows = []
    excluded_windows = 0
    for age in range(MAX_MINIMAL_AGE + 1):
        q_min = 1 if age == 0 else 2 * age
        i, j = max(2, age), max(2, age) + 1
        n = j + 1 + age
        coordinates = asow.pair_coordinates(n, i, j)
        require(coordinates["overflow"], (age, n, i, j))
        word = asow.shallow_pair_word(i, j, age)
        for q in range(q_min):
            require(age >= saturation_age(q), (age, q))
            require(suffix(word, q) == universal_suffix(q), (age, q, word))
            excluded_windows += 1
        special = suffix(word, q_min)
        require(special != universal_suffix(q_min), (age, q_min, special))
        rows.append({"age": age, "minimum_window": q_min,
                     "smaller_windows_checked": q_min,
                     "special_suffix_at_minimum": special,
                     "saturated_suffix_at_minimum": universal_suffix(q_min)})
    require(excluded_windows == 43, excluded_windows)
    return {
        "ages": [0, MAX_MINIMAL_AGE],
        "minimum_window_rule": "q_min(0)=1; q_min(a)=2a for a>=1",
        "excluded_smaller_window_checks": excluded_windows,
        "rows": rows,
        "finite_check_is_not_a_saved_target_lower_bound": True,
    }


def build_analysis() -> dict:
    """Build the target-free suffix rigidity theorem and finite cross-checks."""
    formula = formula_path_certificate()
    direct = direct_path_certificate()
    high = high_age_certificate()
    sharp = sharpness_certificate()
    minimal = minimal_window_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-bounded-suffix-rigidity-round137-v1",
            "round": 137, "date": "2026-12-04", "target_file_read": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorems": False,
            "finite_window_bounds_are_not_theorem_bounds": True,
            "arbitrary_order_suffix_saturation_proved": True,
            "exact_age_support_for_stable_compatible_bounded_suffix_rules_proved": True,
            "high_age_diagonal_increment_and_layer_sum_forced": True,
            "sharpness_inside_vertical_curvature_class_proved": True,
            "independent_natural_numerical_rule_for_all_ages_constructed": False,
            "low_age_H_or_S_selected": False,
            "saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "rule_input": "fixed area cells I_(i,j) and suffix_q(W_(i,j)(a)); no separate n input",
            "stable_compatibility": "H=0 on every stable shallow pair",
            "saturation_age": "h(0)=0; h(q)=floor(q/2)+1 for q>=1",
            "universal_suffix_even": "q=2s implies suffix=(NE)^s for age>=s+1",
            "universal_suffix_odd": "q=2s+1 implies suffix=E(NE)^s for age>=s+1",
            "age_support_q0": "empty",
            "age_support_q_positive": "nonzero correction is possible exactly at ages 0<=a<=floor(q/2)",
            "minimum_window": "q_min(0)=1 and q_min(a)=2a for a>=1",
            "high_age_H": "H(x,z,a)=0 for every a>=h(q)",
            "high_age_eta_tau_g": "eta_z=0, tau_z=2r+2z+1, g_z=2",
            "high_age_layers": "k_z(x)=2r+1+x+z",
            "high_age_sum": "S_z(a)=(z+1)(4r+2+3z)/2",
            "high_age_transport": "T_i adds 1 to every old prefix layer; T_g adds 2 to the old tail; new curvature is zero",
            "sharp_family": "at each allowed age choose A(x)=max(0,x-h+1), B=D=0 and trigger it by the designated-age suffix",
            "sharp_family_values": "eta_z=A(z); g_z=2 for z<h and 1 for z>=h; S_z=S_z^0-binomial(z-h+2,2) for z>=h",
            "fixed_cell_round121_is_the_q0_special_case": True,
            "natural_all_age_numerical_rule_not_constructed": True,
        },
        "formula_path_certificate": formula,
        "direct_path_certificate": direct,
        "high_age_certificate": high,
        "sharpness_certificate": sharp,
        "minimum_window_certificate": minimal,
        "summary": {
            "formula_shallow_pair_positions": formula["shallow_pair_positions"],
            "formula_saturated_positions": sum(formula["saturated_positions_by_q"]),
            "direct_actual_paths_checked": direct["actual_paths_checked"],
            "direct_saturated_path_checks": sum(direct["saturated_actual_path_checks_by_q"]),
            "high_age_rows_checked": high["high_age_rows_checked"],
            "diagonal_increments_equal_two_checked": high["diagonal_increments_equal_two_checked"],
            "sharp_vertical_curvature_families_checked": sharp["families_checked"],
            "sharp_stable_zero_checks": sharp["stable_positions_with_zero_correction_checked"],
            "excluded_smaller_window_checks": minimal["excluded_smaller_window_checks"],
            "saved_target_read": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "exact bounded-suffix saturation and exact possible age support",
                "forced high-age diagonal H, increments, arithmetic cohorts and layer sums",
                "sharp low-age counterexamples inside the separable vertical-curvature class",
            ],
            "finite_window_and_order_bounds_are_replay_only": True,
            "high_age_formulas_are_conditional_on_the_bounded_suffix_rule_class": True,
            "low_age_corrections_and_sums_remain_unselected": True,
            "actual_saved_target_is_not_proved_to_use_any_bounded_suffix_rule": True,
            "no_order10_saved_target_residual_used_or_constructed": True,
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
