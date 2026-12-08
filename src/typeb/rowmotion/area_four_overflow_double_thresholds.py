#!/usr/bin/env python3
"""Round 140: two-coordinate diagonal thresholds and residual rigidity.

For arbitrary integer tables f(a), h(a), put
H=max(0,x-f(a))+max(0,z-h(a)).  The second hinge permits frozen prefix
transport and zero diagonal-tail increments.  All cohort formulas remain
explicit.  A separate saved-target audit proves that the whole class still
cannot match the saved residuals through order six.  The main construction
never reads target coefficients.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter
from functools import lru_cache
from pathlib import Path
from typing import Callable

from typeb.rowmotion import area_four_overflow_diagonal_thresholds as adt
from typeb.rowmotion import area_four_overflow_newborn_support_extension as ans
from typeb.rowmotion import area_four_overflow_register_separability as aors

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区双对角阈值族.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区双对角阈值残差有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
MAX_AGE = 10
MAX_Z = 12
MIN_THRESHOLD = -3
MAX_THRESHOLD = 8
AUDIT_REPLAY_MAX_ORDER = 9
AUDIT_MIN_THRESHOLD = -4
AUDIT_MAX_THRESHOLD = 6


class VerificationError(ValueError):
    """A double-threshold, residual-audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def anchor(age: int) -> int:
    return adt.anchor(age)


def birth_order(age: int) -> int:
    return adt.birth_order(age)


def active_ages(n: int) -> tuple[int, ...]:
    return adt.active_ages(n)


def newborn_age(n: int) -> int | None:
    return adt.newborn_age(n)


def cohort_length(n: int, age: int) -> int:
    return adt.cohort_length(n, age)


def base_layer_sum(age: int, z: int) -> int:
    return adt.base_layer_sum(age, z)


def validate_xz(x: int, z: int) -> None:
    adt.validate_xz(x, z)


def validate_threshold_pair(threshold_f: int, threshold_h: int) -> None:
    require(type(threshold_f) is int and type(threshold_h) is int,
            (threshold_f, threshold_h))


def double_H(x: int, z: int, threshold_f: int, threshold_h: int) -> int:
    require(type(x) is int and type(z) is int and x >= 0 and z >= 0, (x, z))
    validate_threshold_pair(threshold_f, threshold_h)
    return max(0, x - threshold_f) + max(0, z - threshold_h)


def double_layer(age: int, x: int, z: int,
                 threshold_f: int, threshold_h: int) -> int:
    require(type(age) is int and age >= 0, age)
    validate_xz(x, z)
    validate_threshold_pair(threshold_f, threshold_h)
    return 2 * anchor(age) + 1 + x + z - double_H(x, z, threshold_f, threshold_h)


def closed_form_deviation(z: int, threshold_f: int, threshold_h: int) -> int:
    require(type(z) is int and z >= 0, z)
    validate_threshold_pair(threshold_f, threshold_h)
    return (adt.closed_form_deviation(z, threshold_f) +
            (z + 1) * max(0, z - threshold_h))


@lru_cache(maxsize=None)
def double_row(age: int, z: int, threshold_f: int, threshold_h: int) -> dict:
    require(type(age) is int and age >= 0 and type(z) is int and z >= 0, (age, z))
    validate_threshold_pair(threshold_f, threshold_h)
    r = anchor(age)
    corrections_x = [max(0, x - threshold_f) for x in range(z + 1)]
    correction_z = max(0, z - threshold_h)
    corrections = [value + correction_z for value in corrections_x]
    layers = [2 * r + 1 + x + z - corrections[x] for x in range(z + 1)]
    require(layers == [2 * r + 1 + min(x, threshold_f) + min(z, threshold_h)
                       for x in range(z + 1)],
            (age, z, threshold_f, threshold_h, layers))
    eta = max(0, z - threshold_f) + correction_z
    tau = 2 * r + 1 + min(z, threshold_f) + min(z, threshold_h)
    require(tau == 2 * r + 2 * z + 1 - eta == layers[-1],
            (age, z, threshold_f, threshold_h))
    deviation = sum(corrections)
    require(deviation == closed_form_deviation(z, threshold_f, threshold_h),
            (z, threshold_f, threshold_h, deviation))
    curvature = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                 for x in range(1, z)]
    expected_curvature = [-1 if 1 <= threshold_f < z and x == threshold_f else 0
                          for x in range(1, z)]
    require(curvature == expected_curvature,
            (age, z, threshold_f, threshold_h, curvature))
    plateau = max(1, min(z + 1, z - threshold_f + 1))
    require(layers.count(layers[-1]) == plateau,
            (age, z, threshold_f, threshold_h, layers, plateau))
    result = {
        "H": corrections, "H_x": corrections_x, "H_z": correction_z,
        "layers": layers, "eta": eta, "tau": tau,
        "layer_sum": sum(layers), "base_layer_sum": base_layer_sum(age, z),
        "sum_deviation": deviation, "curvature": curvature,
        "plateau_multiplicity": plateau,
    }
    require(result["layer_sum"] == result["base_layer_sum"] - deviation, result)
    if z:
        previous = double_row(age, z - 1, threshold_f, threshold_h)
        prefix = int(1 <= z <= threshold_h)
        result["prefix_increment"] = prefix
        result["g"] = tau - previous["tau"]
        require(result["g"] == int(1 <= z <= threshold_f) + int(1 <= z <= threshold_h),
                (age, z, threshold_f, threshold_h, result["g"]))
        require(layers[:-1] == [value + prefix for value in previous["layers"]],
                (age, z, threshold_f, threshold_h, "T_i prefix"))
    return result


def one_sided_row(age: int, z: int, threshold_f: int) -> dict:
    """On any fixed row, h=z+1 exactly suppresses the second hinge."""
    row = double_row(age, z, threshold_f, z + 1)
    previous = adt.threshold_row(age, z, threshold_f)
    for key in ("H", "layers", "eta", "tau", "layer_sum", "base_layer_sum",
                "sum_deviation", "curvature", "plateau_multiplicity"):
        require(row[key] == previous[key], (age, z, threshold_f, key))
    if z:
        require(row["g"] == previous["g"] and row["prefix_increment"] == 1,
                (age, z, threshold_f))
    return row


def uniform_row(age: int, z: int) -> dict:
    """The round-138 uniform rule is recovered rowwise by f=a,h=z+1."""
    row = one_sided_row(age, z, age)
    previous = adt.uniform_row(age, z)
    for key in ("H", "layers", "eta", "tau", "layer_sum", "base_layer_sum",
                "sum_deviation", "curvature", "plateau_multiplicity"):
        require(row[key] == previous[key], (age, z, key))
    return row


def birth_layer(age: int, threshold_f: int, threshold_h: int) -> int:
    require(type(age) is int and age >= 0, age)
    validate_threshold_pair(threshold_f, threshold_h)
    value = double_row(age, 0, threshold_f, threshold_h)["layers"][0]
    require(value == 2 * anchor(age) + 1 + min(0, threshold_f) + min(0, threshold_h)
            and value <= 2 * anchor(age) + 1,
            (age, threshold_f, threshold_h, value))
    return value


def negative_two_age0_row(n: int, threshold_h: int) -> list[int]:
    """Age-zero row for f(0)=-2 and integer h(0)>=1."""
    require(type(n) is int and n >= 4 and type(threshold_h) is int and threshold_h >= 1,
            (n, threshold_h))
    z = n - 4
    layers = double_row(0, z, -2, threshold_h)["layers"]
    require(layers == [3 + min(z, threshold_h)] * (n - 3), (n, threshold_h, layers))
    return layers


def predicted_layers(n: int, thresholds: dict[int, tuple[int, int]]) -> dict[int, list[int]]:
    require(type(n) is int and n >= 4 and type(thresholds) is dict and
            set(thresholds) == set(active_ages(n)), (n, thresholds))
    result = {}
    for age in active_ages(n):
        pair = thresholds[age]
        require(type(pair) is tuple and len(pair) == 2, (age, pair))
        validate_threshold_pair(*pair)
        z = cohort_length(n, age) - 1
        result[age] = double_row(age, z, *pair)["layers"]
    return result


def combined_counter(rows: dict[int, list[int]]) -> Counter[int]:
    return Counter(itertools.chain.from_iterable(rows.values()))


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def threshold_tables() -> tuple[tuple[str, Callable[[int, int], tuple[int, int]]], ...]:
    return (
        ("round138_uniform_rowwise", lambda age, z: (age, z + 1)),
        ("constant_negative_two_zero", lambda age, z: (-2, 0)),
        ("constant_negative_two_two", lambda age, z: (-2, 2)),
        ("constant_zero_zero", lambda age, z: (0, 0)),
    )


def formula_path_certificate() -> dict:
    positions = evaluations = births = 0
    by_rule = Counter()
    for n in range(4, FORMULA_MAX_ORDER + 1):
        records = aors.overflow_records(n)
        require(len(records) == sum(cohort_length(n, age) for age in active_ages(n)),
                (n, len(records)))
        for record in records:
            i, j, age = record["pair_i"], record["pair_j"], record["age"]
            r = anchor(age)
            x, z = i - r, j - r - 1
            validate_xz(x, z)
            require(n == birth_order(age) + z and
                    z == cohort_length(n, age) - 1 and record["naive_layer"] == i + j,
                    (n, i, j, age, x, z))
            for name, function in threshold_tables():
                threshold_f, threshold_h = function(age, z)
                observed = i + j - double_H(x, z, threshold_f, threshold_h)
                expected = double_row(age, z, threshold_f, threshold_h)["layers"][x]
                require(observed == expected == double_layer(age, x, z, threshold_f, threshold_h),
                        (n, i, j, age, threshold_f, threshold_h, observed, expected))
                if name == "round138_uniform_rowwise":
                    require(observed == uniform_row(age, z)["layers"][x] and
                            double_H(x, z, threshold_f, threshold_h) ==
                            adt.aat.uniform_correction(i, j, age), (n, i, j, age))
                by_rule[name] += 1
                evaluations += 1
            births += z == 0
            positions += 1
    require(positions == 18271 and evaluations == 4 * positions,
            (positions, evaluations))
    return {
        "orders": [4, FORMULA_MAX_ORDER], "overflow_positions": positions,
        "cohort_birth_positions": births, "layer_evaluations": evaluations,
        "evaluations_by_rule": dict(sorted(by_rule.items())),
        "all_four_rules_checked_on_every_formula_position": True,
        "round138_rule_recovered_rowwise": True, "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    positions = evaluations = 0
    for n in range(4, DIRECT_MAX_ORDER + 1):
        for record in aors.overflow_records(n, direct=True):
            i, j, age = record["pair_i"], record["pair_j"], record["age"]
            r = anchor(age)
            x, z = i - r, j - r - 1
            for name, function in threshold_tables():
                threshold_f, threshold_h = function(age, z)
                observed = i + j - double_H(x, z, threshold_f, threshold_h)
                expected = double_row(age, z, threshold_f, threshold_h)["layers"][x]
                require(observed == expected, (n, record["path_word"], name, observed))
                evaluations += 1
            positions += 1
    require(positions == 131 and evaluations == 524, (positions, evaluations))
    return {
        "orders": [4, DIRECT_MAX_ORDER], "actual_overflow_paths": positions,
        "layer_evaluations": evaluations,
        "actual_path_area_cells_and_partition_inverse_checked_by_round121_engine": True,
        "saved_target_read": False,
    }


def cohort_certificate() -> dict:
    rows = positions = births = prefix_edges = curvature_entries = 0
    negative_curvature_rows = round139_rows = uniform_rows = forced_rows = 0
    prefix_frozen_rows = tail_zero_rows = tail_two_rows = 0
    examples = []
    wanted = {(0, 2, -2, 1), (0, 2, -2, 2), (2, 5, -2, 0),
              (2, 5, 0, 0), (2, 5, 2, 3), (2, 5, 4, 1), (2, 5, 8, 8)}
    for age in range(MAX_AGE + 1):
        for z in range(MAX_Z + 1):
            for threshold_f in range(MIN_THRESHOLD, MAX_THRESHOLD + 1):
                for threshold_h in range(MIN_THRESHOLD, MAX_THRESHOLD + 1):
                    row = double_row(age, z, threshold_f, threshold_h)
                    naive_layers = [2 * anchor(age) + 1 + x + z -
                                    double_H(x, z, threshold_f, threshold_h)
                                    for x in range(z + 1)]
                    require(row["layers"] == naive_layers,
                            (age, z, threshold_f, threshold_h))
                    require(row["sum_deviation"] == sum(row["H"]),
                            (age, z, threshold_f, threshold_h))
                    if z == 0:
                        births += 1
                        require(birth_layer(age, threshold_f, threshold_h) ==
                                row["layers"][0] <= 2 * anchor(age) + 1,
                                (age, threshold_f, threshold_h))
                    else:
                        prefix_frozen_rows += row["prefix_increment"] == 0
                        tail_zero_rows += row["g"] == 0
                        tail_two_rows += row["g"] == 2
                    if threshold_h == z + 1:
                        round139_rows += 1
                        previous = adt.threshold_row(age, z, threshold_f)
                        for key in ("H", "layers", "eta", "tau", "layer_sum",
                                    "base_layer_sum", "sum_deviation", "curvature",
                                    "plateau_multiplicity"):
                            require(row[key] == previous[key],
                                    (age, z, threshold_f, threshold_h, key))
                    if threshold_f == age and threshold_h == z + 1:
                        uniform_rows += 1
                        require(uniform_row(age, z) == row, (age, z))
                    if age == 0 and threshold_f == -2 and threshold_h >= 1:
                        forced_rows += 1
                        require(row["layers"] == negative_two_age0_row(z + 4, threshold_h),
                                (z, threshold_h, row))
                    rows += 1
                    positions += z + 1
                    prefix_edges += z
                    curvature_entries += len(row["curvature"])
                    negative_curvature_rows += any(row["curvature"])
                    key = (age, z, threshold_f, threshold_h)
                    if key in wanted:
                        examples.append({"age": age, "z": z,
                                         "threshold_f": threshold_f, "threshold_h": threshold_h,
                                         **{name: row[name] for name in
                                            ("H", "H_x", "H_z", "layers", "eta", "tau", "g",
                                             "prefix_increment", "layer_sum", "sum_deviation",
                                             "curvature", "plateau_multiplicity") if name in row}})
    require(len(examples) == len(wanted), examples)
    return {
        "ages": [0, MAX_AGE], "z_values": [0, MAX_Z],
        "thresholds": [MIN_THRESHOLD, MAX_THRESHOLD],
        "threshold_pairs_per_age_and_z": (MAX_THRESHOLD - MIN_THRESHOLD + 1) ** 2,
        "rows_checked": rows, "positions_checked": positions,
        "birth_rows_checked": births, "prefix_T_i_edges_checked": prefix_edges,
        "prefix_frozen_rows_checked": prefix_frozen_rows,
        "zero_diagonal_tail_increment_rows_checked": tail_zero_rows,
        "two_diagonal_tail_increment_rows_checked": tail_two_rows,
        "curvature_entries_checked": curvature_entries,
        "rows_with_one_negative_curvature_checked": negative_curvature_rows,
        "round139_rows_identified": round139_rows,
        "round138_uniform_rows_identified": uniform_rows,
        "forced_negative_two_age0_rows_checked": forced_rows,
        "examples": examples, "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build only target-free double-threshold certificates."""
    formula = formula_path_certificate()
    direct = direct_path_certificate()
    cohorts = cohort_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-double-thresholds-round140-v1",
            "round": 140, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorem": False,
            "arbitrary_integer_double_threshold_cohorts_proved": True,
            "prefix_increment_can_be_zero": True,
            "diagonal_tail_increment_can_be_zero": True,
            "finite_saved_target_audit_in_main_witness": False,
            "uniform_rule_target_compatible_claimed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "domain": "x=i-r, z=j-r-1, 0<=x<=z, r=max(2,a), n=a+r+2+z",
            "threshold_tables": "f,h are arbitrary integer-valued functions of age a",
            "H": "H_(f,h)=max(0,x-f(a))+max(0,z-h(a))",
            "layers": "k_z(x)=2*r+1+min(x,f(a))+min(z,h(a))",
            "eta_tau": "eta_z=max(0,z-f)+max(0,z-h); tau_z=2*r+1+min(z,f)+min(z,h)",
            "prefix_transport": "T_i adds 1 exactly when 1<=z<=h, and adds 0 otherwise",
            "diagonal_transport": "g_z=1_{1<=z<=f}+1_{1<=z<=h}, hence g_z is 0,1 or 2",
            "sum": "S_z=S_z^0-D_z(f)-(z+1)*max(0,z-h)",
            "curvature": "the only possible nonzero horizontal second difference is c_f=-1 when 1<=f<z",
            "plateau_multiplicity": "max(1,min(z+1,z-f+1))",
            "birth_layer": "2*r+1+min(0,f)+min(0,h)<=2*r+1",
            "negative_two_age0": "if f(0)=-2 and h(0)>=1, the order-n age-0 row is [3+min(n-4,h(0))] repeated n-3 times",
            "round139_rowwise_special_case": "on any fixed row, h=z+1 suppresses the second hinge and recovers H_f=max(0,x-f)",
        },
        "formula_path_certificate": formula,
        "direct_path_certificate": direct,
        "cohort_certificate": cohorts,
        "summary": {
            "formula_overflow_positions": formula["overflow_positions"],
            "formula_layer_evaluations": formula["layer_evaluations"],
            "direct_actual_overflow_paths": direct["actual_overflow_paths"],
            "direct_layer_evaluations": direct["layer_evaluations"],
            "threshold_rows_checked": cohorts["rows_checked"],
            "threshold_positions_checked": cohorts["positions_checked"],
            "prefix_frozen_rows_checked": cohorts["prefix_frozen_rows_checked"],
            "zero_diagonal_tail_increment_rows_checked": cohorts["zero_diagonal_tail_increment_rows_checked"],
            "round139_rows_identified": cohorts["round139_rows_identified"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_result_is_only_the_double_threshold_family_formulas": True,
            "finite_windows_are_replay_not_theorem_bounds": True,
            "saved_residual_exclusion_is_not_in_main_witness": True,
            "no_independent_path_geometry_selects_a_threshold_table": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def saved_residuals(target_path: str | Path = DEFAULT_TARGETS) -> tuple[str, dict[int, Counter[int]]]:
    """The only target-reading entry point; never called by build_analysis."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    raw = json.loads(path.read_text(encoding="utf-8"))
    orders, residuals = ans.saved_target_coverage_and_residuals(path)
    require(orders == list(range(1, 10)) and sorted(residuals) == list(range(4, 10)),
            (orders, residuals.keys()))
    return raw["source"], residuals


def match_record(table: dict[int, tuple[int, int]], predicted: dict[int, list[int]]) -> dict:
    return {"thresholds": [list(table[age]) for age in sorted(table)],
            "layers": {str(age): predicted[age] for age in sorted(predicted)}}


def bounded_threshold_replay(residuals: dict[int, Counter[int]]) -> dict:
    """Stable finite extensions only; the general proof has no threshold bound."""
    pairs = list(itertools.product(range(AUDIT_MIN_THRESHOLD, AUDIT_MAX_THRESHOLD + 1),
                                   repeat=2))
    rows = []
    matches: list[tuple[dict[int, tuple[int, int]], dict]] = []
    for n in range(4, 7):
        age = newborn_age(n)
        previous = list(matches)
        matches = []
        checks = 0
        if n == 4:
            require(age == 0 and not previous, (n, age, previous))
            for pair in pairs:
                checks += 1
                table = {0: pair}
                predicted = predicted_layers(n, table)
                if combined_counter(predicted) == residuals[n]:
                    matches.append((table, match_record(table, predicted)))
        else:
            require(age == n - 4 and previous, (n, age, len(previous)))
            for old_table, old_record in previous:
                for pair in pairs:
                    checks += 1
                    table = {**old_table, age: pair}
                    predicted = predicted_layers(n, table)
                    if combined_counter(predicted) == residuals[n]:
                        matches.append((table, match_record(table, predicted)))
        expected_count = {4: 15, 5: 294, 6: 0}[n]
        require(len(matches) == expected_count, (n, len(matches)))
        rows.append({"order": n, "threshold_window": [AUDIT_MIN_THRESHOLD, AUDIT_MAX_THRESHOLD],
                     "threshold_pairs_per_age": len(pairs),
                     "stable_tables_extended": len(previous),
                     "candidate_tables_checked": checks,
                     "exact_matches_in_window": len(matches),
                     "matches": [record for table, record in matches]})
    return {"orders": [4, 6], "rows": rows,
            "tables_are_extended_stably_from_orders4_through6": True,
            "bounded_enumeration_is_not_the_general_obstruction_proof": True}


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Isolated residual audit; the core exclusion uses only orders four--six."""
    source, residuals = saved_residuals(target_path)
    require(residuals[4] == Counter({3: 1}) and
            residuals[5] == Counter({4: 2, 5: 1}) and
            residuals[6] == Counter({5: 3, 6: 2, 7: 1}), residuals)

    comparisons = []
    for n in range(4, AUDIT_REPLAY_MAX_ORDER + 1):
        thresholds = {age: (age, cohort_length(n, age)) for age in active_ages(n)}
        predicted = predicted_layers(n, thresholds)
        observed = combined_counter(predicted)
        missing = residuals[n] - observed
        excess = observed - residuals[n]
        comparisons.append({
            "order": n, "predicted_layers": {str(age): predicted[age] for age in sorted(predicted)},
            "predicted_counter": integer_items(observed),
            "saved_residual_counter": integer_items(residuals[n]),
            "exact_match": observed == residuals[n],
            "missing_from_prediction": integer_items(missing),
            "excess_in_prediction": integer_items(excess),
        })
    require(not any(row["exact_match"] for row in comparisons), comparisons)

    # Closed proof for every pair of integer threshold tables.
    require(birth_layer(0, -2, 0) == birth_layer(0, -1, -1) ==
            birth_layer(0, 0, -2) == 3, "order-four sign classes")
    order5_cases = {
        "f0=-2,h0=0": double_row(0, 1, -2, 0)["layers"],
        "f0=-2,h0=1": double_row(0, 1, -2, 1)["layers"],
        "f0=h0=-1": double_row(0, 1, -1, -1)["layers"],
        "f0=0,h0=-2": double_row(0, 1, 0, -2)["layers"],
        "f0=1,h0=-2": double_row(0, 1, 1, -2)["layers"],
    }
    require(order5_cases == {"f0=-2,h0=0": [3, 3], "f0=-2,h0=1": [4, 4],
                             "f0=h0=-1": [3, 3], "f0=0,h0=-2": [3, 3],
                             "f0=1,h0=-2": [3, 4]}, order5_cases)
    age0_at5 = negative_two_age0_row(5, 1)
    remainder5 = residuals[5] - Counter(age0_at5)
    require(age0_at5 == [4, 4] and remainder5 == Counter({5: 1}), (age0_at5, remainder5))
    require(birth_layer(1, 0, 0) == 5 and
            all(birth_layer(1, f, h) == 5 for f in range(4) for h in range(4)) and
            all(birth_layer(1, f, h) < 5 for f in range(-3, 3) for h in range(-3, 3)
                if f < 0 or h < 0), "order-five age-one forcing")

    age0_h1_at6 = negative_two_age0_row(6, 1)
    age0_at6 = negative_two_age0_row(6, 2)
    require(age0_h1_at6 == [4, 4, 4] and residuals[6][4] == 0 and
            negative_two_age0_row(6, 8) == age0_at6, (age0_h1_at6, age0_at6))
    remainder6 = residuals[6] - Counter(age0_at6)
    newborn_max6 = 2 * anchor(2) + 1
    require(age0_at6 == [5, 5, 5] and remainder6 == Counter({6: 2, 7: 1}) and
            newborn_max6 == 5 < min(remainder6), (age0_at6, remainder6, newborn_max6))
    bounded = bounded_threshold_replay(residuals)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-double-threshold-residual-audit-round140-v1",
            "round": 140, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "core_threshold_obstruction_orders": [4, 6],
            "core_threshold_obstruction_uses_conditional_orders_7_to_9": False,
            "round138_uniform_rule_minimum_failure_order": 4,
            "all_integer_double_threshold_rules_cannot_match_through_order": 6,
            "orders4_and5_are_not_falsifications_of_the_whole_double_threshold_class": True,
            "saved_target_provenance_independently_recomputed": False,
            "bounded_threshold_search_is_not_the_general_proof": True,
            "order10_saved_residual_available": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "saved_target_source": source,
        "saved_residual_layers": {str(n): integer_items(residuals[n]) for n in sorted(residuals)},
        "uniform_rule_comparisons": comparisons,
        "general_double_threshold_obstruction": {
            "threshold_class": "H_(f,h)=max(0,x-f(a))+max(0,z-h(a)), f,h arbitrary integers",
            "order4": {
                "only_active_age": 0, "base_birth_layer": 5, "saved_layer": 3,
                "equation": "5+min(0,f(0))+min(0,h(0))=3",
                "sign_classes": ["f0=-2,h0>=0", "f0=h0=-1", "f0>=0,h0=-2"],
                "round138_f0_h0": [0, 1], "round138_predicted_layer": 5,
            },
            "order5_after_order4_forcing": {
                "age0_case_rows": order5_cases,
                "only_surviving_sign_class": "f0=-2 and h0>=1",
                "forced_age0_layers": age0_at5,
                "remaining_saved_residual": integer_items(remainder5),
                "newborn_age": 1,
                "newborn_layer": "5+min(0,f(1))+min(0,h(1))",
                "forced_condition": "f(1)>=0 and h(1)>=0",
                "no_condition_on_ages_not_yet_active": True,
            },
            "order6_after_previous_forcing": {
                "age0_if_h0_equals_1": age0_h1_at6,
                "h0_equals_1_contradiction": "the row contains layer 4, which is absent from R_6",
                "forced_age0_layers_if_h0_at_least_2": age0_at6,
                "remaining_saved_residual": integer_items(remainder6),
                "newborn_age": 2, "newborn_layer_upper_bound": newborn_max6,
                "remaining_minimum_layer": min(remainder6),
                "contradiction": "if h0>=2, the newborn age-2 point has layer<=5 but every remaining saved layer is >=6",
                "age1_choice_cannot_repair_the_contradiction": True,
            },
            "minimum_failure_order_after_matching_orders4_and5": 6,
            "general_proof_uses_no_threshold_bound": True,
            "general_proof_uses_no_conditional_saved_target_orders": True,
        },
        "bounded_threshold_replay": bounded,
        "order10_missing_from_saved_targets": True,
        "uniform_rule_is_not_target_compatible": True,
        "double_threshold_class_is_not_a_natural_area_partner": True,
        "original_problem_solved": False,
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
    return {"round138_uniform_rule_minimum_failure_order": 4,
            "integer_double_threshold_class_failure_order": 6,
            "bounded_exact_match_counts_at_orders_4_5_6": [15, 294, 0],
            "core_uses_conditional_orders_7_to_9": False,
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
