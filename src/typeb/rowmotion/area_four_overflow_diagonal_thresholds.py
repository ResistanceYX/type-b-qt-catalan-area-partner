#!/usr/bin/env python3
"""Round 139: diagonal threshold cohorts and a saved-residual obstruction.

For an arbitrary integer threshold f(a), put H_f=max(0,x-f(a)) on the
fixed-age overflow triangle.  Its cohorts, curvature, sums, transport and
plateaus are explicit.  The round-138 uniform family is f(a)=a.  A separate
saved-target audit proves that this whole threshold class cannot match the
saved residuals through order six; H*= itself already fails at order four.
The main construction never reads target coefficients.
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

from typeb.rowmotion import area_four_overflow_adaptive_terminal_decoding as aat
from typeb.rowmotion import area_four_overflow_newborn_support_extension as ans
from typeb.rowmotion import area_four_overflow_register_separability as aors

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区对角阈值族.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区对角阈值残差有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
MAX_AGE = 12
MAX_Z = 16
MIN_THRESHOLD = -4
MAX_THRESHOLD = 16
AUDIT_REPLAY_MAX_ORDER = 9


class VerificationError(ValueError):
    """A threshold-cohort, residual-audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def anchor(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return max(2, age)


def birth_order(age: int) -> int:
    return age + anchor(age) + 2


def active_ages(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 4, n)
    return tuple(age for age in range(n + 1) if birth_order(age) <= n)


def newborn_age(n: int) -> int | None:
    births = [age for age in active_ages(n) if birth_order(age) == n]
    require(len(births) <= 1, (n, births))
    return births[0] if births else None


def cohort_length(n: int, age: int) -> int:
    require(type(n) is int and n >= 4 and type(age) is int and age >= 0, (n, age))
    return max(0, n - birth_order(age) + 1)


def validate_xz(x: int, z: int) -> None:
    require(type(x) is int and type(z) is int and 0 <= x <= z, (x, z))


def base_layer_sum(age: int, z: int) -> int:
    require(type(age) is int and age >= 0 and type(z) is int and z >= 0, (age, z))
    return (z + 1) * (4 * anchor(age) + 2 + 3 * z) // 2


def threshold_H(x: int, threshold: int) -> int:
    require(type(x) is int and x >= 0 and type(threshold) is int, (x, threshold))
    return max(0, x - threshold)


def threshold_layer(age: int, x: int, z: int, threshold: int) -> int:
    require(type(age) is int and age >= 0 and type(threshold) is int, (age, threshold))
    validate_xz(x, z)
    return 2 * anchor(age) + 1 + x + z - threshold_H(x, threshold)


def closed_form_deviation(z: int, threshold: int) -> int:
    require(type(z) is int and z >= 0 and type(threshold) is int, (z, threshold))
    if threshold < 0:
        return (z + 1) * (z - 2 * threshold) // 2
    if threshold <= z:
        return (z - threshold + 1) * (z - threshold) // 2
    return 0


@lru_cache(maxsize=None)
def threshold_row(age: int, z: int, threshold: int) -> dict:
    require(type(age) is int and age >= 0 and type(z) is int and z >= 0 and
            type(threshold) is int, (age, z, threshold))
    r = anchor(age)
    corrections = [threshold_H(x, threshold) for x in range(z + 1)]
    layers = [2 * r + 1 + x + z - corrections[x] for x in range(z + 1)]
    require(layers == [2 * r + 1 + z + min(x, threshold)
                       for x in range(z + 1)], (age, z, threshold, layers))
    eta = threshold_H(z, threshold)
    tau = 2 * r + 1 + z + min(z, threshold)
    require(tau == 2 * r + 2 * z + 1 - eta == layers[-1], (age, z, threshold))
    deviation = sum(corrections)
    require(deviation == closed_form_deviation(z, threshold), (z, threshold, deviation))
    curvature = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                 for x in range(1, z)]
    expected_curvature = [-1 if 1 <= threshold < z and x == threshold else 0
                          for x in range(1, z)]
    require(curvature == expected_curvature, (age, z, threshold, curvature))
    plateau = max(1, min(z + 1, z - threshold + 1))
    require(layers.count(layers[-1]) == plateau, (age, z, threshold, layers, plateau))
    result = {
        "H": corrections, "layers": layers, "eta": eta, "tau": tau,
        "layer_sum": sum(layers), "base_layer_sum": base_layer_sum(age, z),
        "sum_deviation": deviation, "curvature": curvature,
        "plateau_multiplicity": plateau,
    }
    require(result["layer_sum"] == result["base_layer_sum"] - deviation, result)
    if z:
        previous = threshold_row(age, z - 1, threshold)
        result["g"] = tau - previous["tau"]
        require(result["g"] == (2 if 1 <= z <= threshold else 1),
                (age, z, threshold, result["g"]))
        require(layers[:-1] == [value + 1 for value in previous["layers"]],
                (age, z, threshold, "T_i prefix"))
    return result


def uniform_row(age: int, z: int) -> dict:
    """The round-138 rule is exactly threshold f(a)=a."""
    row = threshold_row(age, z, age)
    previous = aat.uniform_row(age, z)
    for key in ("H", "layers", "eta", "tau", "layer_sum", "base_layer_sum",
                "sum_deviation", "curvature", "plateau_multiplicity"):
        require(row[key] == previous[key], (age, z, key))
    return row


def birth_layer(age: int, threshold: int) -> int:
    require(type(age) is int and age >= 0 and type(threshold) is int, (age, threshold))
    value = threshold_row(age, 0, threshold)["layers"][0]
    require(value == 2 * anchor(age) + 1 + min(0, threshold) and
            value <= 2 * anchor(age) + 1, (age, threshold, value))
    return value


def forced_age0_row(n: int) -> list[int]:
    """The row forced by f(0)=-2, stated without reading a target."""
    require(type(n) is int and n >= 4, n)
    layers = threshold_row(0, n - 4, -2)["layers"]
    require(layers == [n - 1] * (n - 3), (n, layers))
    return layers


def predicted_layers(n: int, thresholds: dict[int, int]) -> dict[int, list[int]]:
    require(type(n) is int and n >= 4 and type(thresholds) is dict and
            set(thresholds) == set(active_ages(n)), (n, thresholds))
    result = {}
    for age in active_ages(n):
        threshold = thresholds[age]
        require(type(threshold) is int, (age, threshold))
        z = cohort_length(n, age) - 1
        result[age] = threshold_row(age, z, threshold)["layers"]
    return result


def combined_counter(rows: dict[int, list[int]]) -> Counter[int]:
    return Counter(itertools.chain.from_iterable(rows.values()))


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def threshold_tables() -> tuple[tuple[str, Callable[[int], int]], ...]:
    return (
        ("uniform_f_equals_age", lambda age: age),
        ("constant_negative_two", lambda age: -2),
        ("constant_zero", lambda age: 0),
        ("constant_five", lambda age: 5),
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
                threshold = function(age)
                observed = i + j - threshold_H(x, threshold)
                expected = threshold_row(age, z, threshold)["layers"][x]
                require(observed == expected == threshold_layer(age, x, z, threshold),
                        (n, i, j, age, threshold, observed, expected))
                if name == "uniform_f_equals_age":
                    require(observed == uniform_row(age, z)["layers"][x] and
                            threshold_H(x, threshold) == aat.uniform_correction(i, j, age),
                            (n, i, j, age))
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
        "uniform_rule_identified_with_round138": True,
        "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    positions = evaluations = 0
    for n in range(4, DIRECT_MAX_ORDER + 1):
        for record in aors.overflow_records(n, direct=True):
            i, j, age = record["pair_i"], record["pair_j"], record["age"]
            r = anchor(age)
            x, z = i - r, j - r - 1
            for name, function in threshold_tables():
                threshold = function(age)
                observed = i + j - threshold_H(x, threshold)
                expected = threshold_row(age, z, threshold)["layers"][x]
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
    negative_curvature_rows = uniform_rows = forced_rows = 0
    examples = []
    wanted = {(0, 3, -2), (0, 3, 0), (2, 5, -2), (2, 5, 0),
              (2, 5, 2), (2, 5, 4), (2, 5, 8)}
    for age in range(MAX_AGE + 1):
        for z in range(MAX_Z + 1):
            for threshold in range(MIN_THRESHOLD, MAX_THRESHOLD + 1):
                row = threshold_row(age, z, threshold)
                naive_layers = [2 * anchor(age) + 1 + x + z - max(0, x - threshold)
                                for x in range(z + 1)]
                require(row["layers"] == naive_layers, (age, z, threshold))
                require(row["sum_deviation"] == sum(row["H"]), (age, z, threshold))
                if z == 0:
                    births += 1
                    require(birth_layer(age, threshold) == row["layers"][0] <=
                            2 * anchor(age) + 1, (age, threshold))
                if threshold == age:
                    uniform_rows += 1
                    require(uniform_row(age, z) == row, (age, z))
                if age == 0 and threshold == -2:
                    forced_rows += 1
                    require(row["layers"] == forced_age0_row(z + 4), (z, row))
                rows += 1
                positions += z + 1
                prefix_edges += z
                curvature_entries += len(row["curvature"])
                negative_curvature_rows += any(row["curvature"])
                key = (age, z, threshold)
                if key in wanted:
                    examples.append({"age": age, "z": z, "threshold": threshold,
                                     **{key: row[key] for key in
                                        ("H", "layers", "eta", "tau", "g", "layer_sum",
                                         "sum_deviation", "curvature", "plateau_multiplicity")
                                        if key in row}})
    require(len(examples) == len(wanted), examples)
    return {
        "ages": [0, MAX_AGE], "z_values": [0, MAX_Z],
        "thresholds": [MIN_THRESHOLD, MAX_THRESHOLD],
        "rows_checked": rows, "positions_checked": positions,
        "birth_rows_checked": births, "prefix_T_i_edges_checked": prefix_edges,
        "curvature_entries_checked": curvature_entries,
        "rows_with_one_negative_curvature_checked": negative_curvature_rows,
        "round138_uniform_rows_identified": uniform_rows,
        "forced_negative_two_age0_rows_checked": forced_rows,
        "examples": examples, "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build only target-free threshold-family certificates."""
    formula = formula_path_certificate()
    direct = direct_path_certificate()
    cohorts = cohort_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-diagonal-thresholds-round139-v1",
            "round": 139, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorem": False,
            "arbitrary_integer_threshold_cohorts_proved": True,
            "round138_uniform_rule_is_threshold_age": True,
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
            "threshold_table": "f is an arbitrary integer-valued function of age a",
            "H": "H_f=max(0,x-f(a))",
            "layers": "k_z(x)=2*r+1+z+min(x,f(a))",
            "eta_tau": "eta_z=max(0,z-f); tau_z=2*r+1+z+min(z,f)",
            "g": "g_z=2 exactly when 1<=z<=f, and g_z=1 otherwise",
            "sum": "S_z=S_z^0-D_z(f), with D_z(f)=sum_x max(0,x-f)",
            "negative_threshold_deviation": "D_z(f)=(z+1)(z-2f)/2 when f<0",
            "nonnegative_threshold_deviation": "D_z(f)=binomial(z-f+1,2) when 0<=f<=z, and 0 when f>z",
            "curvature": "the only possible nonzero second difference is c_f=-1 when 1<=f<z",
            "plateau_multiplicity": "max(1,min(z+1,z-f+1))",
            "transport": "T_i adds 1 to every old prefix layer and T_g adds g_z to the old tail",
            "birth_layer": "2*r+1+min(0,f)<=2*r+1",
            "forced_negative_two_age0": "if f(0)=-2, the order-n age-0 cohort is [n-1] repeated n-3 times",
            "uniform_special_case": "f(a)=a recovers H*=max(0,x-a) and every round-138 cohort formula",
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
            "round138_uniform_rows_identified": cohorts["round138_uniform_rows_identified"],
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_result_is_only_the_threshold_family_formulas": True,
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


def bounded_threshold_replay(residuals: dict[int, Counter[int]]) -> dict:
    """Finite corroboration only; the theorem quantifies over all integers."""
    rows = []
    for n in range(4, 7):
        ages = active_ages(n)
        matches = []
        for values in itertools.product(range(-4, 7), repeat=len(ages)):
            thresholds = dict(zip(ages, values))
            predicted = predicted_layers(n, thresholds)
            if combined_counter(predicted) == residuals[n]:
                matches.append({"thresholds": list(values),
                                "layers": {str(age): predicted[age] for age in ages}})
        expected_count = {4: 1, 5: 7, 6: 0}[n]
        require(len(matches) == expected_count, (n, len(matches)))
        rows.append({"order": n, "threshold_window": [-4, 6],
                     "threshold_tuples_checked": 11 ** len(ages),
                     "exact_matches_in_window": len(matches), "matches": matches})
    return {"orders": [4, 6], "rows": rows,
            "bounded_enumeration_is_not_the_general_obstruction_proof": True}


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Isolated residual audit; the core exclusion uses only orders four--six."""
    source, residuals = saved_residuals(target_path)
    require(residuals[4] == Counter({3: 1}) and
            residuals[5] == Counter({4: 2, 5: 1}) and
            residuals[6] == Counter({5: 3, 6: 2, 7: 1}), residuals)

    comparisons = []
    for n in range(4, AUDIT_REPLAY_MAX_ORDER + 1):
        thresholds = {age: age for age in active_ages(n)}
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

    # Closed proof for every integer threshold table, not a bounded search.
    order4_layer = birth_layer(0, -2)
    require(order4_layer == 3 and birth_layer(0, 0) == 5, (order4_layer,))
    age0_at5 = forced_age0_row(5)
    remainder5 = residuals[5] - Counter(age0_at5)
    require(age0_at5 == [4, 4] and remainder5 == Counter({5: 1}), (age0_at5, remainder5))
    require(birth_layer(1, 0) == 5 and
            all(birth_layer(1, threshold) == 5 for threshold in range(0, 8)) and
            all(birth_layer(1, threshold) < 5 for threshold in range(-8, 0)),
            "order-five threshold forcing")
    age0_at6 = forced_age0_row(6)
    remainder6 = residuals[6] - Counter(age0_at6)
    newborn_max6 = 2 * anchor(2) + 1
    require(age0_at6 == [5, 5, 5] and remainder6 == Counter({6: 2, 7: 1}) and
            newborn_max6 == 5 < min(remainder6), (age0_at6, remainder6, newborn_max6))
    bounded = bounded_threshold_replay(residuals)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-diagonal-threshold-residual-audit-round139-v1",
            "round": 139, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "core_threshold_obstruction_orders": [4, 6],
            "core_threshold_obstruction_uses_conditional_orders_7_to_9": False,
            "round138_uniform_rule_minimum_failure_order": 4,
            "all_nonnegative_threshold_rules_minimum_failure_order": 4,
            "all_integer_threshold_rules_cannot_match_through_order": 6,
            "orders4_and5_are_not_falsifications_of_the_whole_integer_threshold_class": True,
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
        "general_threshold_obstruction": {
            "threshold_class": "H_f=max(0,x-f(a)), f(a) arbitrary integers",
            "order4": {
                "only_active_age": 0, "base_birth_layer": 5, "saved_layer": 3,
                "equation": "5+min(0,f(0))=3", "forced_f0": -2,
                "round138_f0": 0, "round138_predicted_layer": 5,
                "all_nonnegative_f0_predict_layer": 5,
            },
            "order5_after_order4_forcing": {
                "forced_age0_layers": age0_at5,
                "remaining_saved_residual": integer_items(remainder5),
                "newborn_age": 1, "newborn_layer": "5+min(0,f(1))",
                "forced_condition": "f(1)>=0",
                "no_condition_on_ages_not_yet_active": True,
            },
            "order6_after_previous_forcing": {
                "forced_age0_layers": age0_at6,
                "remaining_saved_residual": integer_items(remainder6),
                "newborn_age": 2, "newborn_layer_upper_bound": newborn_max6,
                "remaining_minimum_layer": min(remainder6),
                "contradiction": "the newborn age-2 point has layer<=5, but every remaining saved layer is >=6",
                "age1_choice_cannot_repair_the_contradiction": True,
            },
            "minimum_failure_order_after_matching_orders4_and5": 6,
            "general_proof_uses_no_threshold_bound": True,
            "general_proof_uses_no_conditional_saved_target_orders": True,
        },
        "bounded_threshold_replay": bounded,
        "order10_missing_from_saved_targets": True,
        "uniform_rule_is_not_target_compatible": True,
        "threshold_class_is_not_a_natural_area_partner": True,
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
            "integer_threshold_class_failure_order": 6,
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
