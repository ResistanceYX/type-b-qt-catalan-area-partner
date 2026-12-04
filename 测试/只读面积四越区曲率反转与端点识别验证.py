#!/usr/bin/env python3
"""Independent standard-library replay for round 135; read-only and target-free."""
from __future__ import annotations

import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "行运动" / "面积四越区曲率反转与端点识别.json"
OLD = {0: (2,) * 6, 1: (3,) * 5, 2: (5, 6, 5, 2), 3: (7, 7)}
RESIDUAL = Counter({2: 9, 3: 6, 5: 3, 6: 1, 7: 3})


class ReplayError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ReplayError(message)


def seconds(values):
    return [values[x + 1] - 2 * values[x] + values[x - 1]
            for x in range(1, len(values) - 1)]


def multi(layers):
    return tuple(sorted(Counter(layers).items()))


def candidate(old, layers):
    old = tuple(old)
    layers = tuple(layers)
    require(len(layers) == len(old) + 1, (old, layers))
    beta = layers[0] - old[0]
    rho = None if len(old) == 1 else beta - (layers[1] - old[1])
    if len(old) >= 2:
        prefix = tuple(old[x] + beta - x * rho for x in range(len(old)))
        require(layers[:-1] == prefix and seconds(layers)[:-1] == seconds(old),
                (old, layers, beta, rho))
    return {"layers": layers, "beta": beta, "rho": rho, "tail": layers[-1],
            "new_curvature": seconds(layers)[-1] if len(old) >= 2 else None,
            "newborn": False}


def shear(old, beta, rho, tail):
    if len(old) == 1:
        require(rho is None, rho)
        layers = (old[0] + beta, tail)
    else:
        layers = tuple(old[x] + beta - x * rho for x in range(len(old))) + (tail,)
    return candidate(old, layers)


def baby(layer):
    return {"layers": (layer,), "beta": None, "rho": None, "tail": layer,
            "new_curvature": None, "newborn": True}


def rich_key(old, value):
    layers = value["layers"]
    require(candidate(old, layers)["beta"] == value["beta"], "candidate validation")
    return multi(layers), tuple(seconds(layers))


def oriented_key(old, value):
    layers = value["layers"]
    rebuilt = candidate(old, layers)
    require(all(rebuilt[key] == value[key]
                for key in ("beta", "rho", "tail", "new_curvature")), value)
    return value["new_curvature"], sum(layers), layers[-1]


def reverse(old, value):
    layers = value["layers"]
    curvature = seconds(layers)
    require(curvature == curvature[::-1], (old, layers, curvature))
    other = candidate(old, tuple(reversed(layers)))
    require(rich_key(old, other) == rich_key(old, value), "reversal data")
    if layers[0] == layers[-1]:
        require(other["layers"] == layers, ("fixed point", layers))
    else:
        require(other["layers"] != layers and other["tail"] != value["tail"],
                "nontrivial reversal")
    return other


def recover(old, new_curvature, layer_sum, tail):
    old = tuple(old)
    m = len(old)
    if m == 1:
        require(new_curvature is None, new_curvature)
        curvature = []
    else:
        curvature = seconds(old) + [new_curvature]
    particular = [0] * (m + 1)
    particular[m] = tail
    particular[m - 1] = 0
    for x in range(m - 2, -1, -1):
        particular[x] = curvature[x] - particular[x + 2] + 2 * particular[x + 1]
    denominator = m * (m + 1) // 2
    numerator = sum(particular) - layer_sum
    require(numerator % denominator == 0, (old, new_curvature, layer_sum, tail))
    slope = numerator // denominator
    layers = tuple(particular[x] + slope * (x - m) for x in range(m + 1))
    require(seconds(layers) == curvature and sum(layers) == layer_sum and
            layers[-1] == tail, (old, layers))
    return candidate(old, layers)


def algebra_certificate():
    recoveries = reversals = automatic = fixed = 0
    rows = {}
    for m in range(1, 6):
        local_recoveries = local_reversals = 0
        for old in itertools.product((-1, 0, 1), repeat=m):
            if m == 1:
                parameters = ((b, None, t) for b in range(-2, 3) for t in range(-2, 3))
            else:
                parameters = ((b, r, t) for b in range(-2, 3)
                              for r in range(-2, 3) for t in range(-2, 3))
            for beta, rho, tail in parameters:
                value = shear(old, beta, rho, tail)
                rebuilt = recover(old, *oriented_key(old, value))
                require(rebuilt == value, (old, value, rebuilt))
                recoveries += 1
                local_recoveries += 1
                layers = value["layers"]
                curvature = seconds(layers)
                if curvature == curvature[::-1]:
                    if layers[0] == layers[-1]:
                        fixed += 1
                    else:
                        other = reverse(old, value)
                        require(reverse(old, other)["layers"] == layers, "involution")
                        reversals += 1
                        local_reversals += 1
                        if m <= 2:
                            automatic += 1
                elif m <= 2:
                    raise ReplayError((old, layers))
        rows[str(m)] = {"recoveries": local_recoveries,
                        "nontrivial_reversals": local_reversals}
    require(recoveries == 45075, recoveries)
    return {
        "scope": "old lengths 1..5; old values in {-1,0,1}; beta,rho,tail in [-2,2]",
        "bounds_belong_only_to_this_finite_cross_check": True,
        "oriented_recoveries": recoveries,
        "nontrivial_reversals": reversals,
        "automatic_length1_or_length2_reversals": automatic,
        "equal_endpoint_palindromic_curvature_fixed_points": fixed,
        "by_old_length": rows,
        "saved_target_read": False,
    }


def options(old, residual):
    support = sorted(residual)
    result = []
    if len(old) == 1:
        triples = ((p, None, t) for p in support for t in support)
    else:
        triples = ((p, q, t) for p in support for q in support for t in support)
    for p, q, t in triples:
        beta = p - old[0]
        rho = None if len(old) == 1 else beta - (q - old[1])
        value = shear(old, beta, rho, t)
        counts = Counter(value["layers"])
        if all(counts[layer] <= residual[layer] for layer in counts):
            result.append(value)
    return result


def solve(options_by_age, residual):
    ages = sorted(options_by_age)
    solutions = []

    def visit(index, remaining, chosen):
        if index == len(ages):
            if not remaining:
                solutions.append(tuple(chosen))
            return
        for value in options_by_age[ages[index]]:
            counts = Counter(value["layers"])
            if all(counts[layer] <= remaining[layer] for layer in counts):
                following = remaining.copy()
                following.subtract(counts)
                for layer in list(following):
                    if not following[layer]:
                        del following[layer]
                visit(index + 1, following, chosen + [value])

    visit(0, residual.copy(), [])
    return solutions


def solution_rich(solution):
    rows = [rich_key(OLD[age], solution[age]) for age in range(4)]
    rows.append((multi(solution[4]["layers"]), ()))
    return tuple(rows)


def solution_oriented(solution):
    rows = [oriented_key(OLD[age], solution[age]) for age in range(4)]
    rows.append((None, solution[4]["layers"][0], solution[4]["tail"]))
    return tuple(rows)


def solution_key(solution):
    return tuple(value["layers"] for value in solution)


def plain(value):
    return {"layers": list(value["layers"]), "beta": value["beta"],
            "rho": value["rho"], "tail": value["tail"],
            "new_curvature": value["new_curvature"], "newborn": value["newborn"],
            "multiplicities": [list(item) for item in multi(value["layers"])]}


def synthetic_certificate():
    option_rows = {age: options(OLD[age], RESIDUAL) for age in range(4)}
    option_rows[4] = [baby(layer) for layer in sorted(RESIDUAL)]
    require({age: len(option_rows[age]) for age in range(5)} ==
            {0: 9, 1: 10, 2: 18, 3: 112, 4: 5}, "options")
    solutions = solve(option_rows, RESIDUAL)
    require(len(solutions) == 2170, len(solutions))
    keys = {solution_key(solution) for solution in solutions}
    parameters = {0: (0, 0, 2), 1: (0, 0, 2),
                  2: (-3, -2, 3), 3: (-2, -2, 7)}
    left_list = [shear(OLD[age], *parameters[age]) for age in range(4)] + [baby(7)]
    left = tuple(left_list)
    right_list = list(left_list)
    right_list[3] = reverse(OLD[3], left_list[3])
    right = tuple(right_list)
    expected_left = ((2,) * 7, (3, 3, 3, 3, 3, 2), (2, 5, 6, 5, 3), (5, 7, 7), (7,))
    expected_right = expected_left[:3] + ((7, 7, 5), (7,))
    require(solution_key(left) == expected_left and solution_key(right) == expected_right,
            "pair layers")
    require(solution_key(left) in keys and solution_key(right) in keys, "pair membership")
    require(solution_rich(left) == solution_rich(right) and
            solution_oriented(left) != solution_oriented(right), "pair certificates")

    groups = defaultdict(list)
    oriented = set()
    repaired = set()
    for solution in solutions:
        groups[solution_rich(solution)].append(solution)
        oriented.add(solution_oriented(solution))
        repaired.add(tuple([(*rich_key(OLD[age], solution[age]), solution[age]["tail"])
                            for age in range(4)] +
                           [(multi(solution[4]["layers"]), (), solution[4]["tail"])]))
    histogram = Counter(map(len, groups.values()))
    require(histogram == {1: 420, 2: 875}, histogram)
    require(len(groups) == 1295 and len(oriented) == len(repaired) == 2170, "class totals")
    reversal_ages = Counter()
    for group in groups.values():
        if len(group) == 1:
            continue
        first, second = group
        different = [age for age in range(5)
                     if first[age]["layers"] != second[age]["layers"]]
        require(len(different) == 1, different)
        age = different[0]
        require(first[age]["layers"] == tuple(reversed(second[age]["layers"])) and
                rich_key(OLD[age], first[age]) == rich_key(OLD[age], second[age]), group)
        reversal_ages[age] += 1
    require(reversal_ages == {3: 875}, reversal_ages)
    return {
        "old_order": 9, "new_order": 10, "newborn_age": 4,
        "old_layers": {str(age): list(OLD[age]) for age in range(4)},
        "residual": [list(item) for item in sorted(RESIDUAL.items())],
        "candidate_counts": {str(age): len(option_rows[age]) for age in range(5)},
        "exact_completions": 2170,
        "curvature_multiset_equivalence_classes": len(groups),
        "curvature_multiset_class_size_histogram": {str(key): histogram[key]
                                                     for key in sorted(histogram)},
        "all_875_doubletons_are_one_cohort_reversals": True,
        "doubleton_reversed_age_census": {"3": 875},
        "curvature_multiset_tail_keys": len(repaired),
        "oriented_curvature_sum_tail_keys": len(oriented),
        "every_oriented_key_is_unique": True,
        "explicit_reversal_pair": {
            "left": [plain(value) for value in left],
            "right": [plain(value) for value in right],
            "reversed_age": 3, "old_length": 2,
            "same_total_residual": True, "same_age_tagged_multisets": True,
            "same_all_second_differences": True, "same_new_birth_curvatures": True,
            "same_newborn_layer": True,
            "left_oriented_curvature_sum_tail": [list(row) for row in solution_oriented(left)],
            "right_oriented_curvature_sum_tail": [list(row) for row in solution_oriented(right)],
            "only_oriented_change": "age 3 tail changes from 7 to 5",
        },
        "saved_target_read": False,
        "actual_target_values_claimed": False,
    }


def build_analysis():
    algebra = algebra_certificate()
    synthetic = synthetic_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-curvature-reversal-oriented-recovery-round135-v1",
            "round": 135, "date": "2026-12-04", "target_file_read": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorems": False,
            "finite_cross_check_bounds_are_not_theorem_bounds": True,
            "arbitrary_order_reversal_involution_proved": True,
            "arbitrary_order_oriented_recovery_proved": True,
            "saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "reversal_condition": "the full new second-difference vector is palindromic",
            "reversal_map": "L=(l_0,...,l_m) maps to reverse(L)=(l_m,...,l_0)",
            "preserved_data": ["new layer multiset", "all second differences",
                               "all frozen old curvatures", "new birth curvature",
                               "global residual", "every age-tagged layer multiset"],
            "nontrivial_iff_endpoints_differ_under_the_palindromic_condition": True,
            "old_length1_condition_is_automatic": True,
            "old_length2_condition_is_automatic": True,
            "reversed_beta": "beta'=l_m-k_0",
            "reversed_rho_for_old_length_at_least2": "rho'=l_m-l_(m-1)-k_0+k_1",
            "reversed_tail": "tail'=l_0",
            "oriented_certificate_for_old_cohort": "(new_curvature, sum(L), tail=L_m)",
            "oriented_certificate_for_newborn_singleton": "layer=sum=tail",
            "oriented_recovery_particular": "P[m]=tail, P[m-1]=0, P[x]=d[x]-P[x+2]+2P[x+1]",
            "oriented_recovery_sum": "L[x]=P[x]+v(x-m), v=(sum(P)-sum(L))/(m(m+1)/2)",
            "oriented_recovery_requires_no_enumeration_or_coefficient_bound": True,
            "actual_path_geometric_source_of_tail_not_constructed": True,
        },
        "finite_algebra_cross_check": algebra,
        "target_free_order10_example": synthetic,
        "summary": {
            "oriented_recoveries_checked": algebra["oriented_recoveries"],
            "finite_nontrivial_reversals_checked": algebra["nontrivial_reversals"],
            "synthetic_exact_completions": synthetic["exact_completions"],
            "curvature_multiset_classes": synthetic["curvature_multiset_equivalence_classes"],
            "curvature_multiset_singleton_classes": 420,
            "curvature_multiset_reversal_doubletons": 875,
            "oriented_keys": synthetic["oriented_curvature_sum_tail_keys"],
            "saved_target_read": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": ["reversal involution and its hypotheses",
                                        "oriented uniqueness and constructive recovery"],
            "finite_results_only": [45075, 2170, 1295, 420, 875],
            "no_order10_saved_target_residual_used_or_constructed": True,
            "no_actual_target_newborn_layer_or_curvature_identified": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


def verify(path=WITNESS):
    path = Path(path)
    raw_bytes = path.read_bytes()
    raw = json.loads(raw_bytes)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field-level reconstruction mismatch")
    encoded = (json.dumps(rebuilt, ensure_ascii=False, sort_keys=True,
                          separators=(",", ":")) + "\n").encode("utf-8")
    require(raw_bytes == encoded, "byte-level reconstruction mismatch")
    return {"bytes": len(encoded), "sha256": hashlib.sha256(encoded).hexdigest(),
            **rebuilt["summary"]}


if __name__ == "__main__":
    print(json.dumps(verify(), ensure_ascii=False, indent=2))
