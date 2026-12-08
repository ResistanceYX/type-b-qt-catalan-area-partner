#!/usr/bin/env python3
"""Round 135: curvature-preserving reversal and oriented cohort recovery.

For an old cohort, reversing a new layer sequence preserves its multiset and
all second differences exactly when the second-difference vector is
palindromic.  If the endpoints differ, this gives two distinct frozen-
curvature extensions with the same residual contribution.  The ambiguity is
repaired constructively by the oriented datum (new curvature, layer sum,
tail): these three scalars uniquely recover the new sequence without a
coefficient bound.  A target-free order-ten example exhaustively checks the
resulting equivalence classes.  No saved target is read.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path

from typeb.rowmotion import area_four_overflow_joint_cohort_extension as ajce
from typeb.rowmotion import area_four_overflow_newborn_support_extension as ans

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区曲率反转与端点识别.json"
Table = dict[str, tuple[int, ...]]
Completion = dict[int, Table]
Candidate = dict[str, object]


class VerificationError(ValueError):
    """A reversal, oriented recovery, finite census or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def candidate_from_layers(old_layers: list[int] | tuple[int, ...],
                          new_layers: list[int] | tuple[int, ...]) -> Candidate:
    candidate = ajce.extension_from_layers(old_layers, new_layers)
    candidate["newborn"] = False
    return candidate


def validate_old_candidate(old_layers: list[int] | tuple[int, ...],
                           candidate: Candidate) -> tuple[int, ...]:
    old = ajce.validate_layers(old_layers)
    require(type(candidate) is dict and candidate.get("newborn") is False,
            (old, candidate))
    layers = candidate.get("layers")
    require(type(layers) is tuple and len(layers) == len(old) + 1 and
            all(type(value) is int for value in layers), (old, candidate))
    rebuilt = candidate_from_layers(old, layers)
    for key in ("beta", "rho", "tail", "new_curvature"):
        require(candidate.get(key) == rebuilt[key], (key, old, candidate, rebuilt))
    return layers


def multiset_key(layers: list[int] | tuple[int, ...]) -> tuple[tuple[int, int], ...]:
    return tuple(sorted(Counter(layers).items()))


def curvature_multiset_key(old_layers: list[int] | tuple[int, ...],
                           candidate: Candidate) -> tuple:
    layers = validate_old_candidate(old_layers, candidate)
    return (multiset_key(layers), tuple(ajce.second_differences(layers)))


def curvature_multiset_tail_key(old_layers: list[int] | tuple[int, ...],
                                candidate: Candidate) -> tuple:
    return (*curvature_multiset_key(old_layers, candidate), candidate["tail"])


def oriented_key(old_layers: list[int] | tuple[int, ...],
                 candidate: Candidate) -> tuple[int | None, int, int]:
    """The complete oriented certificate: new curvature, sum and tail."""
    layers = validate_old_candidate(old_layers, candidate)
    return candidate["new_curvature"], sum(layers), layers[-1]


def reversed_candidate(old_layers: list[int] | tuple[int, ...],
                       candidate: Candidate) -> Candidate:
    """Reverse one palindromic-curvature extension, preserving all its data."""
    old = ajce.validate_layers(old_layers)
    layers = validate_old_candidate(old, candidate)
    seconds = ajce.second_differences(layers)
    require(seconds == seconds[::-1], ("non-palindromic curvature", old, layers, seconds))
    result = candidate_from_layers(old, tuple(reversed(layers)))
    require(multiset_key(result["layers"]) == multiset_key(layers), "multiset changed")
    require(ajce.second_differences(result["layers"]) == seconds, "curvature changed")
    require(curvature_multiset_key(old, result) ==
            curvature_multiset_key(old, candidate), "unoriented key changed")
    if layers[0] == layers[-1]:
        require(result["layers"] == layers,
                ("equal endpoints with palindromic curvature force a palindrome", layers))
    else:
        require(result["layers"] != layers and result["tail"] != candidate["tail"],
                ("nontrivial reversal", layers, result))
        require(oriented_key(old, result) != oriented_key(old, candidate),
                "oriented key did not repair reversal")
    return result


def recover_candidate(old_layers: list[int] | tuple[int, ...],
                      new_curvature: int | None, layer_sum: int,
                      tail: int) -> Candidate:
    """Recover L uniquely from (new curvature, sum(L), tail), with no bounds.

    Let m be the old length and d the full new second-difference vector.
    A particular P with the same d and tail is built backwards with P[m-1]=0.
    Every other such sequence is P[x]+v*(x-m).  Its sum differs from sum(P)
    by -v*m*(m+1)/2, so the prescribed sum determines the integer v.
    """
    old = ajce.validate_layers(old_layers)
    m = len(old)
    require(type(layer_sum) is int and type(tail) is int, (layer_sum, tail))
    if m == 1:
        require(new_curvature is None, ("a two-point extension has no curvature", new_curvature))
        seconds: list[int] = []
    else:
        require(type(new_curvature) is int, (m, new_curvature))
        seconds = ajce.second_differences(old) + [new_curvature]
    require(len(seconds) == m - 1, (m, seconds))
    particular = [0] * (m + 1)
    particular[m] = tail
    particular[m - 1] = 0
    for x in range(m - 2, -1, -1):
        particular[x] = seconds[x] - particular[x + 2] + 2 * particular[x + 1]
    denominator = m * (m + 1) // 2
    numerator = sum(particular) - layer_sum
    require(numerator % denominator == 0,
            ("oriented data are not integral", old, new_curvature, layer_sum, tail,
             particular, numerator, denominator))
    slope = numerator // denominator
    layers = tuple(particular[x] + slope * (x - m) for x in range(m + 1))
    require(ajce.second_differences(layers) == seconds and
            sum(layers) == layer_sum and layers[-1] == tail,
            ("recovery identities", old, new_curvature, layer_sum, tail, layers))
    result = candidate_from_layers(old, layers)
    require(oriented_key(old, result) == (new_curvature, layer_sum, tail),
            "oriented key round trip failed")
    return result


def solution_curvature_multiset_key(previous: Completion,
                                    solution: tuple[Candidate, ...]) -> tuple:
    rows = []
    for age in sorted(previous):
        rows.append(curvature_multiset_key(
            ajce.layers_at(age, len(previous[age]["A"]) - 1, previous[age]), solution[age]))
    newborn = len(solution) - 1
    require(solution[newborn].get("newborn") is True and
            len(solution[newborn]["layers"]) == 1, solution[newborn])
    rows.append((multiset_key(solution[newborn]["layers"]), ()))
    return tuple(rows)


def solution_oriented_key(previous: Completion,
                          solution: tuple[Candidate, ...]) -> tuple:
    rows = []
    for age in sorted(previous):
        old = ajce.layers_at(age, len(previous[age]["A"]) - 1, previous[age])
        rows.append(oriented_key(old, solution[age]))
    newborn = solution[len(previous)]
    require(newborn.get("newborn") is True and len(newborn["layers"]) == 1, newborn)
    rows.append((None, newborn["layers"][0], newborn["tail"]))
    return tuple(rows)


def finite_algebra_certificate() -> dict:
    """Finite cross-check only; the arbitrary-order proof is the algebra above."""
    recoveries = reversals = automatic_low_length = equal_endpoint_palindromes = 0
    by_old_length = {}
    for m in range(1, 6):
        local_recoveries = local_reversals = 0
        for old in itertools.product((-1, 0, 1), repeat=m):
            parameters = ((beta, None, tail)
                          for beta in range(-2, 3) for tail in range(-2, 3)) if m == 1 else (
                (beta, rho, tail) for beta in range(-2, 3)
                for rho in range(-2, 3) for tail in range(-2, 3))
            for beta, rho, tail in parameters:
                raw = ajce.shear_birth_extension(old, beta, rho, tail)
                candidate = {**raw, "newborn": False}
                layers = candidate["layers"]
                rebuilt = recover_candidate(old, *oriented_key(old, candidate))
                require(rebuilt["layers"] == layers and
                        all(rebuilt[key] == candidate[key]
                            for key in ("beta", "rho", "tail", "new_curvature")),
                        (old, candidate, rebuilt))
                recoveries += 1
                local_recoveries += 1
                seconds = ajce.second_differences(layers)
                if seconds == seconds[::-1]:
                    if layers[0] == layers[-1]:
                        equal_endpoint_palindromes += 1
                    else:
                        other = reversed_candidate(old, candidate)
                        require(reversed_candidate(old, other)["layers"] == layers,
                                "reversal is not an involution")
                        reversals += 1
                        local_reversals += 1
                        if m <= 2:
                            automatic_low_length += 1
                elif m <= 2:
                    raise VerificationError(("low-length curvature must be palindromic", old, layers))
        by_old_length[str(m)] = {"recoveries": local_recoveries,
                                 "nontrivial_reversals": local_reversals}
    require(recoveries == 45075, recoveries)
    require(automatic_low_length ==
            by_old_length["1"]["nontrivial_reversals"] +
            by_old_length["2"]["nontrivial_reversals"], automatic_low_length)
    return {
        "scope": "old lengths 1..5; old values in {-1,0,1}; beta,rho,tail in [-2,2]",
        "bounds_belong_only_to_this_finite_cross_check": True,
        "oriented_recoveries": recoveries,
        "nontrivial_reversals": reversals,
        "automatic_length1_or_length2_reversals": automatic_low_length,
        "equal_endpoint_palindromic_curvature_fixed_points": equal_endpoint_palindromes,
        "by_old_length": by_old_length,
        "saved_target_read": False,
    }


def synthetic_problem() -> tuple[Completion, Counter[int], dict[int, list[int]]]:
    previous = ans.completion_from_signatures(ans.synthetic_signatures())
    ans.validate_completion(9, previous)
    old_layers = {age: ajce.layers_at(age, len(previous[age]["A"]) - 1, previous[age])
                  for age, previous_table in previous.items()}
    require(old_layers == {0: [2] * 6, 1: [3] * 5,
                           2: [5, 6, 5, 2], 3: [7, 7]}, old_layers)
    designated = []
    for age in range(4):
        raw = ajce.shear_birth_extension(old_layers[age], 0, 0,
                                         {0: 2, 1: 3, 2: 5, 3: 7}[age])
        designated.append({**raw, "newborn": False})
    designated.append(ans.singleton_candidate(2))
    residual = Counter(value for candidate in designated for value in candidate["layers"])
    require(residual == Counter({2: 9, 3: 6, 5: 3, 6: 1, 7: 3}), residual)
    return previous, residual, old_layers


def plain_candidate(candidate: Candidate) -> dict:
    return {"layers": list(candidate["layers"]), "beta": candidate["beta"],
            "rho": candidate["rho"], "tail": candidate["tail"],
            "new_curvature": candidate["new_curvature"],
            "newborn": candidate["newborn"],
            "multiplicities": [list(item) for item in multiset_key(candidate["layers"])]}


def synthetic_reversal_certificate() -> dict:
    previous, residual, old_layers = synthetic_problem()
    options = ans.options_at_next_order(9, previous, residual)
    require({age: len(values) for age, values in options.items()} ==
            {0: 9, 1: 10, 2: 18, 3: 112, 4: 5}, "candidate counts")
    solutions = ans.enumerate_extensions(options, residual)
    require(len(solutions) == 2170, len(solutions))
    solution_set = {ans.solution_key(solution) for solution in solutions}

    parameters = {0: (0, 0, 2), 1: (0, 0, 2),
                  2: (-3, -2, 3), 3: (-2, -2, 7)}
    left_list = []
    for age in range(4):
        raw = ajce.shear_birth_extension(old_layers[age], *parameters[age])
        left_list.append({**raw, "newborn": False})
    left_list.append(ans.singleton_candidate(7))
    left = tuple(left_list)
    right_list = list(left_list)
    right_list[3] = reversed_candidate(old_layers[3], left_list[3])
    right = tuple(right_list)
    expected_left = ((2,) * 7, (3, 3, 3, 3, 3, 2), (2, 5, 6, 5, 3),
                     (5, 7, 7), (7,))
    expected_right = expected_left[:3] + ((7, 7, 5), (7,))
    require(ans.solution_key(left) == expected_left and
            ans.solution_key(right) == expected_right, "explicit pair layers")
    require(ans.solution_key(left) in solution_set and
            ans.solution_key(right) in solution_set and left != right, "pair membership")
    require(Counter(value for candidate in left for value in candidate["layers"]) == residual and
            Counter(value for candidate in right for value in candidate["layers"]) == residual,
            "pair residual")
    require(solution_curvature_multiset_key(previous, left) ==
            solution_curvature_multiset_key(previous, right), "pair unoriented collision")
    require(solution_oriented_key(previous, left) !=
            solution_oriented_key(previous, right), "pair oriented collision")

    groups: dict[tuple, list[tuple[Candidate, ...]]] = defaultdict(list)
    oriented_keys = set()
    repaired_keys = set()
    for solution in solutions:
        groups[solution_curvature_multiset_key(previous, solution)].append(solution)
        oriented_keys.add(solution_oriented_key(previous, solution))
        repaired = []
        for age in range(4):
            repaired.append(curvature_multiset_tail_key(old_layers[age], solution[age]))
        repaired.append((multiset_key(solution[4]["layers"]), (), solution[4]["tail"]))
        repaired_keys.add(tuple(repaired))
    histogram = Counter(len(group) for group in groups.values())
    require(histogram == {1: 420, 2: 875}, histogram)
    require(len(groups) == 1295 and len(oriented_keys) == len(repaired_keys) == 2170,
            (len(groups), len(oriented_keys), len(repaired_keys)))
    reversal_ages = Counter()
    for group in groups.values():
        if len(group) == 1:
            continue
        require(len(group) == 2, "class larger than two")
        first, second = group
        different = [age for age in range(5)
                     if first[age]["layers"] != second[age]["layers"]]
        require(len(different) == 1, different)
        age = different[0]
        require(first[age]["layers"] == tuple(reversed(second[age]["layers"])) and
                curvature_multiset_key(old_layers[age], first[age]) ==
                curvature_multiset_key(old_layers[age], second[age]),
                ("non-reversal doubleton", first, second))
        reversal_ages[age] += 1
    require(reversal_ages == {3: 875}, reversal_ages)

    def oriented_rows(solution: tuple[Candidate, ...]) -> list[list[int | None]]:
        return [list(values) for values in solution_oriented_key(previous, solution)]

    return {
        "old_order": 9, "new_order": 10, "newborn_age": 4,
        "old_layers": {str(age): list(layers) for age, layers in old_layers.items()},
        "residual": [list(item) for item in sorted(residual.items())],
        "candidate_counts": {str(age): len(options[age]) for age in range(5)},
        "exact_completions": len(solutions),
        "curvature_multiset_equivalence_classes": len(groups),
        "curvature_multiset_class_size_histogram": {str(key): histogram[key]
                                                     for key in sorted(histogram)},
        "all_875_doubletons_are_one_cohort_reversals": True,
        "doubleton_reversed_age_census": {str(age): reversal_ages[age]
                                           for age in sorted(reversal_ages)},
        "curvature_multiset_tail_keys": len(repaired_keys),
        "oriented_curvature_sum_tail_keys": len(oriented_keys),
        "every_oriented_key_is_unique": True,
        "explicit_reversal_pair": {
            "left": [plain_candidate(candidate) for candidate in left],
            "right": [plain_candidate(candidate) for candidate in right],
            "reversed_age": 3, "old_length": 2,
            "same_total_residual": True, "same_age_tagged_multisets": True,
            "same_all_second_differences": True, "same_new_birth_curvatures": True,
            "same_newborn_layer": True,
            "left_oriented_curvature_sum_tail": oriented_rows(left),
            "right_oriented_curvature_sum_tail": oriented_rows(right),
            "only_oriented_change": "age 3 tail changes from 7 to 5",
        },
        "saved_target_read": False,
        "actual_target_values_claimed": False,
    }


def build_analysis() -> dict:
    algebra = finite_algebra_certificate()
    synthetic = synthetic_reversal_certificate()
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
