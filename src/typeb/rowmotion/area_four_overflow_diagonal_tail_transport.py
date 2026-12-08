#!/usr/bin/env python3
"""Round 136: diagonal tail transport and oriented orbit recovery.

At fixed age, every old cohort point moves by T_i into the new prefix, while
its old diagonal tail moves by T_g into the unique new tail.  A possible
newborn singleton accounts for the only other new position.  Thus the tail is
the layer on the diagonal boundary, not an unlocated algebraic coordinate.
Its diagonal transport increment g=L_m-K_(m-1) replaces the tail in round
135's oriented certificate and distinguishes every nontrivial palindromic
reversal.  This supplies path coordinates, not a natural numerical rule for H.
The main construction is target-free and reads no saved target.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_curvature_reversal as acr
from typeb.rowmotion import area_four_overflow_joint_cohort_extension as ajce
from typeb.rowmotion import area_four_overflow_newborn_support_extension as ans
from typeb.rowmotion import area_four_overflow_vertical_curvature as aov
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区对角尾输运.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
Table = dict[str, tuple[int, ...]]
Candidate = dict[str, object]


class VerificationError(ValueError):
    """A diagonal-transport, recovery, path, census or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def diagonal_increment(old_layers: list[int] | tuple[int, ...],
                       candidate: Candidate) -> int:
    """The T_g layer increment from the old diagonal tail to the new tail."""
    old = ajce.validate_layers(old_layers)
    layers = acr.validate_old_candidate(old, candidate)
    return layers[-1] - old[-1]


def diagonal_key(old_layers: list[int] | tuple[int, ...],
                 candidate: Candidate) -> tuple[int | None, int, int]:
    """The orbit-oriented certificate: new curvature, sum, diagonal increment."""
    old = ajce.validate_layers(old_layers)
    layers = acr.validate_old_candidate(old, candidate)
    return candidate["new_curvature"], sum(layers), diagonal_increment(old, candidate)


def recover_from_diagonal(old_layers: list[int] | tuple[int, ...],
                          new_curvature: int | None, layer_sum: int,
                          increment: int) -> Candidate:
    """Recover without enumeration by converting g to the diagonal tail value."""
    old = ajce.validate_layers(old_layers)
    require(type(increment) is int, increment)
    return acr.recover_candidate(old, new_curvature, layer_sum, old[-1] + increment)


def reversed_diagonal_keys(old_layers: list[int] | tuple[int, ...],
                           candidate: Candidate) -> dict:
    """Check the exact reversal formula g(reverse(L))-g(L)=l_0-l_m."""
    old = ajce.validate_layers(old_layers)
    layers = acr.validate_old_candidate(old, candidate)
    other = acr.reversed_candidate(old, candidate)
    first = diagonal_key(old, candidate)
    second = diagonal_key(old, other)
    require(second[2] - first[2] == layers[0] - layers[-1],
            (old, candidate, other, first, second))
    require((first == second) == (layers == other["layers"]),
            (old, candidate, other, first, second))
    return {"original": first, "reversed": second,
            "increment_difference": second[2] - first[2],
            "keys_differ_exactly_when_reversal_is_nontrivial": True}


def transition_coordinates(n: int, age: int) -> dict:
    """The complete T_i-prefix and T_g-tail decomposition of one transition."""
    ajce.validate_order(n)
    aov.validate_age(age)
    require(age in ans.active_ages(n) and age in ans.active_ages(n + 1), (n, age))
    m = aov.cohort_length(n, age)
    require(m >= 1 and aov.cohort_length(n + 1, age) == m + 1, (n, age, m))
    r = aov.anchor(age)
    old_j = n - age - 1
    new_j = n + 1 - age - 1
    old = aov.cohort_coordinates(n, age)
    new = aov.cohort_coordinates(n + 1, age)
    require(old == [(r + x, old_j) for x in range(m)] and
            new == [(r + x, new_j) for x in range(m + 1)], (n, age, old, new))
    prefix_edges = []
    for x in range(m):
        moved = aov.translation_coordinates("i", n, r + x, old_j)
        require(moved["end_n_i_j"] == [n + 1, r + x, new_j] and
                new[x] == (r + x, new_j), (n, age, x, moved))
        prefix_edges.append(((n, r + x, old_j), (n + 1, r + x, new_j)))
    moved = aov.translation_coordinates("gap", n, r + m - 1, old_j)
    require(moved["end_n_i_j"] == [n + 1, r + m, new_j] and
            new[-1] == (r + m, new_j), (n, age, moved))
    tail_edge = ((n, r + m - 1, old_j), (n + 1, r + m, new_j))
    return {
        "n": n, "next_n": n + 1, "age": age, "old_length": m,
        "old_coordinates": old, "new_coordinates": new,
        "prefix_edges": prefix_edges, "tail_edge": tail_edge,
        "old_tail": [n, r + m - 1, old_j],
        "new_penultimate_by_T_i": [n + 1, r + m - 1, new_j],
        "new_tail_by_T_g": [n + 1, r + m, new_j],
    }


def newborn_coordinate(n: int) -> tuple[int, int, int] | None:
    """The diagonal singleton born at order n, if there is one."""
    ajce.validate_order(n)
    age = ans.newborn_age(n)
    if age is None:
        return None
    r = aov.anchor(age)
    require(aov.cohort_coordinates(n, age) == [(r, r + 1)], (n, age))
    return n, r, r + 1


def formula_path_certificate() -> dict:
    """Finite replay of arbitrary-order coordinate identities, with no target."""
    transitions = prefix_edges = tail_edges = births = covered = 0
    for n in range(4, FORMULA_MAX_ORDER):
        destinations: list[tuple[int, int, int]] = []
        for age in ans.active_ages(n):
            row = transition_coordinates(n, age)
            destinations.extend(end for _, end in row["prefix_edges"])
            destinations.append(row["tail_edge"][1])
            transitions += 1
            prefix_edges += row["old_length"]
            tail_edges += 1
        baby = newborn_coordinate(n + 1)
        if baby is not None:
            destinations.append(baby)
            births += 1
        expected = [(n + 1, i, j)
                    for age in ans.active_ages(n + 1)
                    for i, j in aov.cohort_coordinates(n + 1, age)]
        require(len(destinations) == len(set(destinations)) and
                set(destinations) == set(expected) and
                len(destinations) == len(expected),
                (n, "destination partition", len(destinations), len(expected)))
        covered += len(destinations)
    require((transitions, prefix_edges, tail_edges, births, covered) ==
            (867, 17374, 867, 29, 18270),
            (transitions, prefix_edges, tail_edges, births, covered))
    return {
        "source_transition_orders": [4, FORMULA_MAX_ORDER - 1],
        "position_orders": [4, FORMULA_MAX_ORDER],
        "old_cohort_transitions": transitions,
        "old_prefix_T_i_edges": prefix_edges,
        "old_tail_T_g_edges": tail_edges,
        "newborn_diagonal_singletons": births,
        "noninitial_positions_covered_exactly_once": covered,
        "every_destination_partition_checked": True,
        "saved_target_read": False,
    }


def direct_path_certificate() -> dict:
    """Replay every actual path in orders 4..12 and every cohort edge."""
    paths: dict[tuple[int, int, int], str] = {}
    for n in range(4, DIRECT_MAX_ORDER + 1):
        for age in ans.active_ages(n):
            for i, j in aov.cohort_coordinates(n, age):
                key = (n, i, j)
                require(key not in paths, ("duplicate coordinate", key))
                word = asow.shallow_pair_word(i, j, age)
                partition = asf.cross_pair_target(n, i, j)
                gsp.validate_word(n, word)
                require(research.area(word) == 4 and
                        research.path_cells(word) == asow.pair_cells(i, j) and
                        gsp.path_from_partition(n, partition) == word and
                        gsp.root_filter_partition(n, word) == partition,
                        (key, word, partition))
                paths[key] = word
    require(len(paths) == 131, len(paths))
    prefix_edges = tail_edges = births = covered = 0
    for n in range(4, DIRECT_MAX_ORDER):
        destinations = []
        for age in ans.active_ages(n):
            row = transition_coordinates(n, age)
            for start, end in row["prefix_edges"]:
                require(start in paths and end in paths, (start, end))
                destinations.append(end)
                prefix_edges += 1
            start, end = row["tail_edge"]
            require(start in paths and end in paths, (start, end))
            destinations.append(end)
            tail_edges += 1
        baby = newborn_coordinate(n + 1)
        if baby is not None:
            require(baby in paths, baby)
            destinations.append(baby)
            births += 1
        require(len(destinations) == len(set(destinations)), (n, "direct overlap"))
        covered += len(destinations)
    require((prefix_edges, tail_edges, births, covered) == (98, 27, 5, 130),
            (prefix_edges, tail_edges, births, covered))
    start = (4, 2, 3)
    end = (5, 3, 4)
    require(start in paths and end in paths and
            not paths[end].startswith(paths[start]), "T_g is not a suffix operation")
    return {
        "orders": [4, DIRECT_MAX_ORDER],
        "actual_paths_checked": len(paths),
        "path_word_area_cells_and_partition_inverse_checked": True,
        "old_prefix_T_i_edges": prefix_edges,
        "old_tail_T_g_edges": tail_edges,
        "newborn_diagonal_singletons": births,
        "noninitial_positions_covered_exactly_once": covered,
        "T_g_non_suffix_example": {
            "start_n_i_j": list(start), "end_n_i_j": list(end),
            "start_word": paths[start], "end_word": paths[end],
            "end_is_start_plus_fixed_suffix": False,
        },
        "saved_target_read": False,
    }


def finite_algebra_certificate() -> dict:
    """Finite cross-check only; arbitrary-order recovery is proved algebraically."""
    recoveries = reversals = 0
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
                key = diagonal_key(old, candidate)
                rebuilt = recover_from_diagonal(old, *key)
                require(rebuilt["layers"] == candidate["layers"] and
                        diagonal_key(old, rebuilt) == key and
                        all(rebuilt[name] == candidate[name]
                            for name in ("beta", "rho", "tail", "new_curvature")),
                        (old, candidate, key, rebuilt))
                recoveries += 1
                local_recoveries += 1
                seconds = ajce.second_differences(candidate["layers"])
                if seconds == seconds[::-1] and candidate["layers"][0] != candidate["layers"][-1]:
                    reversed_diagonal_keys(old, candidate)
                    reversals += 1
                    local_reversals += 1
        by_old_length[str(m)] = {"recoveries": local_recoveries,
                                 "nontrivial_reversals_distinguished": local_reversals}
    require((recoveries, reversals) == (45075, 1412), (recoveries, reversals))
    return {
        "scope": "old lengths 1..5; old values in {-1,0,1}; beta,rho,tail in [-2,2]",
        "bounds_belong_only_to_this_finite_cross_check": True,
        "diagonal_oriented_recoveries": recoveries,
        "nontrivial_reversals_distinguished": reversals,
        "by_old_length": by_old_length,
        "saved_target_read": False,
    }


def table_H(tables: Table, x: int, z: int) -> int:
    require(type(x) is int and type(z) is int and 0 <= x <= z, (x, z))
    require(z < len(tables["A"]) and z < len(tables["B"]) and z < len(tables["D"]),
            (tables, x, z))
    return tables["A"][x] + tables["B"][z] + x * tables["D"][z]


def solution_diagonal_key(old_layers: dict[int, list[int]],
                          solution: tuple[Candidate, ...]) -> tuple:
    rows = tuple(diagonal_key(old_layers[age], solution[age]) for age in range(4))
    return rows + ((solution[4]["layers"][0],),)


def synthetic_diagonal_certificate() -> dict:
    """The fixed target-free order-ten example, with diagonal orbit certificates."""
    previous, residual, old_layers = acr.synthetic_problem()
    options = ans.options_at_next_order(9, previous, residual)
    solutions = ans.enumerate_extensions(options, residual)
    require(len(solutions) == 2170, len(solutions))
    groups: dict[tuple, list[tuple[Candidate, ...]]] = defaultdict(list)
    diagonal_keys = set()
    for solution in solutions:
        groups[acr.solution_curvature_multiset_key(previous, solution)].append(solution)
        diagonal_keys.add(solution_diagonal_key(old_layers, solution))
    histogram = Counter(len(group) for group in groups.values())
    require(histogram == {1: 420, 2: 875} and len(groups) == 1295 and
            len(diagonal_keys) == 2170, (histogram, len(groups), len(diagonal_keys)))
    separated = 0
    for group in groups.values():
        if len(group) == 1:
            continue
        first, second = group
        different = [age for age in range(5)
                     if first[age]["layers"] != second[age]["layers"]]
        require(different == [3], different)
        require(diagonal_key(old_layers[3], first[3]) !=
                diagonal_key(old_layers[3], second[3]), (first, second))
        separated += 1
    require(separated == 875, separated)

    expected_left = ((2,) * 7, (3, 3, 3, 3, 3, 2), (2, 5, 6, 5, 3),
                     (5, 7, 7), (7,))
    expected_right = expected_left[:3] + ((7, 7, 5), (7,))
    left = next(value for value in solutions if ans.solution_key(value) == expected_left)
    right = next(value for value in solutions if ans.solution_key(value) == expected_right)
    coordinates = transition_coordinates(9, 3)
    require(coordinates["old_tail"] == [9, 4, 5] and
            coordinates["new_tail_by_T_g"] == [10, 5, 6], coordinates)
    start_word = asow.shallow_pair_word(4, 5, 3)
    end_word = asow.shallow_pair_word(5, 6, 3)
    gsp.validate_word(9, start_word)
    gsp.validate_word(10, end_word)
    sides = []
    for name, solution in (("left", left), ("right", right)):
        candidate = solution[3]
        tables = ajce.extend_tables(3, previous[3], candidate["beta"],
                                    candidate["rho"], candidate["tail"])
        old_H = table_H(tables, 1, 1)
        new_H = table_H(tables, 2, 2)
        increment = diagonal_increment(old_layers[3], candidate)
        require(increment == 2 - (new_H - old_H),
                (name, candidate, tables, old_H, new_H, increment))
        key = diagonal_key(old_layers[3], candidate)
        rebuilt = recover_from_diagonal(old_layers[3], *key)
        require(rebuilt["layers"] == candidate["layers"], (name, key, rebuilt))
        sides.append({
            "side": name, "layers": list(candidate["layers"]),
            "beta": candidate["beta"], "rho": candidate["rho"],
            "tail": candidate["tail"], "new_curvature": candidate["new_curvature"],
            "layer_sum": sum(candidate["layers"]), "diagonal_increment": increment,
            "diagonal_H_old": old_H, "diagonal_H_new": new_H,
            "diagonal_H_increment": new_H - old_H,
            "diagonal_oriented_key": list(key),
        })
    require([row["diagonal_increment"] for row in sides] == [0, -2], sides)
    return {
        "old_order": 9, "new_order": 10,
        "exact_completions": len(solutions),
        "curvature_multiset_equivalence_classes": len(groups),
        "curvature_multiset_class_size_histogram": {str(key): histogram[key]
                                                     for key in sorted(histogram)},
        "reversal_doubletons_separated_by_diagonal_increment": separated,
        "unique_diagonal_oriented_solution_keys": len(diagonal_keys),
        "explicit_age3_reversal_pair": {
            "old_layers": old_layers[3],
            "old_tail_n_i_j": coordinates["old_tail"],
            "new_penultimate_n_i_j_by_T_i": coordinates["new_penultimate_by_T_i"],
            "new_tail_n_i_j_by_T_g": coordinates["new_tail_by_T_g"],
            "old_tail_path_word": start_word, "new_tail_path_word": end_word,
            "sides": sides,
            "same_unoriented_curvature_and_multiset": True,
            "same_layer_sum_and_new_curvature": True,
            "only_diagonal_increment_changes_in_the_oriented_key": True,
        },
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build all target-free results; never call a saved-target audit."""
    formula = formula_path_certificate()
    direct = direct_path_certificate()
    algebra = finite_algebra_certificate()
    synthetic = synthetic_diagonal_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-diagonal-tail-transport-round136-v1",
            "round": 136, "date": "2026-12-04", "target_file_read": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used_in_theorems": False,
            "finite_cross_check_bounds_are_not_theorem_bounds": True,
            "arbitrary_order_coordinate_partition_proved": True,
            "arbitrary_order_diagonal_oriented_recovery_proved": True,
            "actual_path_coordinate_source_of_tail_constructed": True,
            "independent_natural_numerical_rule_for_H_or_tail_constructed": False,
            "saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "old_prefix_map": "(x,z-1)->(x,z) by T_i for 0<=x<z",
            "new_tail_map": "(z-1,z-1)->(z,z) by T_g",
            "new_positions_partition": "T_i(old cohort) disjoint union T_g(old tail) disjoint union optional newborn singleton",
            "diagonal_H": "eta_z=H(z,z)=A(z)+B(z)+zD(z)",
            "diagonal_tail_layer": "tau_z=k_z(z)=2r+2z+1-eta_z",
            "diagonal_increment": "g_z=tau_z-tau_(z-1)=2-(eta_z-eta_(z-1))",
            "expanded_increment": "g_z=2-(A(z)-A(z-1))-(B(z)-B(z-1))-(zD(z)-(z-1)D(z-1))",
            "oriented_certificate": "(new_curvature,sum(L),g=L_m-K_(m-1))",
            "recovery": "tail=K_(m-1)+g, then theorem 141.2",
            "reversal_increment_difference": "g(reverse(L))-g(L)=l_0-l_m",
            "all_nontrivial_palindromic_reversals_distinguished": True,
            "T_g_is_a_coordinate_map_not_a_fixed_word_suffix_operation": True,
            "natural_numerical_H_rule_not_constructed": True,
        },
        "formula_path_certificate": formula,
        "direct_path_certificate": direct,
        "finite_algebra_cross_check": algebra,
        "target_free_order10_example": synthetic,
        "summary": {
            "formula_old_prefix_T_i_edges": formula["old_prefix_T_i_edges"],
            "formula_old_tail_T_g_edges": formula["old_tail_T_g_edges"],
            "formula_noninitial_positions_covered": formula["noninitial_positions_covered_exactly_once"],
            "direct_actual_paths_checked": direct["actual_paths_checked"],
            "diagonal_oriented_recoveries_checked": algebra["diagonal_oriented_recoveries"],
            "finite_nontrivial_reversals_distinguished": algebra["nontrivial_reversals_distinguished"],
            "synthetic_exact_completions": synthetic["exact_completions"],
            "synthetic_unique_diagonal_keys": synthetic["unique_diagonal_oriented_solution_keys"],
            "saved_target_read": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_results": ["actual coordinate partition by T_i,T_g and birth",
                                        "diagonal boundary formula and transport increment",
                                        "unique recovery and reversal separation"],
            "finite_results_only": [17374, 867, 29, 18270, 131, 45075, 1412, 2170, 1295, 875],
            "coordinate_source_is_not_an_independent_natural_value_rule": True,
            "per_age_layer_sum_still_has_no_independent_natural_selection_rule": True,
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
