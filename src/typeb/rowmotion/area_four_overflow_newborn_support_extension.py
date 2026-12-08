#!/usr/bin/env python3
"""Round 134: arbitrary-order residual-support extensions and cohort births.

For any fixed order-n completion and any finite integer residual multiset R of
the required order-(n+1) size, every frozen-curvature extension is enumerated
without coefficient bounds.  Old one-point and multi-point cohorts and a newly
born singleton cohort use the same residual-support principle.  Exact global
completions are precisely the Cartesian tuples whose layer multiplicities sum
to R.  The main construction uses only arbitrary signatures and a synthetic
order-ten residual; it never reads saved targets.

An isolated audit checks the actual saved-target coverage and replays the
round-133 order-nine enumeration with this general engine.  Missing order-ten
saved coefficients are not treated as either success or failure.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_frozen_cohort_curvature as afc
from typeb.rowmotion import area_four_overflow_joint_cohort_extension as ajce
from typeb.rowmotion import area_four_overflow_vertical_curvature as aov

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区新生cohort支撑延拓.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区新生cohort支撑延拓有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 60
Table = dict[str, tuple[int, ...]]
Completion = dict[int, Table]
Candidate = dict[str, object]


class VerificationError(ValueError):
    """A support-extension, newborn, finite audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def active_ages(n: int) -> tuple[int, ...]:
    ajce.validate_order(n)
    return tuple(age for age in range(n + 1) if ajce.birth_order(age) <= n)


def newborn_age(n: int) -> int | None:
    """The unique age first born at order n, if one exists."""
    ajce.validate_order(n)
    births = [age for age in active_ages(n) if ajce.birth_order(age) == n]
    require(len(births) <= 1, (n, births))
    return births[0] if births else None


def validate_residual(residual: Counter[int], required_total: int | None = None) -> None:
    require(type(residual) is Counter and residual and
            all(type(layer) is int and type(value) is int and value > 0
                for layer, value in residual.items()), residual)
    if required_total is not None:
        require(type(required_total) is int and required_total > 0 and
                sum(residual.values()) == required_total,
                (sum(residual.values()), required_total, residual))


def validate_completion(n: int, previous: Completion) -> None:
    ajce.validate_order(n)
    require(type(previous) is dict and set(previous) == set(active_ages(n)),
            (n, previous, active_ages(n)))
    for age, tables in previous.items():
        expected = ajce.cohort_length(n, age)
        require(ajce.validate_table(age, tables) == expected,
                (n, age, expected, tables))


def singleton_table(age: int, layer: int) -> Table:
    """Canonical one-point table: A(0)=D(0)=0 and k(0)=layer."""
    ajce.validate_age(age)
    require(type(layer) is int, layer)
    r = aov.anchor(age)
    table = {"A": (0,), "B": (2 * r + 1 - layer,), "D": (0,)}
    require(ajce.layers_at(age, 0, table) == [layer], (age, layer, table))
    return table


def singleton_candidate(layer: int) -> Candidate:
    require(type(layer) is int, layer)
    return {"layers": (layer,), "beta": None, "rho": None, "tail": layer,
            "new_curvature": None, "newborn": True}


def options_at_next_order(n: int, previous: Completion,
                          residual: Counter[int]) -> dict[int, list[Candidate]]:
    """All individual next-order cohorts contained in the residual multiset.

    There is no bound on beta, rho, tail or curvature.  Exact residual matching
    forces every new entry into the finite support, including a newborn point.
    """
    validate_completion(n, previous)
    validate_residual(residual, ajce.total_capacity(n + 1))
    result: dict[int, list[Candidate]] = {}
    for age in active_ages(n + 1):
        if age in previous:
            tables = previous[age]
            z = len(tables["A"]) - 1
            old_layers = ajce.layers_at(age, z, tables)
            candidates = ajce.options_for_previous(old_layers, residual)
            result[age] = [{**candidate, "newborn": False} for candidate in candidates]
        else:
            require(age == newborn_age(n + 1) and
                    ajce.cohort_length(n + 1, age) == 1, (n, age, "unexpected birth"))
            result[age] = [singleton_candidate(layer) for layer in sorted(residual)]
    require(set(result) == set(active_ages(n + 1)), result.keys())
    return result


def solution_key(solution: tuple[Candidate, ...]) -> tuple[tuple[int, ...], ...]:
    require(type(solution) is tuple and solution, solution)
    return tuple(candidate["layers"] for candidate in solution)


def enumerate_extensions(options: dict[int, list[Candidate]],
                         residual: Counter[int]) -> list[tuple[Candidate, ...]]:
    """Exact recursive multiplicity merge for arbitrarily many active ages."""
    require(type(options) is dict and options, options)
    validate_residual(residual)
    ages = sorted(options)
    require(set(ages) == set(range(len(ages))), ages)
    solutions: list[tuple[Candidate, ...]] = []

    def visit(index: int, remaining: Counter[int], chosen: list[Candidate]) -> None:
        if index == len(ages):
            if all(remaining[layer] == 0 for layer in residual):
                solutions.append(tuple(chosen))
            return
        for candidate in options[ages[index]]:
            counts = Counter(candidate["layers"])
            if any(counts[layer] > remaining[layer] for layer in counts):
                continue
            next_remaining = Counter(remaining)
            next_remaining.subtract(counts)
            chosen.append(candidate)
            visit(index + 1, next_remaining, chosen)
            chosen.pop()

    visit(0, Counter(residual), [])
    return solutions


def independent_cartesian_count(options: dict[int, list[Candidate]],
                                residual: Counter[int]) -> int:
    """Inspect the full Cartesian product, without recursive residual pruning."""
    require(type(options) is dict and options, options)
    validate_residual(residual)
    ages = sorted(options)
    count = 0
    for chosen in itertools.product(*(options[age] for age in ages)):
        combined: Counter[int] = Counter()
        for candidate in chosen:
            combined.update(candidate["layers"])
        if combined == residual:
            count += 1
    return count


def restore_next_completion(n: int, previous: Completion,
                            solution: tuple[Candidate, ...]) -> Completion:
    """Restore strict old table prefixes and canonicalize a newborn singleton."""
    validate_completion(n, previous)
    ages = list(active_ages(n + 1))
    require(len(solution) == len(ages), (n, ages, solution))
    result: Completion = {}
    for age, candidate in zip(ages, solution):
        require(type(candidate) is dict, candidate)
        if age in previous:
            require(candidate.get("newborn") is False, (age, candidate))
            result[age] = ajce.extend_tables(
                age, previous[age], candidate["beta"], candidate["rho"], candidate["tail"])
        else:
            require(candidate.get("newborn") is True and age == newborn_age(n + 1) and
                    len(candidate["layers"]) == 1, (age, candidate))
            result[age] = singleton_table(age, candidate["tail"])
    validate_completion(n + 1, result)
    for age in previous:
        for name in ("A", "B", "D"):
            require(result[age][name][:len(previous[age][name])] == previous[age][name],
                    (age, name, "strict table prefix changed"))
    return result


def plain_candidate(candidate: Candidate) -> dict:
    return {"layers": list(candidate["layers"]), "beta": candidate["beta"],
            "rho": candidate["rho"], "tail": candidate["tail"],
            "new_curvature": candidate["new_curvature"],
            "newborn": candidate["newborn"],
            "multiplicities": integer_items(Counter(candidate["layers"]))}


def plain_completion(completion: Completion) -> dict:
    return {str(age): {name: list(values) for name, values in tables.items()}
            for age, tables in sorted(completion.items())}


def completion_from_signatures(signatures: dict[int, dict[str, tuple[int, ...]]]) -> Completion:
    result: Completion = {}
    for age, signature in signatures.items():
        raw = afc.tables_from_signature(age, signature)
        length = len(signature["u"])
        result[age] = {name: tuple(raw[name][index] for index in range(length))
                       for name in ("A", "B", "D")}
    return result


def birth_certificate() -> dict:
    transitions = births = 0
    birth_rows = []
    for n in range(4, FORMULA_MAX_ORDER):
        old_ages = active_ages(n)
        new_ages = active_ages(n + 1)
        added = set(new_ages) - set(old_ages)
        require(set(old_ages) <= set(new_ages), (n, old_ages, new_ages))
        require(len(added) <= 1, (n, added))
        for age in old_ages:
            require(ajce.cohort_length(n + 1, age) == ajce.cohort_length(n, age) + 1,
                    (n, age))
        baby = newborn_age(n + 1)
        require((baby is not None) == bool(added) and
                (baby is None or added == {baby}), (n, baby, added))
        if baby is not None:
            births += 1
            require(ajce.cohort_length(n + 1, baby) == 1, (n, baby))
            birth_rows.append({"order": n + 1, "age": baby})
        transitions += 1
    require((transitions, births) == (56, 29), (transitions, births))
    require(active_ages(10) == (0, 1, 2, 3, 4), active_ages(10))
    require(newborn_age(10) == 4 and newborn_age(9) is None, "birth boundary")
    return {
        "orders": [4, FORMULA_MAX_ORDER], "transitions_checked": transitions,
        "new_cohort_births_checked": births, "birth_rows": birth_rows,
        "at_most_one_new_cohort_per_order": True,
        "new_cohort_is_exactly_a_one_point_cohort": True,
        "old_cohort_lengths_increase_by_exactly_one": True,
        "saved_target_read": False,
    }


def synthetic_signatures() -> dict[int, dict[str, tuple[int, ...]]]:
    """Arbitrary order-nine signatures; none is derived from saved targets."""
    return {
        0: {"u": (2,) * 6, "w": (0,) * 5, "c": (0,) * 4},
        1: {"u": (3,) * 5, "w": (0,) * 4, "c": (0,) * 3},
        2: {"u": (5,) * 4, "w": (1,) * 3, "c": (-2, -2)},
        3: {"u": (7, 7), "w": (0,), "c": ()},
    }


def synthetic_newborn_certificate() -> dict:
    """A target-free order-9 -> order-10 finite extension with age-four birth."""
    previous = completion_from_signatures(synthetic_signatures())
    validate_completion(9, previous)
    old_layers = {age: ajce.layers_at(age, len(tables["A"]) - 1, tables)
                  for age, tables in previous.items()}
    expected_old = {0: [2] * 6, 1: [3] * 5, 2: [5, 6, 5, 2], 3: [7, 7]}
    require(old_layers == expected_old, old_layers)
    parameters = {
        0: {"beta": 0, "rho": 0, "tail": 2},
        1: {"beta": 0, "rho": 0, "tail": 3},
        2: {"beta": 0, "rho": 0, "tail": 5},
        3: {"beta": 0, "rho": 0, "tail": 7},
    }
    prescribed_old = ajce.joint_extension(previous, parameters)
    prescribed_layers = {
        age: ajce.layers_at(age, len(tables["A"]) - 1, tables)
        for age, tables in prescribed_old.items()
    }
    singleton_table(4, 2)
    prescribed_layers[4] = [2]
    expected_new = {0: [2] * 7, 1: [3] * 6, 2: [5, 6, 5, 2, 5],
                    3: [7, 7, 7], 4: [2]}
    require(prescribed_layers == expected_new, prescribed_layers)
    residual = Counter(itertools.chain.from_iterable(prescribed_layers.values()))
    require(residual == Counter({2: 9, 3: 6, 5: 3, 6: 1, 7: 3}), residual)
    require(sum(residual.values()) == ajce.total_capacity(10) == 22, residual)

    options = options_at_next_order(9, previous, residual)
    option_counts = {age: len(options[age]) for age in sorted(options)}
    require(option_counts == {0: 9, 1: 10, 2: 18, 3: 112, 4: 5}, option_counts)
    product_size = math.prod(option_counts.values())
    require(product_size == 907200, product_size)
    solutions = enumerate_extensions(options, residual)
    full_count = independent_cartesian_count(options, residual)
    require(len(solutions) == full_count == 2170, (len(solutions), full_count))
    expected_key = tuple(tuple(prescribed_layers[age]) for age in range(5))
    prescribed = [solution for solution in solutions if solution_key(solution) == expected_key]
    require(len(prescribed) == 1, len(prescribed))
    restored = restore_next_completion(9, previous, prescribed[0])
    restored_layers = {age: ajce.layers_at(age, len(tables["A"]) - 1, tables)
                       for age, tables in restored.items()}
    require(restored_layers == prescribed_layers, restored_layers)
    newborn_census = Counter(solution[4]["tail"] for solution in solutions)
    require(set(newborn_census) == {2, 3, 5, 6, 7}, newborn_census)
    require(sum(newborn_census.values()) == len(solutions), newborn_census)

    return {
        "description": "arbitrary order-nine signatures and a synthetic order-ten residual",
        "old_order": 9, "new_order": 10, "newborn_age": 4,
        "signatures": {str(age): {key: list(values) for key, values in signature.items()}
                       for age, signature in synthetic_signatures().items()},
        "old_layers": {str(age): layers for age, layers in old_layers.items()},
        "prescribed_parameters": {str(age): params for age, params in parameters.items()},
        "prescribed_new_layers": {str(age): layers for age, layers in prescribed_layers.items()},
        "synthetic_residual": integer_items(residual),
        "residual_total": sum(residual.values()),
        "candidate_counts_by_age": {str(age): count for age, count in option_counts.items()},
        "candidate_census": {str(age): [plain_candidate(candidate) for candidate in options[age]]
                             for age in sorted(options)},
        "cartesian_product_size": product_size,
        "recursive_exact_completion_count": len(solutions),
        "independent_full_cartesian_exact_completion_count": full_count,
        "prescribed_completion_occurrences": len(prescribed),
        "restored_prescribed_A_B_D": plain_completion(restored),
        "newborn_layer_value_census": integer_items(newborn_census),
        "all_five_residual_support_values_occur_as_the_newborn_in_some_completion": True,
        "exact_residual_identifies_the_newborn_layer": False,
        "exact_residual_identifies_a_unique_joint_extension": False,
        "residual_is_synthetic_not_a_saved_target_prediction": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build only the arbitrary-order support theorem and target-free example."""
    births = birth_certificate()
    example = synthetic_newborn_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-newborn-support-extension-round134-v1",
            "round": 134, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used": False,
            "arbitrary_order_finite_support_extension_proved": True,
            "newborn_singleton_included_in_the_same_support_rule": True,
            "recursive_exact_merge_is_sound_and_complete": True,
            "finite_saved_target_audit_in_main_witness": False,
            "order10_saved_target_completion_constructed": False,
            "order10_saved_target_success_or_failure_claimed": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "input": "any order-n completion and any finite residual multiset of size N_(n+1)",
            "old_multi_point": "p,q,t in supp(R); beta=p-k0 and rho=beta-(q-k1)",
            "old_single_point": "p,t in supp(R); beta=p-k0 and rho is absent",
            "newborn": "its one point t ranges over supp(R)",
            "candidate_filter": "Counter(new layers) <= R componentwise",
            "candidate_upper_bounds": "s^3 for old multi-point, s^2 for old one-point, s for newborn",
            "global_characterization": "sum_a Counter(K_a^+) = R over the ordered Cartesian product",
            "recursive_subtraction_preserves_exactly_all_global_completions": True,
            "no_artificial_bound_on_parameters_or_curvature": True,
            "restoration_preserves_every_old_table_entry": True,
            "newborn_canonical_gauge": "A(0)=D(0)=0, B(0)=2r+1-t",
            "finite_enumeration_is_not_an_arbitrary_order_target_completion": True,
            "actual_target_assignment_follows": False,
        },
        "birth_certificate": births,
        "synthetic_newborn_example": example,
        "summary": {
            "birth_transitions_checked": births["transitions_checked"],
            "new_cohort_births_checked": births["new_cohort_births_checked"],
            "synthetic_old_order": 9, "synthetic_new_order": 10,
            "synthetic_newborn_age": 4,
            "synthetic_residual_total": example["residual_total"],
            "synthetic_candidate_counts": example["candidate_counts_by_age"],
            "synthetic_cartesian_candidates_checked": example["cartesian_product_size"],
            "synthetic_exact_completions": example["recursive_exact_completion_count"],
            "recursive_and_full_cartesian_counts_agree": True,
            "newborn_values_in_some_synthetic_completion": [2, 3, 5, 6, 7],
            "saved_target_read": False,
            "order10_saved_target_completion_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def saved_target_coverage_and_residuals(target_path: str | Path = DEFAULT_TARGETS) -> tuple[list[int], dict[int, Counter[int]]]:
    """The only function in this module that reads saved-target coefficients."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    targets = research.load_targets(str(path))
    orders = sorted(targets)
    require(orders == list(range(1, 10)), orders)
    residuals = ajce.saved_residuals(path)
    require(sorted(residuals) == list(range(4, 10)), residuals.keys())
    return orders, residuals


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Replay round 133 with the general engine; never called by build_analysis."""
    orders, residuals = saved_target_coverage_and_residuals(target_path)
    previous = afc.explicit_frozen_completion()
    validate_completion(8, previous)
    target9 = residuals[9]
    options = options_at_next_order(8, previous, target9)
    option_counts = {age: len(options[age]) for age in sorted(options)}
    require(option_counts == {0: 14, 1: 27, 2: 66, 3: 34}, option_counts)
    product_size = math.prod(option_counts.values())
    require(product_size == 848232, product_size)
    solutions = enumerate_extensions(options, target9)
    full_count = independent_cartesian_count(options, target9)
    require(len(solutions) == full_count == 940, (len(solutions), full_count))
    triples = sorted({tuple(solution[age]["new_curvature"] for age in range(3))
                      for solution in solutions})
    require(len(triples) == 417, len(triples))
    canonical_solution = min(solutions, key=solution_key)
    expected = ((10, 11, 12, 13, 14, 8), (11, 11, 12, 13, 8),
                (8, 11, 12, 11), (11, 12))
    require(solution_key(canonical_solution) == expected, solution_key(canonical_solution))
    canonical = restore_next_completion(8, previous, canonical_solution)
    ajce.validate_audit_completion(canonical)
    require(ajce.order_nine_layers(canonical) ==
            {str(age): list(layers) for age, layers in enumerate(expected)}, "canonical layers")
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-newborn-support-extension-finite-audit-round134-v1",
            "round": 134, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "order10_saved_residual_available": False,
            "missing_order10_target_is_not_a_mathematical_obstruction": True,
            "order10_saved_target_success_or_failure_claimed": False,
            "general_engine_reproduces_round133_order9_counts": True,
            "round132_table_preserved_as_a_strict_prefix": True,
            "all_848232_cartesian_candidates_checked_without_pruning": True,
            "recursive_and_full_cartesian_counts_agree": True,
            "independent_replay_recomputes_target_provenance": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "minimum_failure_order_determined": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "saved_target_orders": orders,
        "residual_layers": {str(n): integer_items(residuals[n]) for n in sorted(residuals)},
        "finite_problem": {
            "old_order": 8, "new_order": 9, "newborn_age": None,
            "ordered_ages": [0, 1, 2, 3],
            "scope": "only extensions preserving the complete round-132 order-eight table",
            "same_general_engine_as_the_target_free_newborn_example": True,
            "not_a_count_of_the_whole_vertical_curvature_class": True,
        },
        "candidate_counts_by_age": {str(age): count for age, count in option_counts.items()},
        "candidate_census": {str(age): [plain_candidate(candidate) for candidate in options[age]]
                             for age in sorted(options)},
        "cartesian_product_size": product_size,
        "recursive_exact_completion_count": len(solutions),
        "independent_full_cartesian_exact_completion_count": full_count,
        "distinct_new_birth_curvature_triple_count": len(triples),
        "distinct_new_birth_curvature_triples": [list(values) for values in triples],
        "canonical_completion": {
            "solution": [plain_candidate(candidate) for candidate in canonical_solution],
            "explicit_A_B_D": plain_completion(canonical),
            "order9_layers": {str(age): list(layers) for age, layers in enumerate(expected)},
        },
        "order10_missing_from_saved_targets": True,
        "order10_enumeration_not_performed_against_a_nonexistent_saved_residual": True,
        "actual_target_assignment_follows": False,
        "natural_area_partner_constructed": False,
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
    return {"saved_target_orders": rebuilt["saved_target_orders"],
            "order10_saved_residual_available": False,
            "finite_completions_at_order9": 940,
            "distinct_birth_curvature_triples": 417,
            "cartesian_candidates_checked": 848232,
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
