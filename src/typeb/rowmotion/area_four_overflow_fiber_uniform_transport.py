#!/usr/bin/env python3
"""Round 130: fiber-uniform transport on the three overflow tracks.

Write x=i-r and z=j-r-1.  Require the T_i layer increment to be independent
of z, and the T_j increment to be independent of x; either increment may still
depend on its held coordinate.  On the full shifted triangle this is equivalent
to the unique bilinear correction

    H(x,z,a)=omega(a)+alpha(a)*x+beta(a)*z+gamma(a)*x*z.

With K=2r+1-omega, u=1-alpha and v=1-beta, the three increments are
v-gamma*x, u-gamma*z and u+v-gamma*(x+z+1).  Every fixed age/order cohort is
still an arithmetic multiset, but its common difference u-gamma*(L-1) may vary
with the order.  gamma=0 is exactly the round-129 uniform class.

A separate saved-target audit enumerates five age-zero branches through order
six, gives an explicit nonuniform completion, and proves a parity obstruction
at order seven.  No solver, artificial coefficient bound, target-free arbitrary
order completion, natural statistic or actual individual target exponent is
claimed.  The main construction reads no saved target.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter, defaultdict
from collections.abc import Callable
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_overflow_joint_registers as aojr
from typeb.rowmotion import area_four_overflow_register_separability as aors
from typeb.rowmotion import area_four_overflow_triangular_integrability as aoti

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区纤维均匀轨道输运.json"
DEFAULT_AUDIT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区纤维均匀轨道输运有限审计.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
AUDIT_MAX_ORDER = 7
MOTIONS = ("i", "j", "gap")
AgeFunction = Callable[[int], int]
Parameters = dict[int, tuple[int, int, int, int]]


class VerificationError(ValueError):
    """A bilinear transport, cohort, finite audit or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def anchor(age: int) -> int:
    return aoti.anchor(age)


def validate_age(age: int) -> None:
    require(type(age) is int and age >= 0, age)


def demo_alpha(age: int) -> int:
    validate_age(age)
    return age % 3 - 1


def demo_beta(age: int) -> int:
    validate_age(age)
    return (age + 1) % 3 - 1


def demo_gamma(age: int) -> int:
    validate_age(age)
    return age % 3 - 1


def demo_omega(age: int) -> int:
    validate_age(age)
    return age % 5 - 2


def bilinear_H(i: int, j: int, age: int, alpha: AgeFunction = demo_alpha,
               beta: AgeFunction = demo_beta, gamma: AgeFunction = demo_gamma,
               omega: AgeFunction = demo_omega) -> int:
    aoti.validate_domain(i, j, age)
    values = (alpha(age), beta(age), gamma(age), omega(age))
    require(all(type(value) is int for value in values), (age, values))
    x, z = i - anchor(age), j - anchor(age) - 1
    a, b, c, w = values
    return w + a * x + b * z + c * x * z


def bilinear_layer(n: int, i: int, j: int, alpha: AgeFunction = demo_alpha,
                   beta: AgeFunction = demo_beta, gamma: AgeFunction = demo_gamma,
                   omega: AgeFunction = demo_omega) -> int:
    row = aors.overflow_coordinates(n, i, j)
    return i + j - bilinear_H(i, j, row["age"], alpha, beta, gamma, omega)


def recover_H_parameters(age: int, h00: int, h01: int,
                         h11: int, h12: int) -> tuple[int, int, int, int]:
    """Recover (alpha,beta,gamma,omega) from H at (0,0),(0,1),(1,1),(1,2)."""
    validate_age(age)
    require(all(type(value) is int for value in (h00, h01, h11, h12)),
            (age, h00, h01, h11, h12))
    beta = h01 - h00
    gamma = h12 - h11 - beta
    alpha = h11 - h01 - gamma
    omega = h00
    return alpha, beta, gamma, omega


def transport_parameters(age: int, alpha: AgeFunction = demo_alpha,
                         beta: AgeFunction = demo_beta,
                         gamma: AgeFunction = demo_gamma,
                         omega: AgeFunction = demo_omega) -> tuple[int, int, int, int]:
    """Return (K,u,v,gamma), uniquely equivalent to the H coefficients."""
    K = 2 * anchor(age) + 1 - omega(age)
    u, v, c = 1 - alpha(age), 1 - beta(age), gamma(age)
    require(all(type(value) is int for value in (K, u, v, c)), (age, K, u, v, c))
    return K, u, v, c


def birth_order(age: int) -> int:
    validate_age(age)
    return age + anchor(age) + 2


def cohort_length(n: int, age: int) -> int:
    require(type(n) is int and n >= 4, n)
    validate_age(age)
    return max(0, n - age - anchor(age) - 1)


def cohort_layers(n: int, age: int,
                  parameters: tuple[int, int, int, int]) -> list[int]:
    """Layers ordered by x=0,...,L-1 at one fixed age and order."""
    require(type(parameters) is tuple and len(parameters) == 4 and
            all(type(value) is int for value in parameters), parameters)
    K, u, v, gamma = parameters
    length = cohort_length(n, age)
    if not length:
        return []
    z = length - 1
    return [K + v * z + (u - gamma * z) * x for x in range(length)]


def cohort_coordinates(n: int, age: int) -> list[tuple[int, int]]:
    length = cohort_length(n, age)
    r = anchor(age)
    j = n - age - 1
    return [(r + x, j) for x in range(length)]


def layer_from_xz(age: int, x: int, z: int,
                  parameters: tuple[int, int, int, int]) -> int:
    validate_age(age)
    require(type(x) is int and type(z) is int and x >= 0 and z >= x, (age, x, z))
    require(type(parameters) is tuple and len(parameters) == 4 and
            all(type(value) is int for value in parameters), parameters)
    K, u, v, gamma = parameters
    return K + v * z + (u - gamma * z) * x


def translation_coordinates(motion: str, n: int, i: int, j: int) -> dict:
    require(motion in MOTIONS, motion)
    start = aors.overflow_coordinates(n, i, j)
    if motion == "i":
        end_n, end_i, end_j, naive_shift = n + 1, i, j + 1, 1
        formula = "v(a)-gamma(a)x"
    elif motion == "j":
        require(i + 1 < j, (n, i, j))
        end_n, end_i, end_j, naive_shift = n, i + 1, j, 1
        formula = "u(a)-gamma(a)z"
    else:
        end_n, end_i, end_j, naive_shift = n + 1, i + 1, j + 1, 2
        formula = "u(a)+v(a)-gamma(a)(x+z+1)"
    end = aors.overflow_coordinates(end_n, end_i, end_j)
    require(end["age"] == start["age"] and
            end["naive_layer"] == start["naive_layer"] + naive_shift,
            (motion, start, end))
    return {"motion": motion, "start_n_i_j": [n, i, j],
            "end_n_i_j": [end_n, end_i, end_j], "age": start["age"],
            "naive_layer_shift": naive_shift, "fiber_increment_formula": formula}


def translation_evaluation(motion: str, n: int, i: int, j: int,
                           alpha: AgeFunction = demo_alpha,
                           beta: AgeFunction = demo_beta,
                           gamma: AgeFunction = demo_gamma,
                           omega: AgeFunction = demo_omega) -> dict:
    record = translation_coordinates(motion, n, i, j)
    age = record["age"]
    K, u, v, c = transport_parameters(age, alpha, beta, gamma, omega)
    x, z = i - anchor(age), j - anchor(age) - 1
    increments = {"i": v - c * x, "j": u - c * z,
                  "gap": u + v - c * (x + z + 1)}
    expected = increments[motion]
    require(increments["gap"] == increments["i"] + increments["j"] - c,
            (record, increments, c))
    start_layer = bilinear_layer(n, i, j, alpha, beta, gamma, omega)
    end_n, end_i, end_j = record["end_n_i_j"]
    end_layer = bilinear_layer(end_n, end_i, end_j, alpha, beta, gamma, omega)
    require(end_layer - start_layer == expected,
            (record, start_layer, end_layer, expected))
    record.update({"K": K, "u": u, "v": v, "gamma": c, "x": x, "z": z,
                   "start_layer": start_layer, "end_layer": end_layer,
                   "numeric_candidate_layer_shift": expected,
                   "gap_increment_minus_i_minus_j": -c})
    return record


def classification_certificate() -> dict:
    """Finite replay of the bilinear normal form, recovery and mixed defects."""
    positions = unit_squares = rectangles = nonzero_rectangles = 0
    examples = []
    wanted = {(0, 3, 5), (1, 3, 5), (2, 4, 6), (7, 8, 10)}
    for age in range(8):
        r = anchor(age)
        recovered = recover_H_parameters(
            age, bilinear_H(r, r + 1, age), bilinear_H(r, r + 2, age),
            bilinear_H(r + 1, r + 2, age), bilinear_H(r + 1, r + 3, age))
        require(recovered == (demo_alpha(age), demo_beta(age),
                              demo_gamma(age), demo_omega(age)), (age, recovered))
        local = {}
        for i in range(r, r + 5):
            for j in range(i + 1, r + 9):
                local[i, j] = j + age + 1
                H = bilinear_H(i, j, age)
                x, z = i - r, j - r - 1
                if i > r:
                    require(H - bilinear_H(i - 1, j, age) ==
                            demo_alpha(age) + demo_gamma(age) * z, (age, i, j))
                if j > i + 1:
                    require(H - bilinear_H(i, j - 1, age) ==
                            demo_beta(age) + demo_gamma(age) * x, (age, i, j))
                normal = aoti.canonical_decomposition(bilinear_H, i, j, age)
                require(normal["H"] == H and
                        normal["A"] == demo_alpha(age) * x +
                                       demo_gamma(age) * x * x and
                        normal["B"] == demo_omega(age) + demo_beta(age) * z and
                        normal["M"] == demo_gamma(age) * x * (z - x),
                        (age, i, j, normal))
                positions += 1
                if (age, i, j) in wanted:
                    K, u, v, c = transport_parameters(age)
                    examples.append({"n": j + age + 1, "pair_i": i, "pair_j": j,
                                     "age": age, "x": x, "z": z, "H_value": H,
                                     "candidate_layer": i + j - H, "K": K,
                                     "u": u, "v": v, "gamma": c})
        for i, j in local:
            corners = ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))
            if all(corner in local for corner in corners):
                require(aoti.unit_defect(bilinear_H, i, j, age) == demo_gamma(age),
                        (age, i, j))
                unit_squares += 1
        xs = sorted({i for i, _ in local})
        ys = sorted({j for _, j in local})
        for ix, i in enumerate(xs):
            for other_i in xs[ix + 1:]:
                for jx, j in enumerate(ys):
                    for other_j in ys[jx + 1:]:
                        corners = ((i, j), (other_i, j), (i, other_j),
                                   (other_i, other_j))
                        if all(corner in local for corner in corners):
                            defect = aoti.rectangle_defect(
                                bilinear_H, i, j, other_i, other_j, age)
                            require(defect == demo_gamma(age) *
                                    (other_i - i) * (other_j - j), (age, corners, defect))
                            nonzero_rectangles += defect != 0
                            rectangles += 1
    require((positions, unit_squares, rectangles) == (240, 144, 840),
            (positions, unit_squares, rectangles))
    require(len(examples) == 4 and 0 < nonzero_rectangles < rectangles,
            (examples, nonzero_rectangles))

    # At fixed z, the T_i increment depends on x when gamma is nonzero.
    nonuniform = [translation_evaluation(
        "i", 5, i, 4, lambda age: 0, lambda age: 0,
        lambda age: 1, lambda age: 0) for i in (2, 3)]
    require([row["numeric_candidate_layer_shift"] for row in nonuniform] == [1, 0],
            nonuniform)
    return {
        "fiber_uniformity_assumption": (
            "Delta_i k is independent of z at fixed x; Delta_j k is independent "
            "of x at fixed z; the held coordinate and age remain allowed"
        ),
        "coordinates": "x=i-r>=0, z=j-r-1>=x",
        "necessity": (
            "integrate H separately on z-fibers and x-fibers; H(0,z) is affine "
            "in z and comparison at x=1 makes the x-difference affine in z"
        ),
        "bilinear_normal_form": "H=omega(a)+alpha(a)x+beta(a)z+gamma(a)xz",
        "parameter_recovery": (
            "beta=H(0,1)-H(0,0); gamma=H(1,2)-H(1,1)-beta; "
            "alpha=H(1,1)-H(0,1)-gamma; omega=H(0,0)"
        ),
        "parameters_are_unique_at_each_age": True,
        "converse": "every bilinear H has the stated fiber-uniform increments",
        "canonical_A": "A=alpha*x+gamma*x^2",
        "canonical_B": "B=omega+beta*z",
        "canonical_M": "M=gamma*x(z-x)=gamma(i-r)(j-i-1)",
        "unit_rectangle_defect": "R_(i,i';j,j')H=gamma(i'-i)(j'-j)",
        "gamma_zero_is_exactly_round129_uniform_transport": True,
        "positions_checked": positions,
        "unit_squares_checked": unit_squares,
        "rectangles_checked": rectangles,
        "nonzero_rectangles_checked": nonzero_rectangles,
        "examples": examples,
        "explicit_nonuniform_increment_example": nonuniform,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def cohort_certificate() -> dict:
    """Replay actual cohorts and their order-dependent arithmetic formulas."""
    formula_counts = []
    cohort_rows = 0
    for n in range(4, FORMULA_MAX_ORDER + 1):
        rows = aors.overflow_records(n)
        by_age = defaultdict(list)
        for row in rows:
            by_age[row["age"]].append(row)
        expected_ages = {age for age in range(n) if cohort_length(n, age)}
        require(set(by_age) == expected_ages, (n, set(by_age), expected_ages))
        for age, group in by_age.items():
            group.sort(key=lambda row: row["pair_i"])
            coordinates = [(row["pair_i"], row["pair_j"]) for row in group]
            require(coordinates == cohort_coordinates(n, age),
                    (n, age, coordinates, cohort_coordinates(n, age)))
            observed = [bilinear_layer(n, i, j) for i, j in coordinates]
            parameters = transport_parameters(age)
            expected = cohort_layers(n, age, parameters)
            require(observed == expected, (n, age, observed, expected))
            for x, (i, j) in enumerate(coordinates):
                z = j - anchor(age) - 1
                require(observed[x] == layer_from_xz(age, x, z, parameters),
                        (n, age, x, z, observed[x]))
                if x:
                    require(observed[x] - observed[x - 1] ==
                            parameters[1] - parameters[3] * (len(observed) - 1),
                            (n, age, x, observed))
            cohort_rows += 1
        formula_counts.append(len(rows))

    direct_counts = []
    for n in range(4, DIRECT_MAX_ORDER + 1):
        direct = aors.overflow_records(n, direct=True)
        formula = aors.overflow_records(n)
        require([(row["pair_i"], row["pair_j"], row["age"]) for row in direct] ==
                [(row["pair_i"], row["pair_j"], row["age"]) for row in formula], n)
        require(all(type(row["path_word"]) is str and
                    research.area(row["path_word"]) == 4 for row in direct), n)
        direct_counts.append(len(direct))
    require(sum(formula_counts) == 18271 and sum(direct_counts) == 131 and
            cohort_rows == 897, (sum(formula_counts), sum(direct_counts), cohort_rows))
    return {
        "birth_order": "b(a)=a+r(a)+2",
        "cohort_length": "L(n,a)=max(0,n-a-r(a)-1)",
        "coordinates": "(i,j)=(r+x,n-a-1), z=L-1, 0<=x<L",
        "layer_formula": "k=K+v(L-1)+(u-gamma(L-1))x",
        "ordered_common_difference": "d(L)=u-gamma(L-1)",
        "first_three_cohorts_recover_parameters": (
            "K=k_b; v=k_(b+1,0)-K; d1=u-gamma; d2=u-2gamma; "
            "gamma=d1-d2; u=2d1-d2"
        ),
        "fixed_age_order_layers_form_an_arithmetic_multiset": True,
        "common_difference_may_vary_with_order": True,
        "formula_orders": [4, FORMULA_MAX_ORDER],
        "formula_cohort_rows": cohort_rows,
        "formula_overflow_positions": sum(formula_counts),
        "formula_path_counts_by_order": formula_counts,
        "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
        "direct_overflow_paths": sum(direct_counts),
        "direct_path_counts_by_order": direct_counts,
        "formula_and_direct_path_records_agree_through_order_12": True,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def translation_certificate() -> dict:
    formula_counts = {motion: 0 for motion in MOTIONS}
    direct_counts = {motion: 0 for motion in MOTIONS}
    observed_shifts = {motion: set() for motion in MOTIONS}
    for n in range(4, FORMULA_MAX_ORDER):
        for row in aors.overflow_records(n):
            i, j = row["pair_i"], row["pair_j"]
            for motion in MOTIONS:
                if motion == "j" and i + 1 >= j:
                    continue
                record = translation_evaluation(motion, n, i, j)
                formula_counts[motion] += 1
                observed_shifts[motion].add(record["numeric_candidate_layer_shift"])
    for n in range(4, DIRECT_MAX_ORDER):
        for row in aors.overflow_records(n, direct=True):
            i, j = row["pair_i"], row["pair_j"]
            for motion in MOTIONS:
                if motion == "j" and i + 1 >= j:
                    continue
                record = translation_evaluation(motion, n, i, j)
                end_n, end_i, end_j = record["end_n_i_j"]
                end = aoti.actual_record(end_n, end_i, end_j)
                require(end["age"] == record["age"] and
                        research.area(end["path_word"]) == 4, (motion, row, end))
                direct_counts[motion] += 1
    require(formula_counts == {"i": 17374, "j": 16507, "gap": 17374},
            formula_counts)
    require(direct_counts == {"i": 98, "j": 71, "gap": 98}, direct_counts)
    numeric = [translation_evaluation(motion, 7, 3, 6) for motion in MOTIONS]
    require([row["numeric_candidate_layer_shift"] for row in numeric] == [2, 5, 8],
            numeric)
    shift_ranges = {motion: [min(observed_shifts[motion]),
                             max(observed_shifts[motion]),
                             len(observed_shifts[motion])] for motion in MOTIONS}
    require(all(count > 1 for _, _, count in shift_ranges.values()), shift_ranges)
    return {
        "T_i": "(n,i,j)->(n+1,i,j+1)",
        "T_j": "(n,i,j)->(n,i+1,j), i+1<j",
        "T_g": "(n,i,j)->(n+1,i+1,j+1)",
        "fiber_increments": (
            "Delta_i k=v-gamma*x; Delta_j k=u-gamma*z; "
            "Delta_g k=u+v-gamma*(x+z+1)"
        ),
        "mixed_identity": "Delta_g k=Delta_i k+Delta_j k-gamma",
        "formula_translation_start_orders": [4, FORMULA_MAX_ORDER - 1],
        "formula_translations_checked": formula_counts,
        "formula_total_translations": sum(formula_counts.values()),
        "direct_translation_start_orders": [4, DIRECT_MAX_ORDER - 1],
        "direct_actual_translations_checked": direct_counts,
        "direct_total_actual_translations": sum(direct_counts.values()),
        "observed_shift_min_max_count": shift_ranges,
        "numeric_start_n_i_j": [7, 3, 6],
        "numeric_records": numeric,
        "numeric_candidate_layer_shifts": [2, 5, 8],
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build the target-free arbitrary-order fiber-transport witness only."""
    classification = classification_certificate()
    cohorts = cohort_certificate()
    translations = translation_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-fiber-uniform-transport-round130-v1",
            "round": 130, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "fiber_uniform_transport_class_completely_parametrized": True,
            "bilinear_parameters_are_unique_at_each_age": True,
            "nonzero_mixed_defects_are_allowed": True,
            "gamma_zero_recovers_round129": True,
            "age_order_arithmetic_cohort_formula_proved": True,
            "order_dependent_common_difference_proved": True,
            "finite_saved_target_audit_in_main_witness": False,
            "arbitrary_order_saved_target_completion_constructed": False,
            "general_nonuniform_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "main_build_has_no_saved_target_audit": True,
            "finite_replay_is_not_the_arbitrary_order_proof": True,
            "isolated_audit_witness": "见证/行运动/面积四越区纤维均匀轨道输运有限审计.json",
        },
        "definitions": {
            "age": "a=n-j-1", "anchor": "r(a)=max(2,a)", "rule": "k=i+j-H",
            "coordinates": "x=i-r, z=j-r-1, z>=x>=0",
            "fiber_uniform_transport": (
                "Delta_i k independent of z; Delta_j k independent of x"
            ),
            "bilinear_form": "H=omega(a)+alpha(a)x+beta(a)z+gamma(a)xz",
            "transport_parameters": "K=2r+1-omega, u=1-alpha, v=1-beta",
            "gap_increment": "Delta_g=Delta_i+Delta_j-gamma",
            "cohort": "L=max(0,n-a-r-1); k=K+v(L-1)+(u-gamma(L-1))x",
        },
        "arbitrary_order_theorems": {
            "fiber_uniform_transport_iff_age_wise_bilinear_H": True,
            "four_values_uniquely_recover_all_H_coefficients": True,
            "mixed_defect_is_gamma_times_rectangle_side_lengths": True,
            "gap_increment_has_minus_gamma_correction": True,
            "every_fixed_age_order_cohort_is_the_stated_arithmetic_multiset": True,
            "cohort_common_difference_can_depend_on_order": True,
            "finite_saved_target_obstruction_is_not_an_arbitrary_order_target_theorem": True,
            "actual_target_assignment_follows": False,
        },
        "classification_certificate": classification,
        "cohort_certificate": cohorts,
        "translation_certificate": translations,
        "summary": {
            "formula_orders": FORMULA_MAX_ORDER - 3,
            "formula_cohort_rows": cohorts["formula_cohort_rows"],
            "formula_overflow_positions": cohorts["formula_overflow_positions"],
            "direct_overflow_paths": cohorts["direct_overflow_paths"],
            "classification_positions_checked": classification["positions_checked"],
            "classification_unit_squares_checked": classification["unit_squares_checked"],
            "classification_rectangles_checked": classification["rectangles_checked"],
            "classification_nonzero_rectangles_checked": classification["nonzero_rectangles_checked"],
            "formula_total_translations": translations["formula_total_translations"],
            "direct_total_actual_translations": translations["direct_total_actual_translations"],
            "numeric_candidate_layer_shifts": [2, 5, 8],
            "finite_saved_target_audit_in_main_witness": False,
            "general_nonuniform_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def fits_capacity(values: list[int] | Counter[int], capacity: Counter[int]) -> bool:
    counts = values if isinstance(values, Counter) else Counter(values)
    return all(counts[key] <= capacity[key] for key in counts)


def explicit_low_order_completion() -> Parameters:
    """A genuinely nonuniform completion through order six, for the audit only."""
    return {0: (3, -1, 1, -1), 1: (5, 0, 0, 0), 2: (6, 0, 0, 0)}


def audit_assignment_rows(n: int, parameters: Parameters) -> list[dict]:
    rows = []
    for row in aors.overflow_records(n, direct=True):
        i, j, age = row["pair_i"], row["pair_j"], row["age"]
        require(age in parameters, (n, i, j, age))
        r = anchor(age)
        x, z = i - r, j - r - 1
        layer = layer_from_xz(age, x, z, parameters[age])
        K, u, v, gamma = parameters[age]
        alpha, beta, omega = 1 - u, 1 - v, 2 * r + 1 - K
        H = omega + alpha * x + beta * z + gamma * x * z
        require(layer == i + j - H, (n, i, j, age, layer, H))
        rows.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                     "cohort_x": x, "cohort_z": z,
                     "K_u_v_gamma": list(parameters[age]), "H_value": H,
                     "forced_layer": layer, "path_word": row["path_word"]})
    return rows


def arithmetic_triples_with_start(start: int, capacity: Counter[int]) -> list[list[int]]:
    """Exhaust all ordered AP triples by their necessarily supported middle term."""
    triples = []
    for middle in sorted(capacity):
        candidate = [start, middle, 2 * middle - start]
        if fits_capacity(candidate, capacity):
            triples.append(candidate)
    return triples


def enumerate_age_zero_candidates(residual: dict[int, Counter[int]]) -> list[dict]:
    """Exhaust age zero through orders 4--7 without a coefficient search box."""
    birth_layers = sorted(residual[4])
    require(birth_layers == [3], birth_layers)
    candidates = []
    for K in birth_layers:
        for first5 in sorted(residual[5]):
            for second5 in sorted(residual[5]):
                at5 = [first5, second5]
                if not fits_capacity(at5, residual[5]):
                    continue
                v, d1 = first5 - K, second5 - first5
                start6 = K + 2 * v
                for at6 in arithmetic_triples_with_start(start6, residual[6]):
                    d2 = at6[1] - at6[0]
                    gamma, u = d1 - d2, 2 * d1 - d2
                    parameters = (K, u, v, gamma)
                    require(cohort_layers(4, 0, parameters) == [K] and
                            cohort_layers(5, 0, parameters) == at5 and
                            cohort_layers(6, 0, parameters) == at6,
                            (parameters, at5, at6))
                    at7 = cohort_layers(7, 0, parameters)
                    excess = sorted(key for key in Counter(at7)
                                    if Counter(at7)[key] > residual[7][key])
                    candidates.append({
                        "K_u_v_gamma": list(parameters),
                        "order4_layers": [K], "order5_layers": at5,
                        "order6_layers": at6, "order7_layers": at7,
                        "fits_through_order6": True,
                        "fits_at_order7": not excess,
                        "order7_excess_layers": excess,
                    })
    require(len(candidates) == 5, candidates)
    require([row["K_u_v_gamma"] for row in candidates] == [
        [3, 0, 1, 0], [3, -1, 1, -1], [3, 2, 1, 1],
        [3, 1, 1, 0], [3, -1, 2, 0],
    ], candidates)
    require([row["fits_at_order7"] for row in candidates] ==
            [False, False, False, True, True], candidates)
    return candidates


def build_saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit finite saved-target audit; never called by build_analysis()."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    previous = aojr.saved_target_audit(path)
    residual = {int(n): Counter({layer: multiplicity
                                 for layer, multiplicity in rows})
                for n, rows in previous["residual_layers"].items()
                if 4 <= int(n) <= AUDIT_MAX_ORDER}
    expected = {
        4: Counter({3: 1}), 5: Counter({4: 2, 5: 1}),
        6: Counter({5: 3, 6: 2, 7: 1}),
        7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
    }
    require(residual == expected, residual)
    require([cohort_length(4, 0), cohort_length(5, 0), cohort_length(5, 1)] ==
            [1, 2, 1] and [cohort_length(6, a) for a in range(3)] == [3, 2, 1] and
            [cohort_length(7, a) for a in range(3)] == [4, 3, 2],
            "order 4--7 cohort lengths")

    candidates = enumerate_age_zero_candidates(residual)
    survivors = [row for row in candidates if row["fits_at_order7"]]
    require(len(survivors) == 2 and
            all(row["K_u_v_gamma"][3] == 0 for row in survivors), survivors)
    require(all(Counter(row["order5_layers"]) == Counter({4: 1, 5: 1}) and
                Counter(row["order7_layers"]) == Counter({6: 1, 7: 1, 8: 1, 9: 1})
                for row in survivors), survivors)

    # The surviving age-zero branches force K_1=4 at order five.  At order
    # seven the first age-one layer is K_1+2v_1, hence even.  Only layers 7,8
    # remain, so the first layer must be 8.  Its supported middle term is 7 or
    # 8, yielding [8,7,6] (6 is absent) or [8,8,8] (capacity two is exceeded).
    remainder5 = residual[5] - Counter(survivors[0]["order5_layers"])
    require(remainder5 == Counter({4: 1}), remainder5)
    K1 = 4
    remainder7 = residual[7] - Counter(survivors[0]["order7_layers"])
    require(remainder7 == Counter({7: 3, 8: 2}), remainder7)
    final_branches = []
    for first in sorted(remainder7):
        if (first - K1) % 2:
            final_branches.append({"order7_first_layer": first, "v1": None,
                                   "possible_by_parity": False,
                                   "failure": "first=K1+2v1 is even"})
            continue
        v1 = (first - K1) // 2
        for middle in sorted(remainder7):
            layers = [first, middle, 2 * middle - first]
            legal = fits_capacity(layers, remainder7)
            final_branches.append({
                "order7_first_layer": first, "v1": v1,
                "possible_by_parity": True, "order7_age1_layers": layers,
                "fits_remaining_capacity": legal,
                "failure": None if legal else (
                    "layer 6 is outside remaining support" if 6 in layers else
                    "three layers at 8 exceed remaining capacity two"
                ),
            })
    require(len(final_branches) == 3 and
            not any(row.get("fits_remaining_capacity") for row in final_branches),
            final_branches)

    completion = explicit_low_order_completion()
    require(completion[0][3] != 0, "explicit completion must be nonuniform")
    by_order = {n: audit_assignment_rows(n, completion) for n in range(4, 7)}
    for n, rows in by_order.items():
        require(Counter(row["forced_layer"] for row in rows) == residual[n],
                (n, rows, residual[n]))
    flat = [row for n in range(4, 7) for row in by_order[n]]
    require(len(flat) == 10 and len({row["path_word"] for row in flat}) == 10,
            "ten distinct actual paths")
    require(cohort_layers(5, 0, completion[0]) == [4, 4] and
            cohort_layers(6, 0, completion[0]) == [5, 6, 7] and
            cohort_layers(7, 0, completion[0]) == [6, 8, 10, 12],
            "new nonuniform completion and its order-seven failure")
    completion_certificate = {
        "name": "nonuniform_age_zero",
        "parameters_by_age": {str(age): list(completion[age])
                              for age in sorted(completion)},
        "orders_with_exact_residual_match": [4, 5, 6],
        "path_counts_by_order": {"4": 1, "5": 3, "6": 6},
        "total_actual_paths": 10,
        "nonzero_gamma_at_age0": -1,
        "layer_distributions": {str(n): integer_items(Counter(
            row["forced_layer"] for row in by_order[n])) for n in range(4, 7)},
    }
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-fiber-uniform-transport-finite-audit-round130-v1",
            "round": 130, "date": "2026-12-04",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "artificial_coefficient_bound_used": False,
            "finite_completion_constructed_through_order_6": True,
            "nonzero_gamma_completion_constructed_through_order_6": True,
            "minimum_saved_target_failure_order": 7,
            "fiber_uniform_transport_class_falsified_through_order_7": True,
            "general_nonuniform_rules_excluded": False,
            "general_nonseparable_rules_excluded": False,
            "arbitrary_order_completion_constructed": False,
            "saved_target_provenance_independently_recomputed": False,
            "actual_individual_target_exponents_identified": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "rule": "k=K+v(L-1)+(u-gamma(L-1))x; L=n-a-r(a)-1",
        "residual_layers": {str(n): integer_items(residual[n]) for n in sorted(residual)},
        "age_zero_candidate_exhaustion": {
            "method": (
                "order 4 gives K; order 5 enumerates supported ordered AP pairs; "
                "order 6 enumerates supported middle terms of AP triples; no parameter box"
            ),
            "candidates_through_order6": candidates,
            "candidate_count_through_order6": 5,
            "candidate_count_fitting_order7_individually": 2,
            "nonzero_gamma_candidates_die_at_order7": True,
            "only_round129_gamma_zero_orientations_survive_age_zero_at_order7": True,
        },
        "order7_parity_obstruction": {
            "forced_age1_birth_layer_K1": K1,
            "age1_order7_first_layer": "K1+2v1=4+2v1, hence even",
            "remaining_after_either_surviving_age0_branch": integer_items(remainder7),
            "exhaustive_first_and_middle_layer_branches": final_branches,
            "legal_age1_order7_cohort_exists": False,
            "age2_cannot_repair_an_already_impossible_age1_cohort": True,
        },
        "explicit_completion_through_order6": completion_certificate,
        "low_order_assignments": flat,
        "minimum_failure_order": 7,
        "failure_is_proved_by_capacity_and_parity_not_solver_status": True,
        "finite_enumeration_is_not_an_arbitrary_order_target_theorem": True,
        "actual_target_assignment_follows": False,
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
    return {"minimum_failure_order": rebuilt["minimum_failure_order"],
            "finite_completions_through_order6": 1,
            "paths_per_completion": 10,
            "age_zero_candidates_through_order6": 5,
            "original_problem_solved": rebuilt["metadata"]["original_problem_solved"]}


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
        print(json.dumps(build_saved_target_audit(args.target_audit),
                         ensure_ascii=False, indent=2))
    elif args.audit_output:
        write_new(build_saved_target_audit(), Path(args.audit_output))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
