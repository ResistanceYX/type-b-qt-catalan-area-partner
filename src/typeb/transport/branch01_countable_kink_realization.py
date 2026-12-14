"""Branch 01 round 055: countable kink bound and exact realization.

The arbitrary concave-function and arbitrary countable-set proofs are in this
round's theorem document.  Proof-derived coefficients, Cantor pairing and
one-sided derivative series are replayed directly.  Finite threshold families,
finite affine-line families and fixed secants are separately named audits.
No saved target, solver, witness fitting, or coefficient search is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

from . import branch01_compact_optimal_transversal as compact

require = compact.require
VerificationError = compact.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-countable-kink-realization.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "75da8a36262f7545ece625ffd2025759859c787cc74724827a8805fe0e67603f"
)


def canonical_bytes(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode()


def canonical_sha256(value) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def path_label(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def normalized_coefficient(index: int, threshold: Fraction) -> Fraction:
    """c_n=2^(-n)/(1+r_n), the uniform summable construction in the proof."""
    threshold = Fraction(threshold)
    require(type(index) is int and index >= 0 and threshold > 0,
            (index, threshold))
    return Fraction(1, 1 << index) / (1 + threshold)


def cantor_pair(index: int) -> tuple[int, int]:
    """Enumerate every positive integer pair, with repetitions of rationals."""
    require(type(index) is int and index >= 0, index)
    diagonal = (isqrt(8 * index + 1) - 1) // 2
    while (diagonal + 1) * (diagonal + 2) // 2 <= index:
        diagonal += 1
    while diagonal * (diagonal + 1) // 2 > index:
        diagonal -= 1
    offset = index - diagonal * (diagonal + 1) // 2
    return offset + 1, diagonal - offset + 1


def pairing_index(numerator: int, denominator: int) -> int:
    require(type(numerator) is int and type(denominator) is int
            and numerator >= 1 and denominator >= 1, (numerator, denominator))
    diagonal = numerator + denominator - 2
    return diagonal * (diagonal + 1) // 2 + numerator - 1


def dense_rational_certificate(numerator: int, denominator: int) -> dict:
    """Arbitrary positive p/q: an explicit positive contribution to its jump."""
    index = pairing_index(numerator, denominator)
    require(cantor_pair(index) == (numerator, denominator), "pairing inverse")
    threshold = Fraction(numerator, denominator)
    coefficient = normalized_coefficient(index, threshold)
    require(coefficient > 0, "positive rational mass")
    return {
        "numerator": numerator, "denominator": denominator,
        "pairing_index": index, "threshold": str(threshold),
        "jump_mass_lower_bound": str(coefficient),
        "strictly_positive_jump": True,
        "ordinary_derivative_at_nonthresholds": True,
        "infinite_set_enumerated": False,
    }


def normalized_tail_certificate(start: int) -> dict:
    """Both residual series are at most sum_{n>=start}2^(-n)."""
    require(type(start) is int and start >= 0, start)
    bound = Fraction(2, 1 << start)
    return {
        "tail_start": start,
        "coefficient_tail_upper_bound": str(bound),
        "threshold_weighted_tail_upper_bound": str(bound),
        "majorant": "2^(-n)",
        "infinite_tail_numerically_summed": False,
    }


def geometric_kink_certificate(q: Fraction, index: int) -> dict:
    """For r_n=q^(-n), the unique mass at r_N is exact for every N>=0."""
    q = Fraction(q)
    require(q > 1 and type(index) is int and index >= 0, (q, index))
    threshold = q ** (-index)
    coefficient = normalized_coefficient(index, threshold)
    right = sum((normalized_coefficient(n, q ** (-n))
                 for n in range(index)), Fraction(0))
    left = right + coefficient
    require(left - right == coefficient > 0, "geometric kink")
    return {
        "q": str(q), "index": index, "threshold": str(threshold),
        "right_derivative": str(right), "left_derivative": str(left),
        "jump_mass": str(coefficient),
        "breakpoints_accumulate_at_zero": True,
        "base_right_derivative_formula": "sum_{n>=0}c_n<=2",
        "infinite_set_enumerated": False,
    }


def unbounded_kink_certificate(threshold: int) -> dict:
    """For r_n=n+1, arbitrary positive integer thresholds retain ell-one data."""
    require(type(threshold) is int and threshold >= 1, threshold)
    index = threshold - 1
    r = Fraction(threshold)
    coefficient = normalized_coefficient(index, r)
    right = sum((normalized_coefficient(n, Fraction(n + 1))
                 for n in range(index)), Fraction(0))
    require(coefficient > 0, "unbounded kink")
    return {
        "index": index, "threshold": str(r),
        "right_derivative": str(right),
        "left_derivative": str(right + coefficient),
        "jump_mass": str(coefficient),
        "threshold_set_unbounded": True,
        "weighted_coefficient_series_still_bounded_by_two": True,
        "infinite_set_enumerated": False,
    }


def proof_series_value(thresholds, coefficients, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(time >= 0 and len(thresholds) == len(coefficients), time)
    return (sum(coefficients, Fraction(0))
            + sum((c * min(time, Fraction(r))
                   for r, c in zip(thresholds, coefficients)), Fraction(0)))


def direct_pair_subset_value(thresholds, coefficients, time: Fraction) -> tuple[Fraction, int]:
    """Finite-target binary optimization over all left/right transversals."""
    time = Fraction(time)
    require(time >= 0 and len(thresholds) == len(coefficients), time)
    values = []
    for mask in range(1 << len(thresholds)):
        total = Fraction(0)
        for index, (r, c) in enumerate(zip(thresholds, coefficients)):
            total += (1 + (Fraction(r) if mask & (1 << index) else time)) * c
        values.append(total)
    optimum = min(values)
    return optimum, values.count(optimum)


def right_derivative_series(thresholds, coefficients, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(time >= 0 and len(thresholds) == len(coefficients), time)
    return sum((c for r, c in zip(thresholds, coefficients)
                if Fraction(r) > time), Fraction(0))


def left_derivative_series(thresholds, coefficients, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(time > 0 and len(thresholds) == len(coefficients), time)
    return sum((c for r, c in zip(thresholds, coefficients)
                if Fraction(r) >= time), Fraction(0))


def rational_between(lower: Fraction, upper: Fraction) -> Fraction:
    """A deterministic rational in (lower,upper), used only when lower<upper."""
    lower, upper = Fraction(lower), Fraction(upper)
    require(lower < upper, (lower, upper))
    denominator = 1
    while True:
        numerator = lower * denominator // 1 + 1
        candidate = Fraction(numerator, denominator)
        if candidate < upper:
            require(candidate > lower, "rational separator")
            return candidate
        denominator *= 2


def threshold_families() -> tuple[tuple[Fraction, ...], ...]:
    candidates = tuple(map(Fraction, ("1/4", "1/2", "1", "2", "4")))
    families = [()]
    for mask in range(1, 1 << len(candidates)):
        family = tuple(candidates[i] for i in range(len(candidates))
                       if mask & (1 << i))
        families.extend((family, family[::-1]))
    families.extend((
        (Fraction(1, 2), Fraction(1, 2), Fraction(2)),
        (Fraction(1, 100), Fraction(100), Fraction(1000)),
        (Fraction(3), Fraction(1, 3), Fraction(3), Fraction(1)),
    ))
    return tuple(families)


def secant_steps(thresholds, time: Fraction) -> tuple[Fraction, Fraction | None]:
    """Fixed local secants after the finite targets have been named."""
    higher = [Fraction(r) - time for r in thresholds if Fraction(r) > time]
    right = min([Fraction(1, 7)] + [distance / 3 for distance in higher])
    if time == 0:
        return right, None
    lower = [time - Fraction(r) for r in thresholds if Fraction(r) < time]
    left = min([time / 3] + [distance / 3 for distance in lower])
    return right, left


def finite_threshold_audit() -> dict:
    """Exhaustively named finite targets; not a proof for infinite series."""
    counts = {
        "threshold_family_count": 0,
        "empty_threshold_family_count": 0,
        "repeated_threshold_family_count": 0,
        "pair_edge_total": 0,
        "distinct_threshold_total": 0,
        "weighted_norm_bound_check_count": 0,
        "binary_transversal_total": 0,
        "unique_base_optimum_check_count": 0,
        "value_check_count": 0,
        "right_secant_check_count": 0,
        "left_secant_check_count": 0,
        "base_right_derivative_check_count": 0,
        "kink_membership_check_count": 0,
        "kink_time_count": 0,
        "smooth_time_count": 0,
        "repeated_mass_check_count": 0,
        "rational_separator_count": 0,
        "separator_order_check_count": 0,
        "finite_core_kink_bound_check_count": 0,
        "violation_count": 0,
    }
    for thresholds in threshold_families():
        thresholds = tuple(map(Fraction, thresholds))
        coefficients = tuple(normalized_coefficient(n, r)
                             for n, r in enumerate(thresholds))
        distinct = sorted(set(thresholds))
        counts["threshold_family_count"] += 1
        counts["empty_threshold_family_count"] += not thresholds
        counts["repeated_threshold_family_count"] += len(distinct) < len(thresholds)
        counts["pair_edge_total"] += len(thresholds)
        counts["distinct_threshold_total"] += len(distinct)
        require(sum(coefficients, Fraction(0)) <= 2
                and sum((r * c for r, c in zip(thresholds, coefficients)),
                        Fraction(0)) <= 2, "summability bounds")
        counts["weighted_norm_bound_check_count"] += 1
        counts["binary_transversal_total"] += 1 << len(thresholds)
        base_value, base_minimizers = direct_pair_subset_value(
            thresholds, coefficients, Fraction(0))
        require(base_value == sum(coefficients, Fraction(0))
                and base_minimizers == 1, "unique all-left base optimum")
        counts["unique_base_optimum_check_count"] += 1
        require(right_derivative_series(thresholds, coefficients, 0)
                == sum(coefficients, Fraction(0)), "finite base right derivative")
        counts["base_right_derivative_check_count"] += 1

        times = {Fraction(0), Fraction(1, 8), Fraction(1, 3), Fraction(3, 4),
                 Fraction(5, 4), Fraction(3), Fraction(6)}
        for r in thresholds:
            times.update((r, r / 2, 3 * r / 2))
        for time in sorted(times):
            direct, _ = direct_pair_subset_value(thresholds, coefficients, time)
            series = proof_series_value(thresholds, coefficients, time)
            require(direct == series, (thresholds, time, "series value"))
            counts["value_check_count"] += 1
            right = right_derivative_series(thresholds, coefficients, time)
            right_step, left_step = secant_steps(thresholds, time)
            right_secant = (proof_series_value(
                thresholds, coefficients, time + right_step) - series) / right_step
            require(right_secant == right, (thresholds, time, "right secant"))
            counts["right_secant_check_count"] += 1
            if time > 0:
                left = left_derivative_series(thresholds, coefficients, time)
                left_secant = (series - proof_series_value(
                    thresholds, coefficients, time - left_step)) / left_step
                require(left_secant == left, (thresholds, time, "left secant"))
                counts["left_secant_check_count"] += 1
                mass = sum((c for r, c in zip(thresholds, coefficients) if r == time),
                           Fraction(0))
                is_kink = left != right
                require(is_kink == (time in distinct), (thresholds, time, "membership"))
                require(left - right == mass, (thresholds, time, "jump mass"))
                require(is_kink == (mass > 0), "positive mass iff kink")
                counts["kink_membership_check_count"] += 1
                counts["kink_time_count" if is_kink else "smooth_time_count"] += 1
                if len([r for r in thresholds if r == time]) > 1:
                    counts["repeated_mass_check_count"] += 1

        separators = {}
        for x in distinct:
            right = right_derivative_series(thresholds, coefficients, x)
            left = left_derivative_series(thresholds, coefficients, x)
            q = rational_between(right, left)
            require(right < q < left, "separator location")
            separators[x] = q
            counts["rational_separator_count"] += 1
        for x, y in itertools.combinations(distinct, 2):
            right_x = right_derivative_series(thresholds, coefficients, x)
            left_y = left_derivative_series(thresholds, coefficients, y)
            require(right_x >= left_y and separators[x] > separators[y],
                    (thresholds, x, y, "disjoint slope intervals"))
            counts["separator_order_check_count"] += 1
        require(len(distinct) <= (1 << len(thresholds)) - 1,
                "finite-core kink bound on pair model")
        counts["finite_core_kink_bound_check_count"] += 1
    counts.update({
        "candidate_subset_universe": ["1/4", "1/2", "1", "2", "4"],
        "subset_and_reverse_families": True,
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def line_envelope_value(lines, time: Fraction) -> Fraction:
    time = Fraction(time)
    require(time >= 0 and lines, time)
    return min(Fraction(intercept) + Fraction(slope) * time
               for intercept, slope in lines)


def affine_line_families() -> tuple[tuple[tuple[int, int], ...], ...]:
    # The grid includes (0,3),(1,1),(4,0), whose two-kink lower envelope
    # demonstrates the general m-1 upper bound without searching for it.
    lines = tuple((intercept, slope) for intercept in (0, 1, 4)
                  for slope in (0, 1, 3))
    return tuple(family for size in (1, 2, 3)
                 for family in itertools.product(lines, repeat=size))


def line_intersection_candidates(lines) -> tuple[Fraction, ...]:
    candidates = set()
    for first, second in itertools.combinations(lines, 2):
        b1, s1 = map(Fraction, first)
        b2, s2 = map(Fraction, second)
        if s1 != s2:
            time = (b2 - b1) / (s1 - s2)
            require(b1 + s1 * time == b2 + s2 * time, "line intersection")
            if time > 0:
                candidates.add(time)
    return tuple(sorted(candidates))


def active_line_derivatives(lines, time: Fraction) -> tuple[Fraction, Fraction]:
    time = Fraction(time)
    require(time > 0, time)
    values = [Fraction(b) + Fraction(s) * time for b, s in lines]
    optimum = min(values)
    slopes = [Fraction(s) for (_, s), value in zip(lines, values)
              if value == optimum]
    return min(slopes), max(slopes)


def finite_line_envelope_audit() -> dict:
    """Finite lower envelopes audit the m-line bound and rational separators."""
    counts = {
        "line_family_count": 0,
        "line_total": 0,
        "intersection_candidate_count": 0,
        "candidate_value_check_count": 0,
        "candidate_right_secant_check_count": 0,
        "candidate_left_secant_check_count": 0,
        "true_kink_count": 0,
        "smooth_candidate_count": 0,
        "noncandidate_smooth_check_count": 0,
        "line_kink_bound_check_count": 0,
        "line_separator_count": 0,
        "line_separator_order_check_count": 0,
        "maximum_kinks_in_three_line_family": 0,
        "families_attaining_line_bound_count": 0,
        "violation_count": 0,
    }
    for lines in affine_line_families():
        counts["line_family_count"] += 1
        counts["line_total"] += len(lines)
        candidates = line_intersection_candidates(lines)
        counts["intersection_candidate_count"] += len(candidates)
        kinks = []
        for index, time in enumerate(candidates):
            value = line_envelope_value(lines, time)
            active_values = [Fraction(b) + Fraction(s) * time for b, s in lines]
            require(min(active_values) == value, "candidate value")
            counts["candidate_value_check_count"] += 1
            right, left = active_line_derivatives(lines, time)
            higher = candidates[index + 1:]
            right_step = min([Fraction(1, 7)]
                             + [(r - time) / 3 for r in higher])
            right_secant = (line_envelope_value(lines, time + right_step)
                            - value) / right_step
            require(right_secant == right, (lines, time, "line right secant"))
            counts["candidate_right_secant_check_count"] += 1
            lower = candidates[:index]
            left_step = min([time / 3]
                            + [(time - r) / 3 for r in lower])
            left_secant = (value - line_envelope_value(
                lines, time - left_step)) / left_step
            require(left_secant == left, (lines, time, "line left secant"))
            counts["candidate_left_secant_check_count"] += 1
            if left > right:
                kinks.append(time)
                counts["true_kink_count"] += 1
            else:
                require(left == right, "concave one-sided slope order")
                counts["smooth_candidate_count"] += 1
        for time in (Fraction(1, 3), Fraction(1), Fraction(5, 2)):
            if time not in candidates:
                right, left = active_line_derivatives(lines, time)
                require(right == left, (lines, time, "noncandidate smooth"))
                counts["noncandidate_smooth_check_count"] += 1
        require(len(kinks) <= len(lines) - 1, (lines, kinks, "m-1 bound"))
        counts["line_kink_bound_check_count"] += 1
        if len(lines) == 3:
            counts["maximum_kinks_in_three_line_family"] = max(
                counts["maximum_kinks_in_three_line_family"], len(kinks))
        counts["families_attaining_line_bound_count"] += len(kinks) == len(lines) - 1
        separators = []
        for time in kinks:
            right, left = active_line_derivatives(lines, time)
            q = rational_between(right, left)
            require(right < q < left, "line separator")
            separators.append(q)
            counts["line_separator_count"] += 1
        for i in range(len(kinks)):
            for j in range(i + 1, len(kinks)):
                right_x, _ = active_line_derivatives(lines, kinks[i])
                _, left_y = active_line_derivatives(lines, kinks[j])
                require(right_x >= left_y and separators[i] > separators[j],
                        "line separator order")
                counts["line_separator_order_check_count"] += 1
    require(counts["line_family_count"] == 819
            and counts["maximum_kinks_in_three_line_family"] == 2, counts)
    counts.update({
        "line_sizes": [1, 2, 3],
        "intercepts": [0, 1, 4], "slopes": [0, 1, 3],
        "sharp_three_line_example": [[0, 3], [1, 1], [4, 0]],
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def symbolic_countable_realization_audit() -> dict:
    """Symbolic certificates only; no infinite set or series is enumerated."""
    dense_parameters = ((1, 1), (1, 2), (2, 1), (3, 5), (5, 3), (7, 2))
    dense_rows = [dense_rational_certificate(*pair) for pair in dense_parameters]
    prefix_size = 64
    coefficient_prefix = Fraction(0)
    weighted_prefix = Fraction(0)
    for index in range(prefix_size):
        pair = cantor_pair(index)
        require(pairing_index(*pair) == index, "dense prefix inverse")
        threshold = Fraction(*pair)
        coefficient = normalized_coefficient(index, threshold)
        coefficient_prefix += coefficient
        weighted_prefix += threshold * coefficient
        require(0 < coefficient <= Fraction(1, 1 << index)
                and 0 < threshold * coefficient <= Fraction(1, 1 << index),
                "normalized majorants")
    require(coefficient_prefix < 2 and weighted_prefix < 2, "dense prefix bounds")
    tail_rows = [normalized_tail_certificate(start)
                 for start in (0, 1, 5, 12, 24)]
    geometric_rows = [geometric_kink_certificate(*values) for values in (
        (Fraction(2), 0), (Fraction(2), 4), (Fraction(3, 2), 2),
        (Fraction(5), 3), (Fraction(4, 3), 5),
    )]
    unbounded_rows = [unbounded_kink_certificate(value)
                      for value in (1, 2, 7, 31)]
    require(all(Fraction(row["jump_mass_lower_bound"]) > 0
                for row in dense_rows), "dense positive jumps")
    require(all(Fraction(row["jump_mass"]) > 0
                for row in geometric_rows + unbounded_rows), "symbolic kinks")
    return {
        "arbitrary_countable_positive_real_set": True,
        "coefficient_rule": "c_n=2^(-n)/(1+r_n)",
        "summability_bounds": "sum c_n<=2 and sum r_n*c_n<=2",
        "right_derivative_rule": "sum_{r_n>t}c_n",
        "left_derivative_rule": "sum_{r_n>=t}c_n",
        "jump_rule": "sum_{r_n=t}c_n",
        "exact_kink_set_equals_prescribed_range": True,
        "dense_rational_certificate_count": len(dense_rows),
        "dense_rational_certificates": dense_rows,
        "dense_pair_prefix_size": prefix_size,
        "dense_prefix_coefficient_sum": str(coefficient_prefix),
        "dense_prefix_threshold_weighted_sum": str(weighted_prefix),
        "dense_range_proof": "Cantor pairing covers every positive integer pair",
        "positive_irrational_points_are_differentiable": True,
        "affine_on_some_nonempty_open_interval": False,
        "tail_certificate_count": len(tail_rows),
        "tail_certificates": tail_rows,
        "geometric_certificate_count": len(geometric_rows),
        "maximum_geometric_index": max(row["index"] for row in geometric_rows),
        "geometric_certificates": geometric_rows,
        "unbounded_certificate_count": len(unbounded_rows),
        "unbounded_certificates": unbounded_rows,
        "infinite_sets_enumerated": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_threshold_audit()
    lines = finite_line_envelope_audit()
    symbolic = symbolic_countable_realization_audit()
    return {
        "countable_kink_bound": {
            "arbitrary_nonempty_ground_set": True,
            "finite_actual_edges": True,
            "base_weights_and_direction_nonnegative_ell_one": True,
            "value_finite_concave_nondecreasing_on_nonnegative_ray": True,
            "interior_kink_set_at_most_countable": True,
            "rational_separator_proof": True,
            "finite_essential_basis_line_count_bound": "kink_count<=m-1 for m minimal cores",
            "uncountable_kink_set_possible": False,
        },
        "countable_kink_realization": {
            "every_countable_positive_real_set_realized_exactly": True,
            "all_actual_edges_have_size_two": True,
            "base_weights_and_direction_are_ell_one": True,
            "base_optimum_unique_for_nonempty_threshold_family": True,
            "left_and_right_derivative_series_proved": True,
            "no_extra_kinks_at_accumulation_points_outside_prescribed_set": True,
            "dense_positive_rationals_realizable": True,
            "unbounded_thresholds_realizable_with_ell_one_data": True,
            "arbitrary_concave_function_representation_claimed": False,
            "infinite_essential_basis_claimed_necessary": False,
        },
        "finite_threshold_audit": finite,
        "finite_line_envelope_audit": lines,
        "symbolic_countable_realization_audit": symbolic,
        "scope": {
            "finite_enumeration_replaces_general_proof": False,
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "complete_optimal_set_horizon_stability_classification": False,
            "nonaffine_eventual_rank_classified": False,
            "other_infinite_root_growth_scales_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": (finite["violation_count"] + lines["violation_count"]
                            + symbolic["violation_count"]),
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.countable-kink-realization.witness.v1",
        "round": 55, "claim_ids": ["B01-T151", "B01-T152"],
        "claims": [
            "Every finite real-valued concave function has at most countably many interior kinks, by choosing rational separators between its finite left and right derivatives and using disjoint slope intervals. Consequently, every nonnegative ell-one transversal ray has this countable bound. With a finite essential basis and m minimal transversal cores, the lower envelope of the m associated affine lines has at most m-1 genuine kinks because each line's active set is convex. No uncountable kink set is possible.",
            "For every countable S contained in the positive reals, enumerate positive thresholds r_n with range S and set c_n=2^(-n)/(1+r_n). On disjoint pair edges use base costs c_n,(1+r_n)c_n and direction costs c_n,0. Both base weights and direction are ell-one, the base optimum is the unique all-left transversal for nonempty S, and the ray value is A+sum c_n*min(t,r_n). Summable domination proves right derivative sum_{r_n>t}c_n and left derivative sum_{r_n>=t}c_n, so the kink gap is sum_{r_n=t}c_n and the exact kink set is S, including repetitions. Dense positive rationals therefore give kinks in every open interval while every positive irrational remains differentiable; unbounded and positive-accumulating threshold sets are also covered.",
        ],
        "main_module": "src/typeb/transport/branch01_countable_kink_realization.py",
        "independent_verifier": "测试/只读分支01第055轮可数折点实现验证.py",
        "theorem": "文档/分支01/定理/横超射线值的可数折点谱与任意实现.md",
        "previous_round_witness": "见证/运输/branch01-finite-core-piecewise-value.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived normalized coefficients, Cantor pairing, derivative series and rational separators are constructed. Finite threshold families, affine-line families and fixed secants are separately named audits. Infinite sets are not enumerated. No saved target, solver, witness fitting, or coefficient search is used; arbitrary concave functions and arbitrary countable positive real sets remain covered by the general proofs.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"]
            == "typeb.branch01.countable-kink-realization.witness.v1", "schema")
    require(payload["round"] == 55
            and payload["claim_ids"] == ["B01-T151", "B01-T152"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 55, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "threshold_family_count": payload["result"]["finite_threshold_audit"][
            "threshold_family_count"],
        "line_family_count": payload["result"]["finite_line_envelope_audit"][
            "line_family_count"],
        "dense_rational_certificate_count": payload["result"][
            "symbolic_countable_realization_audit"]["dense_rational_certificate_count"],
    }


def write_unique_witness(path: Path = WITNESS) -> dict:
    require(not path.exists(), ("unique witness already exists", str(path)))
    payload = witness_payload(build_audit())
    raw = (json.dumps(payload, ensure_ascii=False, indent=2,
                      sort_keys=True) + "\n").encode()
    with path.open("xb") as stream:
        stream.write(raw)
    return {"status": "written", "witness": path_label(path),
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "result_sha256": canonical_sha256(payload["result"])}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.verify + args.audit_json + args.write_witness == 1,
            "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False, indent=2, sort_keys=True))
    elif args.write_witness:
        print(json.dumps(write_unique_witness(args.witness), ensure_ascii=False,
                         sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
