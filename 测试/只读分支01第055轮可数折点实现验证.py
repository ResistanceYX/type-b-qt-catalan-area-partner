"""Independent standard-library verification for branch 01 round 055.

Independent diagonal-walk pairing, direct per-edge minima, midpoint rational
separators and separately computed affine envelopes are used.  Normal
build_audit reads no repository file.  Only --verify reads a witness.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-countable-kink-realization.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "75da8a36262f7545ece625ffd2025759859c787cc74724827a8805fe0e67603f"
)


class VerificationError(RuntimeError):
    pass


def require(condition, detail):
    if not condition:
        raise VerificationError(detail)


def canonical_bytes(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode()


def canonical_sha256(value):
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def path_label(path):
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def normalized_coefficient(index, threshold):
    threshold = Fraction(threshold)
    require(type(index) is int and index >= 0 and threshold > 0,
            (index, threshold))
    return Fraction(1, 2 ** index) / (threshold + 1)


def independent_cantor_pair(index):
    """Walk diagonals directly instead of using an integer-square-root seed."""
    require(type(index) is int and index >= 0, index)
    diagonal = 0
    start = 0
    length = 1
    while index >= start + length:
        start += length
        diagonal += 1
        length += 1
    offset = index - start
    return 1 + offset, length - offset


def pairing_index(numerator, denominator):
    require(type(numerator) is int and type(denominator) is int
            and numerator > 0 and denominator > 0, (numerator, denominator))
    side = numerator + denominator - 2
    return (side * (side + 1)) // 2 + numerator - 1


def dense_rational_certificate(numerator, denominator):
    index = pairing_index(numerator, denominator)
    require(independent_cantor_pair(index) == (numerator, denominator),
            "independent pairing inverse")
    threshold = Fraction(numerator) / Fraction(denominator)
    coefficient = normalized_coefficient(index, threshold)
    require(coefficient > 0, "positive rational jump")
    return {
        "numerator": numerator, "denominator": denominator,
        "pairing_index": index, "threshold": str(threshold),
        "jump_mass_lower_bound": str(coefficient),
        "strictly_positive_jump": True,
        "ordinary_derivative_at_nonthresholds": True,
        "infinite_set_enumerated": False,
    }


def normalized_tail_certificate(start):
    require(type(start) is int and start >= 0, start)
    bound = Fraction(2) if start == 0 else Fraction(1, 2 ** (start - 1))
    return {
        "tail_start": start,
        "coefficient_tail_upper_bound": str(bound),
        "threshold_weighted_tail_upper_bound": str(bound),
        "majorant": "2^(-n)",
        "infinite_tail_numerically_summed": False,
    }


def geometric_kink_certificate(q, index):
    q = Fraction(q)
    require(q > 1 and type(index) is int and index >= 0, (q, index))
    right = Fraction(0)
    for n in range(index):
        right += normalized_coefficient(n, q ** (-n))
    threshold = q ** (-index)
    jump = normalized_coefficient(index, threshold)
    require(jump > 0, "independent geometric jump")
    return {
        "q": str(q), "index": index, "threshold": str(threshold),
        "right_derivative": str(right), "left_derivative": str(right + jump),
        "jump_mass": str(jump),
        "breakpoints_accumulate_at_zero": True,
        "base_right_derivative_formula": "sum_{n>=0}c_n<=2",
        "infinite_set_enumerated": False,
    }


def unbounded_kink_certificate(threshold):
    require(type(threshold) is int and threshold >= 1, threshold)
    index = threshold - 1
    right = Fraction(0)
    for n in range(index):
        right += normalized_coefficient(n, Fraction(n + 1))
    jump = normalized_coefficient(index, Fraction(threshold))
    require(jump > 0, "independent unbounded jump")
    return {
        "index": index, "threshold": str(threshold),
        "right_derivative": str(right),
        "left_derivative": str(right + jump),
        "jump_mass": str(jump),
        "threshold_set_unbounded": True,
        "weighted_coefficient_series_still_bounded_by_two": True,
        "infinite_set_enumerated": False,
    }


def independent_series_value(thresholds, coefficients, time):
    time = Fraction(time)
    require(time >= 0 and len(thresholds) == len(coefficients), time)
    total = sum(coefficients, Fraction(0))
    for r, c in zip(thresholds, coefficients):
        total += c * (time if time < r else r)
    return total


def independent_per_edge_value(thresholds, coefficients, time):
    """Independent finite optimization: minimize each disjoint pair directly."""
    time = Fraction(time)
    require(time >= 0 and len(thresholds) == len(coefficients), time)
    total = Fraction(0)
    for r, c in zip(thresholds, coefficients):
        left = (1 + time) * c
        right = (1 + r) * c
        total += left if left <= right else right
    return total


def right_derivative_series(thresholds, coefficients, time):
    time = Fraction(time)
    require(time >= 0 and len(thresholds) == len(coefficients), time)
    result = Fraction(0)
    for r, c in zip(thresholds, coefficients):
        if time < r:
            result += c
    return result


def left_derivative_series(thresholds, coefficients, time):
    time = Fraction(time)
    require(time > 0 and len(thresholds) == len(coefficients), time)
    result = Fraction(0)
    for r, c in zip(thresholds, coefficients):
        if time <= r:
            result += c
    return result


def rational_between(lower, upper):
    """The midpoint is an independent rational separator."""
    lower, upper = Fraction(lower), Fraction(upper)
    require(lower < upper, (lower, upper))
    return lower + (upper - lower) / 2


def threshold_families():
    candidates = tuple(Fraction(x) for x in ("1/4", "1/2", "1", "2", "4"))
    result = [()]
    for bits in range(1, 32):
        row = tuple(candidates[i] for i in range(5) if bits & (1 << i))
        result.append(row)
        result.append(row[::-1])
    result += [
        (Fraction(1, 2), Fraction(1, 2), Fraction(2)),
        (Fraction(1, 100), Fraction(100), Fraction(1000)),
        (Fraction(3), Fraction(1, 3), Fraction(3), Fraction(1)),
    ]
    return tuple(result)


def independent_secant_steps(thresholds, time):
    higher = [r - time for r in thresholds if r > time]
    right = min([Fraction(1, 11)] + [d / 4 for d in higher])
    if time == 0:
        return right, None
    lower = [time - r for r in thresholds if r < time]
    left = min([time / 4] + [d / 4 for d in lower])
    return right, left


def finite_threshold_audit():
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
        coefficients = tuple(normalized_coefficient(i, r)
                             for i, r in enumerate(thresholds))
        distinct = sorted(set(thresholds))
        counts["threshold_family_count"] += 1
        counts["empty_threshold_family_count"] += not thresholds
        counts["repeated_threshold_family_count"] += len(distinct) < len(thresholds)
        counts["pair_edge_total"] += len(thresholds)
        counts["distinct_threshold_total"] += len(distinct)
        require(sum(coefficients, Fraction(0)) <= 2
                and sum((r * c for r, c in zip(thresholds, coefficients)),
                        Fraction(0)) <= 2, "independent summability")
        counts["weighted_norm_bound_check_count"] += 1
        counts["binary_transversal_total"] += 2 ** len(thresholds)
        base = independent_per_edge_value(thresholds, coefficients, 0)
        require(base == sum(coefficients, Fraction(0))
                and all(r * c > 0 for r, c in zip(thresholds, coefficients)),
                "independent unique base")
        counts["unique_base_optimum_check_count"] += 1
        require(right_derivative_series(thresholds, coefficients, 0) == base,
                "independent base derivative")
        counts["base_right_derivative_check_count"] += 1
        times = {Fraction(0), Fraction(1, 8), Fraction(1, 3), Fraction(3, 4),
                 Fraction(5, 4), Fraction(3), Fraction(6)}
        for r in thresholds:
            times |= {r, r / 2, r + r / 2}
        for time in sorted(times):
            value = independent_series_value(thresholds, coefficients, time)
            require(value == independent_per_edge_value(
                thresholds, coefficients, time), "independent value")
            counts["value_check_count"] += 1
            right = right_derivative_series(thresholds, coefficients, time)
            right_step, left_step = independent_secant_steps(thresholds, time)
            quotient = (independent_series_value(
                thresholds, coefficients, time + right_step) - value) / right_step
            require(quotient == right, "independent right secant")
            counts["right_secant_check_count"] += 1
            if time > 0:
                left = left_derivative_series(thresholds, coefficients, time)
                quotient = (value - independent_series_value(
                    thresholds, coefficients, time - left_step)) / left_step
                require(quotient == left, "independent left secant")
                counts["left_secant_check_count"] += 1
                mass = sum((c for r, c in zip(thresholds, coefficients)
                            if r == time), Fraction(0))
                kink = left > right
                require(kink == (time in distinct), "independent kink membership")
                require(left - right == mass and (mass > 0) == kink,
                        "independent jump mass")
                counts["kink_membership_check_count"] += 1
                counts["kink_time_count" if kink else "smooth_time_count"] += 1
                if sum(r == time for r in thresholds) > 1:
                    counts["repeated_mass_check_count"] += 1
        separators = {}
        for x in distinct:
            right = right_derivative_series(thresholds, coefficients, x)
            left = left_derivative_series(thresholds, coefficients, x)
            separator = rational_between(right, left)
            require(right < separator < left, "independent separator")
            separators[x] = separator
            counts["rational_separator_count"] += 1
        for x, y in itertools.combinations(distinct, 2):
            require(right_derivative_series(thresholds, coefficients, x)
                    >= left_derivative_series(thresholds, coefficients, y)
                    and separators[x] > separators[y], "independent separator order")
            counts["separator_order_check_count"] += 1
        require(len(distinct) <= 2 ** len(thresholds) - 1,
                "independent finite-core kink bound")
        counts["finite_core_kink_bound_check_count"] += 1
    counts.update({
        "candidate_subset_universe": ["1/4", "1/2", "1", "2", "4"],
        "subset_and_reverse_families": True,
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def independent_line_value(lines, time):
    time = Fraction(time)
    require(time >= 0 and lines, time)
    values = []
    for intercept, slope in lines:
        values.append(Fraction(intercept) + Fraction(slope) * time)
    return min(values)


def independent_line_families():
    grid = [(intercept, slope) for intercept in (0, 1, 4)
            for slope in (0, 1, 3)]
    families = []
    for size in (1, 2, 3):
        families.extend(itertools.product(grid, repeat=size))
    return tuple(families)


def independent_intersections(lines):
    result = set()
    for i in range(len(lines)):
        b1, s1 = map(Fraction, lines[i])
        for j in range(i + 1, len(lines)):
            b2, s2 = map(Fraction, lines[j])
            if s1 == s2:
                continue
            crossing = (b2 - b1) / (s1 - s2)
            require(b1 + s1 * crossing == b2 + s2 * crossing,
                    "independent intersection")
            if crossing > 0:
                result.add(crossing)
    return tuple(sorted(result))


def independent_active_slopes(lines, time):
    time = Fraction(time)
    require(time > 0, time)
    optimum = independent_line_value(lines, time)
    active = []
    for intercept, slope in lines:
        if Fraction(intercept) + Fraction(slope) * time == optimum:
            active.append(Fraction(slope))
    return min(active), max(active)


def finite_line_envelope_audit():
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
    sharp_example = ((0, 3), (1, 1), (4, 0))
    sharp_seen = False
    for lines in independent_line_families():
        counts["line_family_count"] += 1
        counts["line_total"] += len(lines)
        candidates = independent_intersections(lines)
        counts["intersection_candidate_count"] += len(candidates)
        kinks = []
        for index, time in enumerate(candidates):
            value = independent_line_value(lines, time)
            counts["candidate_value_check_count"] += 1
            right, left = independent_active_slopes(lines, time)
            later = candidates[index + 1:]
            right_step = min([Fraction(1, 11)]
                             + [(other - time) / 4 for other in later])
            quotient = (independent_line_value(lines, time + right_step) - value)
            quotient /= right_step
            require(quotient == right, "independent line right secant")
            counts["candidate_right_secant_check_count"] += 1
            earlier = candidates[:index]
            left_step = min([time / 4]
                            + [(time - other) / 4 for other in earlier])
            quotient = value - independent_line_value(lines, time - left_step)
            quotient /= left_step
            require(quotient == left, "independent line left secant")
            counts["candidate_left_secant_check_count"] += 1
            if left > right:
                kinks.append(time)
                counts["true_kink_count"] += 1
            else:
                require(left == right, "independent concave slope order")
                counts["smooth_candidate_count"] += 1
        for time in (Fraction(1, 3), Fraction(1), Fraction(5, 2)):
            if time not in candidates:
                right, left = independent_active_slopes(lines, time)
                require(right == left, "independent noncandidate smooth")
                counts["noncandidate_smooth_check_count"] += 1
        require(len(kinks) <= len(lines) - 1, "independent m-1 bound")
        counts["line_kink_bound_check_count"] += 1
        if len(lines) == 3:
            counts["maximum_kinks_in_three_line_family"] = max(
                counts["maximum_kinks_in_three_line_family"], len(kinks))
        counts["families_attaining_line_bound_count"] += len(kinks) == len(lines) - 1
        separators = []
        for time in kinks:
            right, left = independent_active_slopes(lines, time)
            separator = rational_between(right, left)
            require(right < separator < left, "independent line separator")
            separators.append(separator)
            counts["line_separator_count"] += 1
        for i in range(len(kinks)):
            for j in range(i + 1, len(kinks)):
                right_x, _ = independent_active_slopes(lines, kinks[i])
                _, left_y = independent_active_slopes(lines, kinks[j])
                require(right_x >= left_y and separators[i] > separators[j],
                        "independent line separator order")
                counts["line_separator_order_check_count"] += 1
        if lines == sharp_example:
            sharp_seen = True
            require(candidates == (Fraction(1, 2), Fraction(4, 3), Fraction(3))
                    and kinks == [Fraction(1, 2), Fraction(3)],
                    "sharp three-line example")
    require(sharp_seen and counts["line_family_count"] == 819
            and counts["maximum_kinks_in_three_line_family"] == 2, counts)
    counts.update({
        "line_sizes": [1, 2, 3],
        "intercepts": [0, 1, 4], "slopes": [0, 1, 3],
        "sharp_three_line_example": [[0, 3], [1, 1], [4, 0]],
        "finite_enumeration_replaces_general_proof": False,
    })
    return counts


def symbolic_countable_realization_audit():
    dense_parameters = ((1, 1), (1, 2), (2, 1), (3, 5), (5, 3), (7, 2))
    dense_rows = []
    for pair in dense_parameters:
        dense_rows.append(dense_rational_certificate(*pair))
    prefix_size = 64
    coefficient_prefix = Fraction(0)
    weighted_prefix = Fraction(0)
    for index in range(prefix_size):
        pair = independent_cantor_pair(index)
        require(pairing_index(*pair) == index, "independent dense inverse")
        threshold = Fraction(pair[0], pair[1])
        coefficient = normalized_coefficient(index, threshold)
        coefficient_prefix += coefficient
        weighted_prefix += threshold * coefficient
        majorant = Fraction(1, 2 ** index)
        require(0 < coefficient <= majorant
                and 0 < threshold * coefficient <= majorant,
                "independent normalized majorants")
    require(coefficient_prefix < 2 and weighted_prefix < 2,
            "independent dense prefix bounds")
    tail_rows = []
    for start in (0, 1, 5, 12, 24):
        tail_rows.append(normalized_tail_certificate(start))
    geometric_rows = []
    for values in ((Fraction(2), 0), (Fraction(2), 4), (Fraction(3, 2), 2),
                   (Fraction(5), 3), (Fraction(4, 3), 5)):
        geometric_rows.append(geometric_kink_certificate(*values))
    unbounded_rows = []
    for value in (1, 2, 7, 31):
        unbounded_rows.append(unbounded_kink_certificate(value))
    require(all(Fraction(row["jump_mass_lower_bound"]) > 0
                for row in dense_rows), "independent dense jumps")
    require(all(Fraction(row["jump_mass"]) > 0
                for row in geometric_rows + unbounded_rows),
            "independent symbolic kinks")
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


def build_audit():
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


def witness_payload(result):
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


def audit_payload():
    return witness_payload(build_audit())


def verify_witness(path=WITNESS):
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


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.audit_json != args.verify, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
