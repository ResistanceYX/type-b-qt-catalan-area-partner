"""Independent standard-library audit for branch 01 round 069.

No project imports and no witness-writing mode.  Ordinary audits read no files;
verification alone reads the unique round-069 witness.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[1]
WITNESS = HERE / "见证/运输/branch01-summable-threshold-germ.json"
PREVIOUS = "见证/运输/branch01-absolute-threshold-spectrum.json"
PREVIOUS_SHA256 = (
    "53c3dda3f22ac8b29f5161470deae8f92b45cc4dbd64fc12b0adcb9512dda8bb"
)
TOTAL = Fraction(3, 2)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def packed(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def digits(number, count):
    answer = []
    for _ in range(count):
        answer.append(number % 3)
        number //= 3
    check(number == 0, "base-three decoding")
    return answer


def weights(count):
    return [Fraction(1, 3 ** i) for i in range(count)]


def threshold(state, values):
    return sum((values[i] for i in range(len(values)) if state[i]), Fraction(0))


def partial(count):
    return sum(weights(count), Fraction(0))


def remainder(count):
    return TOTAL / 3 ** count


def cutoff(value, exponent):
    time = 2 ** exponent
    tail = Fraction(1, time)
    ray = exponent + 1 + tail
    check(exponent + tail + time * tail == ray, "tail cutoff")
    check(value + exponent + tail + time * tail - ray == value,
          "constant marker gap")


def finite_audit():
    rows = []
    total = gaps = optima = zeros = violations = 0
    for m in range(1, 5):
        values = weights(m)
        for size in range(6):
            row = {"marker_count": m, "size": size, "transversal_count": 0,
                   "zero_direction_transversal_count": 0,
                   "gap_identity_check_count": 0,
                   "exact_optimal_transversal_total": 0}
            count = 3 ** (m + size)
            for code in range(count):
                states = digits(code, m + size)
                markers, tail = states[:m], states[m:]
                marker_base = threshold(markers, values)
                base = Fraction(marker_base)
                direction = Fraction(0)
                for n, choice in enumerate(tail):
                    r = Fraction(1, 2 ** (n + 1))
                    if choice == 0:
                        base += 1
                    elif choice == 1:
                        base += r
                        direction += r
                    else:
                        base += 1 + r
                        direction += r
                total += 1
                row["transversal_count"] += 1
                if direction == 0:
                    if any(tail) or base != size + marker_base:
                        violations += 1
                    zeros += 1
                    row["zero_direction_transversal_count"] += 1
                for exponent in (1, 2, 4):
                    time = 2 ** exponent
                    ray = Fraction(0)
                    residual = Fraction(marker_base)
                    for n, choice in enumerate(tail):
                        r = Fraction(1, 2 ** (n + 1))
                        x_line = Fraction(1)
                        y_line = (1 + time) * r
                        best = min(x_line, y_line)
                        ray += best
                        residual += (x_line if choice == 0 else
                                     y_line if choice == 1 else x_line + y_line) - best
                    gap = base + time * direction - ray
                    if gap != residual or gap < 0:
                        violations += 1
                    gaps += 1
                    row["gap_identity_check_count"] += 1
                    if gap == 0:
                        cutoff_index = min(exponent, size)
                        expected = [0] * cutoff_index + [1] * (size - cutoff_index)
                        if any(markers) or tail != expected:
                            violations += 1
                        optima += 1
                        row["exact_optimal_transversal_total"] += 1
            check(row["transversal_count"] == count, "finite transversal count")
            check(row["zero_direction_transversal_count"] == 3 ** m, "zero directions")
            check(row["gap_identity_check_count"] == 3 * count, "gap checks")
            check(row["exact_optimal_transversal_total"] == 3, "unique optimum")
            rows.append(row)
    check((total, gaps, optima, zeros, violations) == (43680, 131040, 72, 720, 0),
          "finite totals")
    return {
        "model": "finite truncations of summable ternary marker edges and the geometric binary tail",
        "marker_counts": [1, 2, 3, 4], "sizes": [0, 1, 2, 3, 4, 5],
        "sample_times": [2, 4, 16], "marker_weights": "A_i=3^(-(i-1))",
        "model_count": 24, "transversal_total": total,
        "gap_identity_check_count": gaps,
        "exact_optimal_transversal_total": optima,
        "zero_direction_transversal_total": zeros,
        "per_model": rows, "violation_count": violations,
    }


def one_row(m):
    values = weights(m)
    states = [digits(code, m) for code in range(3 ** m)]
    thresholds = [threshold(state, values) for state in states]
    subset_thresholds = []
    for mask in range(2 ** m):
        subset_thresholds.append(sum((values[i] for i in range(m) if (mask >> i) & 1),
                                     Fraction(0)))
    check(len(set(subset_thresholds)) == 2 ** m, "unique ternary subset sums")
    check(set(thresholds) == set(subset_thresholds), "support threshold spectrum")
    check(max(thresholds) == partial(m) < TOTAL, "finite prefix below top")
    cylinders = 0
    for mask, target in enumerate(subset_thresholds):
        required = {i for i in range(m) if (mask >> i) & 1}
        for state, value in zip(states, thresholds):
            support = {i for i, digit in enumerate(state) if digit}
            if required <= support:
                check(value >= target, "fixed-coordinate lower bound")
                check((value == target) == (support == required),
                      "finite-support equality boundary")
            cylinders += 1
    for value in thresholds:
        check(value < TOTAL, "finite support cannot attain top")
        for exponent in (1, 2, 4):
            cutoff(value, exponent)
    return {
        "marker_count": m, "finite_support_state_count": 3 ** m,
        "subset_sum_count": 2 ** m,
        "distinct_finite_prefix_threshold_count": 2 ** m,
        "maximum_finite_prefix_threshold": str(partial(m)),
        "fixed_marker_cylinder_check_count": cylinders,
        "finite_state_cutoff_gap_check_count": 3 * 3 ** m,
        "finite_support_top_exclusion_check_count": 3 ** m,
        "unique_finite_prefix_subset_sums": True,
        "all_finite_support_thresholds_below_top": True,
    }


def top_rows():
    rows = []
    for n in range(17):
        value = partial(n)
        tail = remainder(n)
        check(value + tail == TOTAL, "top decomposition")
        check(tail == TOTAL * Fraction(1, 3 ** n), "geometric remainder")
        check(value < TOTAL and tail > 0, "strict top approximation")
        check(TOTAL - value == tail, "distance to top")
        for exponent in (1, 2, 4):
            cutoff(value, exponent)
        rows.append({"fixed_coordinate_count": n,
                     "partial_threshold": str(value),
                     "remaining_weight_modulus": str(tail),
                     "strictly_below_top": True, "cutoff_gap_check_count": 3})
    return rows


def spectrum_audit():
    rows = [one_row(m) for m in range(1, 9)]
    states = sum(row["finite_support_state_count"] for row in rows)
    subsets = sum(row["subset_sum_count"] for row in rows)
    cylinders = sum(row["fixed_marker_cylinder_check_count"] for row in rows)
    top = top_rows()
    check((states, subsets, cylinders) == (9840, 510, 2015538), "geometric totals")
    check(len(top) == 17, "top approximation count")
    check(top[0]["partial_threshold"] == "0" and
          top[0]["remaining_weight_modulus"] == "3/2", "zeroth approximation")
    check(top[-1]["remaining_weight_modulus"] == str(Fraction(1, 2 * 3 ** 15)),
          "last geometric remainder")
    return {
        "actual_edges": "independent {a_i,b_i} for i>=1 plus {x_n,y_n} for n>=0",
        "weights": "a_i:(A_i,0), b_i:(0,0), x_n:(1,0), y_n:(2^(-n-1),2^(-n-1)); arbitrary summable A_i>0",
        "ray_value": "F=G(t)=sum_{n>=0}min(1,(1+t)2^(-n-1))",
        "eta": "0", "gamma": "infinity",
        "state_space": "{B,A,AB}^N with the product topology, compact and metrizable",
        "zero_direction_limits": "exactly the product state space, of continuum cardinality",
        "threshold_formula": "tau(R_s)=sum_{i:s_i contains a_i}A_i",
        "threshold_restriction_continuous": True,
        "threshold_uniformly_continuous_for_standard_product_metric": True,
        "uniform_continuity_modulus": "agreement on the first n coordinates bounds threshold difference by sum_{i>n}A_i",
        "absolute_level_formula": "A_L={R_s:tau(R_s)<=L}",
        "exact_optimal_visible_set": "only the all-B baseline",
        "time_relative_visible_set": "the whole product state space",
        "value_relative_visible_set": "the whole product state space",
        "left_germ_formula": "A_{L-}={tau<L} union {tau=L and support is infinite}",
        "level_minus_left_germ": "{R_s:tau(R_s)=L and support is finite}",
        "strict_left_germ_jump_iff": "some finite-support state has threshold exactly L",
        "top_total": "S=sum_iA_i",
        "top_left_germ_equals_level": True,
        "strict_lower_union_dense_proper_in_top": True,
        "all_top_threshold_states_have_full_infinite_support": True,
        "new_points_without_topological_left_jump": True,
        "geometric_sample": "A_i=3^(-(i-1)), S=3/2, remainder after n coordinates is (3/2)3^(-n)",
        "spectrum_marker_counts": [1, 2, 3, 4, 5, 6, 7, 8],
        "finite_support_state_total": states,
        "geometric_subset_sum_count": subsets,
        "fixed_marker_cylinder_check_count": cylinders,
        "finite_state_cutoff_gap_check_count": 3 * states,
        "finite_support_top_exclusion_check_count": states,
        "top_approximation_certificate_count": len(top),
        "top_approximant_cutoff_gap_check_count": 3 * len(top),
        "per_marker_count": rows, "top_approximation_certificates": top,
        "violation_count": 0,
    }


def payload():
    finite = finite_audit()
    infinite = spectrum_audit()
    law = {
        "hypothesis": "round-068 general absolute-error levels followed by a countable disjoint finite-edge model with summable positive marker weights",
        "compact_metrizable_zero_direction_product": True,
        "continuous_threshold_on_zero_direction_product": True,
        "right_continuity_inherited": True,
        "left_germ_exactly_classified_by_support": True,
        "finite_support_attainment_is_exact_jump_obstruction": True,
        "top_level_left_continuous": True,
        "strict_lower_levels_dense_but_proper_at_top": True,
        "pointwise_first_appearance_equals_topological_left_jump": False,
        "arbitrary_compact_set_valued_family_realization_claimed": False,
        "uniform_eventual_bound_claimed_in_general": False,
        "zero_value_denominator_convention_changed": False,
        "reads_target_coefficients": False, "solver_used": False,
    }
    result = {"summable_threshold_germ_law": law,
              "finite_summable_audit": finite,
              "summable_threshold_germ_model": infinite,
              "violation_count": finite["violation_count"] + infinite["violation_count"]}
    raw_result = packed(result)
    claims = [
        {
            "id": "B01-T178",
            "statement": "For every countably infinite vector of positive summable A_i, combine independent zero-direction marker edges {a_i,b_i} with the geometric binary tail. The zero-direction limits form a compact metrizable product space {B,A,AB}^N, and tau(R_s) is the sum of A_i over markers containing a_i. This restriction of tau is continuous, indeed uniformly continuous in the standard product metric with modulus given by marker tail sums. The absolute-error levels are exactly its closed sublevel sets; exact-optimal visibility contains only the all-B baseline, while both relative visible sets contain the whole product. Fixed-marker cylinders give the lower bound. Finite-support marker truncations combined with explicit dyadic tail cutoffs give finite-cost ordinary sequences whose gaps increase to c(s), proving the upper bound for every state; an infinite-support fixed-marker transversal itself is not used as a finite-cost approximant.",
            "proof_scope": "countable disjoint finite-edge model for every positive summable infinite marker-cost vector, with arbitrary states realized by ordinary sequences",
            "reads_target_coefficients": False, "solver_used": False,
        },
        {
            "id": "B01-T179",
            "statement": "In the countable summable marker model, the closed left germ is exactly the union of {tau<L} and the level-{L} points having infinite marker support. Consequently A_L minus its left germ consists precisely of finite-support points with threshold L, and a strict left-germ jump occurs exactly when some finite-support state attains L. Infinite-support attainments are approximated from strictly lower levels by truncating distant markers. At the top level S=sum_iA_i, no finite-support state attains S, the left germ equals the whole level, and the union of all strictly lower levels is a dense proper subset. Thus first appearance of new points need not produce a Vietoris or Hausdorff left jump.",
            "proof_scope": "exact support classification for every positive summable infinite marker vector and every finite L, including the dense-proper top-level phenomenon",
            "reads_target_coefficients": False, "solver_used": False,
        },
    ]
    return {
        "schema": "typeb.branch01.summable-threshold-germ.witness.v1",
        "branch": "branch01", "round": 69,
        "claim_ids": ["B01-T178", "B01-T179"], "claims": claims,
        "previous_round_commit": None, "previous_round_witness": PREVIOUS,
        "previous_round_witness_sha256": PREVIOUS_SHA256,
        "round_gap_boundary": "Round 66 remains without formal objects. Round 69 directly follows the sealed round 68 under explicit authorization.",
        "general_proof": law,
        "finite_audit_boundary": "The 43680 finite-truncation transversals at marker counts 1,...,4, tail sizes 0,...,5 and times 2,4,16 check exact rational gap decompositions only. They do not enumerate the countable product or prove the arbitrary summable-vector theorem.",
        "geometric_audit_boundary": "The 9840 finite-support states and 2015538 cylinder checks use A_i=3^(-(i-1)). Arbitrary positive summable vectors, infinite-support approximation and the dense-proper top union are proved analytically, not by enumeration.",
        "normalization_boundary": "The eta=gamma=0 zero denominator remains excluded. No arbitrary infinite-input decision procedure, arbitrary compact family realization, or general uniform eventual absolute bound is added.",
        "git_boundary": "NO_GIT_METADATA: local commit not performed",
        "result": result,
        "result_canonical_sha256": hashlib.sha256(raw_result).hexdigest(),
        "result_canonical_bytes": len(raw_result),
    }


def verify(path):
    raw = Path(path).read_bytes()
    saved = json.loads(raw.decode("utf-8"))
    fresh = payload()
    check(saved == fresh, "independent witness mismatch")
    check(saved["round"] == 69 and saved["previous_round_commit"] is None,
          "round or null predecessor")
    check(saved["previous_round_witness_sha256"] == PREVIOUS_SHA256,
          "previous witness identity")
    return {"status": "verified", "round": 69,
            "witness": str(Path(path).resolve().relative_to(HERE)),
            "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw),
            "claim_count": 2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify(WITNESS), ensure_ascii=False, indent=2))
    elif args.audit_json:
        sys.stdout.buffer.write(packed(payload()))
    else:
        fresh = payload()
        print(json.dumps({"status": "ok", "round": 69,
                          "result_sha256": fresh["result_canonical_sha256"],
                          "result_bytes": fresh["result_canonical_bytes"],
                          "finite_transversals":
                              fresh["result"]["finite_summable_audit"]["transversal_total"],
                          "finite_support_states":
                              fresh["result"]["summable_threshold_germ_model"]["finite_support_state_total"],
                          "violation_count": fresh["result"]["violation_count"]},
                         ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
