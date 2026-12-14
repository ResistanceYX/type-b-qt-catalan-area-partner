"""Independent standard-library audit for branch 01 round 068.

No project imports and no witness-writing mode.  Ordinary audits read no files;
verification alone reads the unique round-068 witness.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[1]
WITNESS = HERE / "见证/运输/branch01-absolute-threshold-spectrum.json"
PREVIOUS = "见证/运输/branch01-absolute-infinite-intercept.json"
PREVIOUS_SHA256 = (
    "21bbb8f18d6e1c05b70e315db642306d73a5daf2c24fa2b612193817cce0dd7d"
)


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


def finite_audit():
    rows = []
    total = gaps = optima = zeros = violations = 0
    for m in range(1, 5):
        weights = [2 ** i for i in range(m)]
        for size in range(6):
            row = {"marker_count": m, "size": size, "transversal_count": 0,
                   "zero_direction_transversal_count": 0,
                   "gap_identity_check_count": 0,
                   "exact_optimal_transversal_total": 0}
            count = 3 ** (m + size)
            for code in range(count):
                states = digits(code, m + size)
                markers, tail = states[:m], states[m:]
                marker_base = sum(weights[i] for i in range(m) if markers[i])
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
                        residual += ((x_line if choice == 0 else
                                      y_line if choice == 1 else x_line + y_line) - best)
                    gap = base + time * direction - ray
                    if gap != residual or gap < 0:
                        violations += 1
                    gaps += 1
                    row["gap_identity_check_count"] += 1
                    if gap == 0:
                        cutoff = min(exponent, size)
                        expected = [0] * cutoff + [1] * (size - cutoff)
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
        "model": "finite truncations of m independent marker edges and the geometric binary tail",
        "marker_counts": [1, 2, 3, 4], "sizes": [0, 1, 2, 3, 4, 5],
        "sample_times": [2, 4, 16], "marker_weights": "A_i=2^(i-1)",
        "model_count": 24, "transversal_total": total,
        "gap_identity_check_count": gaps,
        "exact_optimal_transversal_total": optima,
        "zero_direction_transversal_total": zeros,
        "per_model": rows, "violation_count": violations,
    }


def one_spectrum(m):
    states = 3 ** m
    levels = 2 ** m
    thresholds = []
    for code in range(states):
        marker = digits(code, m)
        thresholds.append(sum(2 ** i for i in range(m) if marker[i]))
    check(sorted(set(thresholds)) == list(range(levels)), "dyadic threshold spectrum")
    for threshold in thresholds:
        for k in (1, 2, 4):
            time = 2 ** k
            tail = Fraction(1, time)
            ray = k + 1 + tail
            check(k + tail + time * tail == ray, "tail cutoff")
            check(threshold + k + tail + time * tail - ray == threshold,
                  "constant marker gap")
    direct = [sum(value <= level for value in thresholds) for level in range(levels)]
    by_subsets = [0] * levels
    for mask in range(levels):
        for level in range(mask, levels):
            by_subsets[level] += 2 ** mask.bit_count()
    check(direct == by_subsets, "subset-sum counting formula")
    jumps = 0
    for level in range(1, levels):
        check(direct[level] - direct[level - 1] == 2 ** level.bit_count(),
              "dyadic jump multiplicity")
        jumps += 1
    check(direct[0] == 1 and direct[-1] == states, "spectrum endpoints")
    return {
        "marker_count": m, "zero_direction_limit_count": states,
        "distinct_threshold_count": levels, "maximum_threshold": levels - 1,
        "level_sample_count": levels,
        "level_state_check_count": states * levels,
        "cutoff_gap_check_count": 3 * states, "jump_check_count": jumps,
        "level_point_counts": direct, "full_spectrum_realized": True,
        "strict_jump_at_every_nonnegative_integer_threshold": True,
    }


def spectrum_audit():
    rows = [one_spectrum(m) for m in range(1, 9)]
    states = sum(row["zero_direction_limit_count"] for row in rows)
    gaps = sum(row["cutoff_gap_check_count"] for row in rows)
    level_checks = sum(row["level_state_check_count"] for row in rows)
    jumps = sum(row["jump_check_count"] for row in rows)
    check((states, gaps, level_checks, jumps) == (9840, 29520, 2015538, 502),
          "spectrum totals")
    check(rows[0]["level_point_counts"] == [1, 3], "one marker")
    check(rows[1]["level_point_counts"] == [1, 3, 5, 9], "two markers")
    check(rows[-1]["level_point_counts"][-1] == 6561, "eight markers")
    return {
        "actual_edges": "independent {a_i,b_i} for i=1,...,m plus {x_n,y_n} for n>=0",
        "weights": "a_i:(A_i,0), b_i:(0,0), x_n:(1,0), y_n:(2^(-n-1),2^(-n-1)); arbitrary A_i>0",
        "ray_value": "F=G(t)=sum_{n>=0}min(1,(1+t)2^(-n-1))",
        "eta": "0", "gamma": "infinity",
        "zero_direction_limits": "3^m points indexed by marker states b,a,ab and all tail coordinates x_n",
        "exact_optimal_visible_set": "only the all-b baseline",
        "time_relative_visible_set": "all 3^m zero-direction limits",
        "value_relative_visible_set": "all 3^m zero-direction limits",
        "threshold_formula": "tau(R_s)=sum_{i:s_i contains a_i}A_i",
        "absolute_level_formula": "A_L={R_s:sum_{i:s_i contains a_i}A_i<=L}",
        "level_point_count_formula": "sum_{S subset [m],sum_{i in S}A_i<=L}2^|S|",
        "dyadic_weights": "A_i=2^(i-1) give exactly the thresholds 0,...,2^m-1",
        "dyadic_jump_multiplicity": "the point-count jump at K>=1 is 2^popcount(K)",
        "left_germ_strict_at_every_attained_threshold": True,
        "right_continuity_confirmed_by_explicit_level_counts": True,
        "one_marker_recovers_round067": True,
        "spectrum_marker_counts": [1, 2, 3, 4, 5, 6, 7, 8],
        "threshold_state_total": states, "cutoff_gap_check_count": gaps,
        "level_state_check_count": level_checks, "jump_check_count": jumps,
        "per_marker_count": rows, "violation_count": 0,
    }


def payload():
    finite = finite_audit()
    infinite = spectrum_audit()
    law = {
        "hypothesis": "preceding general transversal hypotheses, arbitrary gamma in [0,infinity], finite L>=0",
        "dynamic_closure_all_intercepts": True,
        "threshold_definition": "tau(R)=inf{finite L>=0:R in A_L}, with empty infimum infinity",
        "threshold_net_formula": "tau(R) is the infimum of limsup gaps over late nets having R as a cluster point",
        "sublevel_formula": "A_L={R:tau(R)<=L}",
        "nonempty_compact_sublevels": True,
        "threshold_lower_semicontinuous": True,
        "right_continuity": "A_L=intersection_{M>L}A_M for every finite L>=0",
        "vietoris_right_continuous": True,
        "hausdorff_right_continuous_if_metrizable": True,
        "left_germ": "A_{L-}=closure(union_{0<=M<L}A_M)",
        "left_germ_contained_in_level": True,
        "left_continuity_not_general": True,
        "finite_intercept_consistency": "for finite gamma, tau(R)=w(R)-gamma on v=eta and infinity otherwise",
        "exact_optimal_visible_subset_of_zero_level": True,
        "countable_local_base_sequence_realization": True,
        "ordinary_sequence_gap_bound": "d_n<=L+1/n and t_n>=n",
        "zero_value_denominator_convention_changed": False,
        "uniform_eventual_bound_claimed_in_general": False,
        "reads_target_coefficients": False, "solver_used": False,
    }
    result = {"absolute_threshold_law": law,
              "finite_additive_audit": finite,
              "infinite_threshold_spectrum_model": infinite,
              "violation_count": finite["violation_count"] + infinite["violation_count"]}
    raw_result = packed(result)
    claims = [
        {
            "id": "B01-T176",
            "statement": "Under the preceding general transversal hypotheses, the absolute-error dynamic closure formula and nonempty compact monotone levels hold for arbitrary gamma in [0,infinity]. Define tau(R) as the infimum of finite L with R in A_L, or infinity if none. Then A_L is exactly the closed sublevel set {tau<=L}, tau is lower semicontinuous, and A_L=intersection_{M>L}A_M for every finite L>=0. The compact-valued level map is therefore right-continuous in the Vietoris topology, and in the Hausdorff metric when the transversal space is metrizable. The left germ is the closure of the union of strictly lower levels and may be strictly smaller. For finite gamma this recovers tau=w-gamma on v=eta. Exact-optimal visibility is contained in the zero level; countable local bases retain ordinary sequence realization with gap at most L+1/n. No general uniform eventual bound is claimed.",
            "proof_scope": "arbitrary nonempty ground set, finite nonempty actual edges and extended nonnegative weights under the preceding general hypotheses, with arbitrary secondary intercept",
            "reads_target_coefficients": False, "solver_used": False,
        },
        {
            "id": "B01-T177",
            "statement": "For every finite m and arbitrary positive real vector A_1,...,A_m, combine m independent zero-direction marker edges {a_i,b_i} of base costs A_i,0 with the geometric binary tail. The zero-direction limits are exactly 3^m points indexed by marker states b,a,ab; their absolute-error threshold is the sum of A_i over markers containing a_i. Hence A_L contains precisely the points whose marker sum is at most L, and its cardinality is the sum of 2^|S| over subsets S with sum_{i in S}A_i<=L. Exact-optimal visibility contains only the all-b baseline, while both relative visible sets contain all 3^m points. With A_i=2^(i-1), the distinct thresholds are exactly 0,...,2^m-1 and the point-count jump at each positive integer K is 2^popcount(K), realizing a complete additive jump spectrum with strict left germ jumps and explicit right-continuous level counts.",
            "proof_scope": "a countable disjoint finite-edge model for every finite dimension and every positive real marker-cost vector, with exact subset-sum and dyadic certificates",
            "reads_target_coefficients": False, "solver_used": False,
        },
    ]
    return {
        "schema": "typeb.branch01.absolute-threshold-spectrum.witness.v1",
        "branch": "branch01", "round": 68,
        "claim_ids": ["B01-T176", "B01-T177"], "claims": claims,
        "previous_round_commit": None, "previous_round_witness": PREVIOUS,
        "previous_round_witness_sha256": PREVIOUS_SHA256,
        "round_gap_boundary": "Round 66 remains without formal objects. Round 68 directly follows the sealed round 67 under explicit authorization.",
        "general_proof": law,
        "finite_audit_boundary": "The 43680 finite-truncation transversals at marker counts 1,...,4, tail sizes 0,...,5 and times 2,4,16 check exact rational gap decompositions only. They do not enumerate infinite models or prove the arbitrary-vector theorem.",
        "spectrum_audit_boundary": "The 9840 marker states and 2015538 state-level checks use dyadic integer weights. The arbitrary positive real vector classification is proved by fixed-marker lower bounds and explicit cutoff sequences, not by enumeration.",
        "normalization_boundary": "The eta=gamma=0 zero denominator remains excluded. No arbitrary infinite-input decision procedure, left-continuity claim, or general uniform eventual absolute bound is added.",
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
    check(saved["round"] == 68 and saved["previous_round_commit"] is None,
          "round or null predecessor")
    check(saved["previous_round_witness_sha256"] == PREVIOUS_SHA256,
          "previous witness identity")
    return {"status": "verified", "round": 68,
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
        print(json.dumps({"status": "ok", "round": 68,
                          "result_sha256": fresh["result_canonical_sha256"],
                          "result_bytes": fresh["result_canonical_bytes"],
                          "finite_transversals":
                              fresh["result"]["finite_additive_audit"]["transversal_total"],
                          "threshold_states":
                              fresh["result"]["infinite_threshold_spectrum_model"]["threshold_state_total"],
                          "violation_count": fresh["result"]["violation_count"]},
                         ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
