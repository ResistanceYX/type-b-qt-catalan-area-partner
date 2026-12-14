"""Independent standard-library audit for branch 01 round 067.

This endpoint does not import the production package and never reads repository
files during an ordinary audit.  It has no witness-writing mode.  Verification
rebuilds the payload independently and compares it byte-for-byte semantically.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parents[1]
WITNESS = HERE / "见证/运输/branch01-absolute-infinite-intercept.json"
PREVIOUS = "见证/运输/branch01-sequential-visibility.json"
PREVIOUS_SHA256 = (
    "64fa1083daba3fff1113795ba5a71221c56d1ad41fab6dd9bb593c43c2e516ef"
)
A0 = Fraction(3, 2)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def packed(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def text(value):
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else (
        str(value.numerator) + "/" + str(value.denominator))


def finite_audit():
    rows = []
    total = gaps = optimal = zero = violations = 0
    for size in range(9):
        row = {"size": size, "transversal_count": 0,
               "zero_direction_transversal_count": 0,
               "gap_identity_check_count": 0,
               "exact_optimal_transversal_total": 0}
        tail_count = 3 ** size
        for marker in range(3):
            for number in range(tail_count):
                encoded = number
                tail = []
                for _ in range(size):
                    tail.append(encoded % 3)
                    encoded //= 3
                base = A0 if marker else Fraction(0)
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
                row["transversal_count"] += 1
                total += 1
                if not direction:
                    if any(tail) or base != size + (A0 if marker else 0):
                        violations += 1
                    row["zero_direction_transversal_count"] += 1
                    zero += 1
                for exponent in (1, 2, 4):
                    time = 2 ** exponent
                    minimum = Fraction(0)
                    independent = A0 if marker else Fraction(0)
                    for n, choice in enumerate(tail):
                        r = Fraction(1, 2 ** (n + 1))
                        x_line = Fraction(1)
                        y_line = (1 + time) * r
                        best = min(x_line, y_line)
                        minimum += best
                        selected_line = (x_line if choice == 0 else
                                         y_line if choice == 1 else x_line + y_line)
                        independent += selected_line - best
                    gap = base + time * direction - minimum
                    if gap != independent or gap < 0:
                        violations += 1
                    gaps += 1
                    row["gap_identity_check_count"] += 1
                    if gap == 0:
                        cutoff = min(exponent, size)
                        expected = [0] * cutoff + [1] * (size - cutoff)
                        if marker != 0 or tail != expected:
                            violations += 1
                        optimal += 1
                        row["exact_optimal_transversal_total"] += 1
        check(row["transversal_count"] == 3 * tail_count, "finite transversal count")
        check(row["zero_direction_transversal_count"] == 3, "finite zero direction")
        check(row["gap_identity_check_count"] == 3 * row["transversal_count"],
              "finite gap count")
        check(row["exact_optimal_transversal_total"] == 3, "finite unique optimum")
        rows.append(row)
    check((total, gaps, optimal, zero, violations) == (29523, 88569, 27, 27, 0),
          "finite audit totals")
    return {
        "model": "finite truncations of the marker plus geometric binary-edge tail",
        "sizes": list(range(9)),
        "sample_times": [2, 4, 16],
        "sample_marker_base_difference": "3/2",
        "size_count": 9,
        "transversal_total": total,
        "gap_identity_check_count": gaps,
        "exact_optimal_transversal_total": optimal,
        "zero_direction_transversal_total": zero,
        "per_size": rows,
        "violation_count": violations,
    }


def sequence_certificate(k):
    time = 2 ** k
    remainder = Fraction(1, time)
    ray = k + 1 + remainder
    tail_base = k + remainder
    check(tail_base + time * remainder == ray, "cutoff ray identity")
    for marker_base in (Fraction(0), A0, A0):
        check(marker_base + tail_base + time * remainder - ray == marker_base,
              "constant cutoff gap")
    return {
        "index": k,
        "time": str(time),
        "tail_base": text(tail_base),
        "tail_direction": text(remainder),
        "ray_value": text(ray),
        "gap_b": "0",
        "gap_a": "3/2",
        "gap_ab": "3/2",
        "gap_a_over_time": text(A0 / time),
        "gap_a_over_value": text(A0 / ray),
        "tail_cutoff": "x_n for n<K and y_n for n>=K",
        "exact_optimal_marker": "b",
        "ordinary_sequences_converge_to_the_three_zero_direction_limits": True,
    }


def infinite_audit():
    certificates = [sequence_certificate(k) for k in range(1, 17)]
    check(certificates[0]["ray_value"] == "5/2", "first dyadic value")
    check(certificates[-1]["ray_value"] == "1114113/65536", "last dyadic value")
    levels = []
    for a in (Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2)):
        for ell in (Fraction(0), a / 2, a, a + Fraction(1, 2)):
            levels.append({
                "A": text(a), "L": text(ell),
                "absolute_visible_point_count": 1 if ell < a else 3,
                "contains_b_limit": True,
                "contains_a_and_ab_limits": ell >= a,
                "strictly_below_marker_threshold": ell < a,
            })
    check(len(levels) == 16, "level sample count")
    return {
        "actual_edges": "{a,b} and {x_n,y_n} for n>=0",
        "weights": "a:(A,0), b:(0,0), x_n:(1,0), y_n:(2^(-n-1),2^(-n-1)); arbitrary A>0",
        "ray_value": "G(t)=sum_{n>=0}min(1,(1+t)2^(-n-1))",
        "ray_value_at_dyadic_time": "G(2^K)=K+1+2^(-K)",
        "eta": "0",
        "gamma": "infinity",
        "zero_direction_transversals": "exactly R_b,R_a,R_ab with all tail coordinates x_n",
        "secondary_optimal_set": "{R_b,R_a,R_ab}",
        "exact_optimal_visible_set": "{R_b}",
        "time_relative_visible_set": "{R_b,R_a,R_ab}",
        "value_relative_visible_set": "{R_b,R_a,R_ab}",
        "absolute_visible_set_below_A": "{R_b} for 0<=L<A",
        "absolute_visible_set_at_or_above_A": "{R_b,R_a,R_ab} for L>=A",
        "marker_lower_bound": "any late marker containing a has actual gap at least A",
        "other_points_excluded_by": "the general laws w(R)=infinity and v(R)=eta=0",
        "old_finite_intercept_formula_valid": False,
        "strict_absolute_level_jump_at_A": True,
        "cutoff_sequence_certificate_count": 16,
        "cutoff_gap_check_count": 48,
        "cutoff_sequence_certificates": certificates,
        "level_classification_check_count": len(levels),
        "level_classification_checks": levels,
        "violation_count": 0,
    }


def payload():
    finite = finite_audit()
    infinite = infinite_audit()
    law = {
        "hypothesis": "general transversal hypotheses with gamma=infinity and finite L>=0",
        "absolute_level_definition": "late transversal nets with limsup d_alpha<=L",
        "visible_set_formula": "A_L=intersection_{epsilon>0,T<infinity}closure(C_L(epsilon,T))",
        "approximating_set": "C_L(epsilon,T)={R:w(R)<infinity and exists t>=T with d_t(R)<=L+epsilon}",
        "nonempty_compact": True,
        "monotone_in_L": True,
        "cost_laws": "w/t->0, v->eta, w->infinity, w/H+t(v-eta)/H->1",
        "cluster_cost_boundary": "w(R)=infinity and v(R)<=eta; if eta=0 then v(R)=0",
        "value_relative_containment": "A_L is contained in the corresponding nonzero-denominator value-relative visible set",
        "countable_local_base_sequence_realization": True,
        "metrizable_space_sequence_realization": True,
        "ordinary_sequence_gap_bound": "d_n<=L+1/n and t_n>=n",
        "finite_intercept_formula_extended": False,
        "zero_value_denominator_convention_changed": False,
        "reads_target_coefficients": False,
        "solver_used": False,
    }
    result = {
        "absolute_infinite_intercept_law": law,
        "finite_marker_tail_audit": finite,
        "infinite_marker_tail_model": infinite,
        "violation_count": finite["violation_count"] + infinite["violation_count"],
    }
    raw_result = packed(result)
    claims = [
        {
            "id": "B01-T174",
            "statement": "For gamma=infinity and any finite L>=0, the cluster points of late transversal nets with limsup actual gap at most L are exactly the nested closures of C_L(epsilon,T), where a finite-base-cost transversal belongs to C_L(epsilon,T) when some time t>=T gives gap at most L+epsilon. The visible set is nonempty compact and monotone in L. Every such net satisfies w/t->0, v->eta, w->infinity and w/H+t(v-eta)/H->1; every cluster point has infinite base cost and direction cost at most eta. Absolute visibility is contained in the corresponding value-relative visible set. A countable local base at the target upgrades the realization to an ordinary sequence with t_n>=n and gap at most L+1/n.",
            "proof_scope": "arbitrary nonempty ground set and finite nonempty actual edges under the preceding general hypotheses, infinite secondary intercept, and every finite absolute-error level",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
        {
            "id": "B01-T175",
            "statement": "For arbitrary A>0, add a zero-direction marker edge {a,b} with base costs A and 0 to the geometric binary tail with x_n:(1,0) and y_n:(2^(-n-1),2^(-n-1)). Then F=G, eta=0 and gamma=infinity. The exact-optimal visible set is only R_b, while time-relative and value-relative visibility both give exactly R_b,R_a,R_ab. Absolute-error visibility instead equals {R_b} for 0<=L<A and all three points for L>=A: the cutoff sequences have gaps 0,A,A, whereas convergence to either limit containing a forces cofinal gap at least A. Thus the finite-intercept formula M_*(L) fails in the infinite-intercept phase, and a strict absolute-error level jump occurs at every prescribed A>0.",
            "proof_scope": "one explicit countable finite-edge model for every positive real A, with exact dyadic cutoff formulas and a fixed-marker lower bound",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
    ]
    return {
        "schema": "typeb.branch01.absolute-infinite-intercept.witness.v1",
        "branch": "branch01", "round": 67,
        "claim_ids": ["B01-T174", "B01-T175"], "claims": claims,
        "previous_round_commit": None,
        "previous_round_witness": PREVIOUS,
        "previous_round_witness_sha256": PREVIOUS_SHA256,
        "round_gap_boundary": "Round 66 has no formal objects; round 67 directly follows round 65 under the latest explicit authorization.",
        "general_proof": law,
        "finite_audit_boundary": "The 29523 finite-truncation transversals at sizes 0,...,8 and sample times 2,4,16 check exact rational cost and gap identities only. They do not enumerate the infinite model or prove the arbitrary-space theorem.",
        "infinite_audit_boundary": "The infinite-intercept theorem and the arbitrary-A classification use explicit formulas, compactness and cardinal-cost arguments. Dyadic certificates and rational level samples do not replace those proofs.",
        "normalization_boundary": "The eta=gamma=0 zero denominator remains excluded. No arbitrary infinite-input decision procedure or general absolute-level simplification is claimed.",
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
    check(saved["round"] == 67 and saved["previous_round_commit"] is None,
          "round or null predecessor")
    check(saved["previous_round_witness_sha256"] == PREVIOUS_SHA256,
          "previous witness identity")
    return {"status": "verified", "round": 67,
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
        print(json.dumps({"status": "ok", "round": 67,
                          "result_sha256": fresh["result_canonical_sha256"],
                          "result_bytes": fresh["result_canonical_bytes"],
                          "finite_transversals":
                              fresh["result"]["finite_marker_tail_audit"]["transversal_total"],
                          "violation_count": fresh["result"]["violation_count"]},
                         ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
