"""Branch 01 round 067: absolute-error visibility with infinite intercept.

The construction implements exact rational certificates only.  It never reads a
saved target or witness, never calls a solver, and creates its unique witness by
exclusive ``xb`` creation only.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-absolute-infinite-intercept.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-sequential-visibility.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "64fa1083daba3fff1113795ba5a71221c56d1ad41fab6dd9bb593c43c2e516ef"
)
FINITE_SIZES = tuple(range(9))
FINITE_TIMES = (2, 4, 16)
FINITE_A = Fraction(3, 2)
SEQUENCE_INDICES = tuple(range(1, 17))
LEVEL_A_VALUES = (Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(2))


def require(condition, message="audit failure"):
    if not condition:
        raise AssertionError(message)


def canonical_bytes(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def canonical_sha256(value) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def rational_text(value: Fraction) -> str:
    value = Fraction(value)
    return str(value.numerator) if value.denominator == 1 else (
        f"{value.numerator}/{value.denominator}")


def path_label(path: Path) -> str:
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


def tail_weight(index: int) -> Fraction:
    return Fraction(1, 2 ** (index + 1))


def marker_cost(marker: int, level: Fraction = FINITE_A):
    # 0={b}, 1={a}, 2={a,b}; both have direction zero.
    return ((level, Fraction(0)) if marker else (Fraction(0), Fraction(0)))


def tail_choice_cost(choice: int, index: int):
    # 0=x_n, 1=y_n, 2={x_n,y_n}.
    r = tail_weight(index)
    if choice == 0:
        return Fraction(1), Fraction(0)
    if choice == 1:
        return r, r
    return 1 + r, r


def finite_tail_ray(size: int, time: int) -> Fraction:
    scale = 1 + time
    return sum((min(Fraction(1), scale * tail_weight(n))
                for n in range(size)), Fraction(0))


def finite_marker_tail_audit() -> dict:
    per_size = []
    transversal_total = 0
    gap_identity_check_count = 0
    exact_optimal_transversal_total = 0
    zero_direction_transversal_total = 0
    violation_count = 0
    for size in FINITE_SIZES:
        row = {
            "size": size,
            "transversal_count": 0,
            "zero_direction_transversal_count": 0,
            "gap_identity_check_count": 0,
            "exact_optimal_transversal_total": 0,
        }
        for marker in range(3):
            marker_base, marker_direction = marker_cost(marker)
            for tail in itertools.product(range(3), repeat=size):
                costs = [tail_choice_cost(choice, n)
                         for n, choice in enumerate(tail)]
                base = marker_base + sum((cost[0] for cost in costs), Fraction(0))
                direction = marker_direction + sum(
                    (cost[1] for cost in costs), Fraction(0))
                row["transversal_count"] += 1
                transversal_total += 1
                if direction == 0:
                    require(all(choice == 0 for choice in tail))
                    expected_base = Fraction(size) + marker_base
                    if base != expected_base:
                        violation_count += 1
                    row["zero_direction_transversal_count"] += 1
                    zero_direction_transversal_total += 1
                for time in FINITE_TIMES:
                    ray = finite_tail_ray(size, time)
                    actual = base + time * direction
                    gap = actual - ray
                    independent = marker_base
                    for n, choice in enumerate(tail):
                        r = tail_weight(n)
                        minimum = min(Fraction(1), (1 + time) * r)
                        if choice == 0:
                            independent += 1 - minimum
                        elif choice == 1:
                            independent += (1 + time) * r - minimum
                        else:
                            independent += 1 + (1 + time) * r - minimum
                    if gap != independent or gap < 0:
                        violation_count += 1
                    row["gap_identity_check_count"] += 1
                    gap_identity_check_count += 1
                    if gap == 0:
                        # time=2^K has bit_length K+1, hence K=bit_length-1.
                        cutoff = min(time.bit_length() - 1, size)
                        expected_tail = tuple(0 if n < cutoff else 1
                                              for n in range(size))
                        if marker != 0 or tail != expected_tail:
                            violation_count += 1
                        row["exact_optimal_transversal_total"] += 1
                        exact_optimal_transversal_total += 1
        require(row["transversal_count"] == 3 ** (size + 1))
        require(row["zero_direction_transversal_count"] == 3)
        require(row["gap_identity_check_count"] ==
                len(FINITE_TIMES) * row["transversal_count"])
        require(row["exact_optimal_transversal_total"] == len(FINITE_TIMES))
        per_size.append(row)
    require(transversal_total == 29523)
    require(gap_identity_check_count == 88569)
    require(exact_optimal_transversal_total == 27)
    require(zero_direction_transversal_total == 27)
    require(violation_count == 0)
    return {
        "model": "finite truncations of the marker plus geometric binary-edge tail",
        "sizes": list(FINITE_SIZES),
        "sample_times": list(FINITE_TIMES),
        "sample_marker_base_difference": rational_text(FINITE_A),
        "size_count": len(FINITE_SIZES),
        "transversal_total": transversal_total,
        "gap_identity_check_count": gap_identity_check_count,
        "exact_optimal_transversal_total": exact_optimal_transversal_total,
        "zero_direction_transversal_total": zero_direction_transversal_total,
        "per_size": per_size,
        "violation_count": violation_count,
    }


def cutoff_sequence_certificate(index: int, level: Fraction = FINITE_A) -> dict:
    time = 2 ** index
    tail = Fraction(1, 2 ** index)
    ray = Fraction(index + 1) + tail
    tail_base = Fraction(index) + tail
    tail_direction = tail
    require(tail_base + time * tail_direction == ray)
    gaps = {
        "b": Fraction(0),
        "a": level,
        "ab": level,
    }
    for marker_index, gap in enumerate(gaps.values()):
        marker_base, _ = marker_cost(marker_index, level)
        require(marker_base + tail_base + time * tail_direction - ray == gap)
        if gap:
            require(Fraction(gap, time) == level / time)
            require(Fraction(gap, ray) == level / ray)
    return {
        "index": index,
        "time": str(time),
        "tail_base": rational_text(tail_base),
        "tail_direction": rational_text(tail_direction),
        "ray_value": rational_text(ray),
        "gap_b": "0",
        "gap_a": rational_text(level),
        "gap_ab": rational_text(level),
        "gap_a_over_time": rational_text(level / time),
        "gap_a_over_value": rational_text(level / ray),
        "tail_cutoff": "x_n for n<K and y_n for n>=K",
        "exact_optimal_marker": "b",
        "ordinary_sequences_converge_to_the_three_zero_direction_limits": True,
    }


def level_classification_checks() -> list[dict]:
    rows = []
    for level_a in LEVEL_A_VALUES:
        for error_level in (Fraction(0), level_a / 2,
                            level_a, level_a + Fraction(1, 2)):
            visible_count = 1 if error_level < level_a else 3
            rows.append({
                "A": rational_text(level_a),
                "L": rational_text(error_level),
                "absolute_visible_point_count": visible_count,
                "contains_b_limit": True,
                "contains_a_and_ab_limits": error_level >= level_a,
                "strictly_below_marker_threshold": error_level < level_a,
            })
    require(len(rows) == 16)
    require(all(row["absolute_visible_point_count"] ==
                (1 if Fraction(row["L"]) < Fraction(row["A"]) else 3)
                for row in rows))
    return rows


def infinite_marker_tail_audit() -> dict:
    certificates = [cutoff_sequence_certificate(k) for k in SEQUENCE_INDICES]
    levels = level_classification_checks()
    require(len(certificates) == 16)
    require(certificates[0]["ray_value"] == "5/2")
    require(certificates[-1]["time"] == "65536")
    require(certificates[-1]["ray_value"] == "1114113/65536")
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
        "cutoff_sequence_certificate_count": len(certificates),
        "cutoff_gap_check_count": 3 * len(certificates),
        "cutoff_sequence_certificates": certificates,
        "level_classification_check_count": len(levels),
        "level_classification_checks": levels,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_marker_tail_audit()
    infinite = infinite_marker_tail_audit()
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
    return {
        "absolute_infinite_intercept_law": law,
        "finite_marker_tail_audit": finite,
        "infinite_marker_tail_model": infinite,
        "violation_count": finite["violation_count"] + infinite["violation_count"],
    }


def witness_payload(result: dict) -> dict:
    result_bytes = canonical_bytes(result)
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
        "branch": "branch01",
        "round": 67,
        "claim_ids": [claim["id"] for claim in claims],
        "claims": claims,
        "previous_round_commit": None,
        "previous_round_witness": path_label(PREVIOUS_WITNESS),
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "round_gap_boundary": "Round 66 has no formal objects; round 67 directly follows round 65 under the latest explicit authorization.",
        "general_proof": result["absolute_infinite_intercept_law"],
        "finite_audit_boundary": "The 29523 finite-truncation transversals at sizes 0,...,8 and sample times 2,4,16 check exact rational cost and gap identities only. They do not enumerate the infinite model or prove the arbitrary-space theorem.",
        "infinite_audit_boundary": "The infinite-intercept theorem and the arbitrary-A classification use explicit formulas, compactness and cardinal-cost arguments. Dyadic certificates and rational level samples do not replace those proofs.",
        "normalization_boundary": "The eta=gamma=0 zero denominator remains excluded. No arbitrary infinite-input decision procedure or general absolute-level simplification is claimed.",
        "git_boundary": "NO_GIT_METADATA: local commit not performed",
        "result": result,
        "result_canonical_sha256": hashlib.sha256(result_bytes).hexdigest(),
        "result_canonical_bytes": len(result_bytes),
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    """Read and rebuild; never repair or overwrite the saved witness."""
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw.decode("utf-8"))
    current = witness_payload(build_audit())
    require(saved["round"] == 67, "witness round")
    require(saved["schema"] == "typeb.branch01.absolute-infinite-intercept.witness.v1",
            "witness schema")
    require(saved["claim_ids"] == ["B01-T174", "B01-T175"], "claim identifiers")
    require(saved["previous_round_commit"] is None, "no fabricated local commit")
    require(saved["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness identity")
    require(saved == current, "saved witness differs from fresh deterministic audit")
    return {
        "status": "verified",
        "round": 67,
        "witness": path_label(path),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "bytes": len(raw),
        "claim_count": 2,
    }


def write_unique_witness(path: Path = WITNESS) -> dict:
    """Exclusive creation is the only write path; there is no force option."""
    path = Path(path)
    require(not path.exists(), ("unique witness already exists", str(path)))
    raw = canonical_bytes(audit_payload())
    require(json.loads(raw.decode("utf-8"))["round"] == 67,
            "round-67 serialization")
    with path.open("xb") as stream:
        stream.write(raw)
    saved = path.read_bytes()
    require(saved == raw, "unique witness write mismatch")
    return {
        "status": "written",
        "witness": path_label(path),
        "sha256": hashlib.sha256(saved).hexdigest(),
        "bytes": len(saved),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    args = parser.parse_args()
    require(not (args.verify and args.write_witness),
            "verify and write are exclusive")
    if args.verify:
        print(json.dumps(verify_witness(), ensure_ascii=False, indent=2))
    elif args.write_witness:
        print(json.dumps(write_unique_witness(), ensure_ascii=False, indent=2))
    else:
        payload = audit_payload()
        if args.audit_json:
            sys.stdout.buffer.write(canonical_bytes(payload))
        else:
            print(json.dumps({
                "status": "ok", "round": 67,
                "result_sha256": payload["result_canonical_sha256"],
                "result_bytes": payload["result_canonical_bytes"],
                "finite_transversals":
                    payload["result"]["finite_marker_tail_audit"]["transversal_total"],
                "violation_count": payload["result"]["violation_count"],
            }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
