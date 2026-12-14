"""Round 63: phase transition for gaps relative to the ray value.

The general finite-secondary-intercept theorem is in the round-63 document.
Finite hypergraphs are separately named exhaustive audits.  The countable cutoff
model uses only exact per-edge minima, geometric tails and rational arithmetic.
No saved target, solver or coefficient search is used.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

from . import branch01_actual_slope_intercept as secondary
from . import branch01_compact_optimal_transversal as compact

require = compact.require
VerificationError = compact.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-value-relative-phase.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-relative-visible-closure.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "83d06cb7dcb5428dd55fb8411684229c41540198b02633e6f9a76d5ed134a018"
)
INFINITE = None
INTERCEPTS = (Fraction(1, 2), Fraction(1), Fraction(3), Fraction(7))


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


def finite_value_relative_audit() -> dict:
    """Enumerate all finite size<=3 targets; do not export finite facts."""
    counts = {
        "universe_size_total": 0,
        "hypergraph_count": 0,
        "system_count": 0,
        "transversal_total": 0,
        "late_value_check_count": 0,
        "time_relative_limit_check_count": 0,
        "value_relative_gap_identity_check_count": 0,
        "value_relative_limit_check_count": 0,
        "positive_slope_system_count": 0,
        "zero_slope_positive_intercept_system_count": 0,
        "zero_slope_zero_intercept_system_count": 0,
        "time_relative_visible_total": 0,
        "value_relative_visible_total": 0,
        "nonsecondary_time_visible_total": 0,
        "strict_normalization_system_count": 0,
        "violation_count": 0,
    }
    for universe_size in (1, 2, 3):
        counts["universe_size_total"] += universe_size
        subsets = compact.bitmask_subsets(universe_size)
        for edges in compact.bitmask_hypergraphs(universe_size):
            counts["hypergraph_count"] += 1
            transversals = tuple(selected for selected in subsets
                                 if compact.hits_all(selected, edges))
            for base_weights in itertools.product((0, 1, 2), repeat=universe_size):
                for direction_weights in itertools.product((0, 1, 2),
                                                           repeat=universe_size):
                    counts["system_count"] += 1
                    rows = secondary.cost_rows(
                        transversals, base_weights, direction_weights)
                    counts["transversal_total"] += len(rows)
                    (_, _, eta, gamma, horizon) = secondary.actual_parameters(rows)
                    times = (horizon + 1, horizon + 2)
                    values = tuple(secondary.ray_value(rows, time) for time in times)
                    for value, time in zip(values, times):
                        counts["late_value_check_count"] += 1
                        require(value == gamma + eta * time,
                                ("late ray value", value, gamma, eta, time))
                    applicable = eta > 0 or gamma > 0
                    counts["positive_slope_system_count"] += eta > 0
                    counts["zero_slope_positive_intercept_system_count"] += (
                        eta == 0 and gamma > 0)
                    counts["zero_slope_zero_intercept_system_count"] += (
                        eta == 0 and gamma == 0)
                    strict_difference = False
                    for selected, base, direction in rows:
                        require(base is not INFINITE and direction is not INFINITE,
                                "finite target costs must be finite")
                        counts["time_relative_limit_check_count"] += 1
                        time_visible = direction == eta
                        counts["time_relative_visible_total"] += time_visible
                        counts["nonsecondary_time_visible_total"] += (
                            time_visible and base > gamma)
                        if not applicable:
                            require(eta == 0 and gamma == 0
                                    and all(value == 0 for value in values),
                                    "zero-value denominator must be excluded")
                            continue
                        if eta > 0:
                            value_limit = direction / eta - 1
                            value_visible = value_limit == 0
                            require(value_limit >= 0, "positive-slope relative limit")
                        elif direction > 0:
                            value_limit = INFINITE
                            value_visible = False
                        else:
                            value_limit = (base - gamma) / gamma
                            value_visible = value_limit == 0
                            require(value_limit >= 0, "zero-slope relative limit")
                        counts["value_relative_limit_check_count"] += 1
                        counts["value_relative_visible_total"] += value_visible
                        strict_difference |= time_visible != value_visible
                        for time, value in zip(times, values):
                            require(value > 0, "applicable value denominator")
                            gap = secondary.line_cost(base, direction, time) - value
                            relative_gap = gap / value
                            expected = ((base / time + direction - eta - gamma / time)
                                        / (eta + gamma / time))
                            counts["value_relative_gap_identity_check_count"] += 1
                            require(gap >= 0 and relative_gap == expected,
                                    ("value-relative gap identity", selected, time,
                                     gap, relative_gap, expected))
                    counts["strict_normalization_system_count"] += strict_difference
    expected = {
        "universe_size_total": 6,
        "hypergraph_count": 138,
        "system_count": 93978,
        "transversal_total": 270405,
        "late_value_check_count": 187956,
        "time_relative_limit_check_count": 270405,
        "time_relative_visible_total": 136902,
        "nonsecondary_time_visible_total": 30179,
    }
    for name, value in expected.items():
        require(counts[name] == value, (name, counts[name], value))
    require(counts["positive_slope_system_count"]
            + counts["zero_slope_positive_intercept_system_count"]
            + counts["zero_slope_zero_intercept_system_count"]
            == counts["system_count"], "normalization phase partition")
    return counts


def cutoff_model_certificate(intercept: Fraction, index: int) -> dict:
    """Evaluate S_K at 2^K in the A-intercept three-element-edge model."""
    intercept = Fraction(intercept)
    require(intercept > 0, ("positive intercept", intercept))
    require(type(index) is int and index >= 0, ("cutoff index", index))
    tail = Fraction(1, 1 << index)
    time = Fraction(1 << index)
    for position in range(index):
        current = (1 + time) * Fraction(1, 1 << (position + 1))
        require(current > 1, ("left a choice", intercept, index, position))
    for position in range(index, index + 5):
        current = (1 + time) * Fraction(1, 1 << (position + 1))
        require(current <= 1, ("right c choice", intercept, index, position))
    partial = sum((Fraction(1, 1 << (position + 1))
                   for position in range(index, index + 5)), Fraction(0))
    remainder = Fraction(1, 1 << (index + 5))
    require(partial + remainder == tail, ("cutoff tail split", intercept, index))
    cutoff_value = index + (1 + time) * tail
    require(cutoff_value == index + 1 + tail,
            ("cutoff value formula", intercept, index, cutoff_value))
    value = min(intercept, cutoff_value)
    gap = cutoff_value - value
    time_ratio = gap / time
    value_ratio = gap / value
    late = cutoff_value > intercept
    time_bound = Fraction(index + 2, 1 << index)
    lower_bound = Fraction(index) / intercept - 1
    if late:
        require(value == intercept and gap == cutoff_value - intercept,
                ("late cutoff value", intercept, index))
        require(time_ratio <= time_bound,
                ("late time-relative bound", intercept, index))
        require(value_ratio >= lower_bound,
                ("value-relative divergence bound", intercept, index))
    return {
        "intercept": str(intercept),
        "index": index,
        "time": str(time),
        "cutoff_value": str(cutoff_value),
        "ray_value": str(value),
        "gap": str(gap),
        "time_relative_gap": str(time_ratio),
        "value_relative_gap": str(value_ratio),
        "late": late,
        "time_relative_elementary_bound": str(time_bound),
        "value_relative_lower_bound": str(lower_bound),
        "left_strict_edge_count": index,
        "right_checked_edge_count": 5,
        "tail_remainder_after_checked_prefix": str(remainder),
        "cutoff_transversal": "a_n for n<K; c_n for n>=K; b absent",
    }


def infinite_value_relative_audit() -> dict:
    rows = [cutoff_model_certificate(intercept, index)
            for intercept in INTERCEPTS for index in range(13)]
    for intercept in INTERCEPTS:
        selected = [row for row in rows if Fraction(row["intercept"]) == intercept]
        require(any(row["late"] for row in selected),
                ("eventual late phase", intercept))
        require(all(Fraction(selected[index + 1]["cutoff_value"])
                    > Fraction(selected[index]["cutoff_value"])
                    for index in range(12)),
                ("strictly growing cutoff values", intercept))
    model = {
        "edges": "E_n={b,a_n,c_n}",
        "weights": "w(b)=A,v(b)=0; w(a_n)=1,v(a_n)=0; w(c_n)=v(c_n)=2^(-n-1)",
        "parameter_range": "A>0 arbitrary",
        "cutoff_value": "G(t)=sum_{n>=0}min(1,(1+t)*2^(-n-1))",
        "ray_value": "F(t)=min(A,G(t))",
        "eventual_ray_value": "A",
        "eta": "0",
        "gamma": "A",
        "exact_late_visible_set": "{{b}}",
        "secondary_optimal_set": "{{b}}",
        "value_relative_visible_set": "{{b}}",
        "time_relative_visible_set": "{{b} union A_set: A_set subset N} union {{a_n:n in N}}",
        "absolute_level_union_closure": "{{b} union A_set: A_set subset N}",
        "cutoff_sequence": "S_K={a_n:n<K} union {c_n:n>=K} at t_K=2^K",
        "cutoff_value_at_doubling_time": "G(2^K)=K+1+2^(-K)",
        "late_gap": "K+1+2^(-K)-A",
        "late_time_relative_gap": "(K+1+2^(-K)-A)/2^K -> 0",
        "late_value_relative_gap": "(K+1+2^(-K)-A)/A -> infinity",
        "same_sequence_separates_normalizations": True,
        "infinite_base_point_time_relative_visible": True,
        "infinite_base_point_value_relative_visible": False,
        "value_relative_strictly_smaller_than_time_relative": True,
    }
    return {
        "parameter_certificate_count": len(rows),
        "late_parameter_certificate_count": sum(row["late"] for row in rows),
        "cutoff_edge_check_count": sum(
            row["left_strict_edge_count"] + row["right_checked_edge_count"]
            for row in rows),
        "intercept_values": [str(value) for value in INTERCEPTS],
        "certificates": rows,
        "model": model,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_value_relative_audit()
    infinite = infinite_value_relative_audit()
    require(finite["violation_count"] == 0 and infinite["violation_count"] == 0,
            "round-63 audit violation")
    return {
        "value_relative_phase_law": {
            "relative_gap": "d_alpha/F(t_alpha) -> 0",
            "finite_secondary_intercept_assumed": True,
            "positive_slope_equivalent_to_time_relative": True,
            "positive_slope_visible_set": "V_rel from round 62",
            "zero_slope_positive_intercept_visible_set": "M_*",
            "zero_slope_positive_intercept_base_converges_to_gamma": True,
            "zero_slope_positive_intercept_direction_converges_to_zero": True,
            "zero_slope_positive_intercept_weighted_direction_vanishes": True,
            "zero_slope_positive_intercept_constant_sequence_realization": True,
            "zero_slope_zero_intercept_ratio_undefined": True,
            "common_limit_iff_phase_visible_set_singleton": True,
            "infinite_secondary_intercept_classified": False,
            "arbitrary_infinite_input_decision_procedure": False,
            "general_sequential_realization_claimed": False,
            "solver_used": False,
            "reads_target_coefficients": False,
        },
        "finite_value_relative_audit": finite,
        "infinite_value_relative_audit": infinite,
        "violation_count": 0,
    }


def witness_payload(result: dict) -> dict:
    require(result["violation_count"] == 0, "cannot witness a failed audit")
    result_bytes = canonical_bytes(result)
    claims = [
        {
            "id": "B01-T167",
            "statement": "Under the finite-secondary-intercept hypotheses, value-relative gaps d_alpha/F(t_alpha) tending to zero have a two-phase classification: if eta>0 they are equivalent to time-relative gaps and have exactly the round-62 visible closure; if eta=0<gamma their visible set is exactly the secondary-optimal set M_*, with base cost converging to gamma and weighted direction residual converging to zero, and every M_* point is realized by an ordinary constant sequence. When eta=gamma=0 the denominator is identically zero and the ratio is undefined.",
            "proof_scope": "arbitrary nonempty ground set; finite nonempty actual edges; nonnegative extended-real vertex weights; a two-cost-finite transversal; finite gamma",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
        {
            "id": "B01-T168",
            "statement": "For every A>0, a three-element-edge cutoff model has eta=0, gamma=A and eventual ray value A. Its cutoff sequence S_K at time 2^K has G(2^K)=K+1+2^(-K); in the late phase its time-relative gap tends to zero while its value-relative gap tends to infinity. The sequence converges to an infinite-base-cost point in the time-relative visible set, whereas the value-relative visible set is the singleton secondary-optimal set {{b}}.",
            "proof_scope": "an explicit countable hypergraph with finite actual edges and arbitrary positive rational or real intercept A",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
    ]
    return {
        "schema": "typeb.branch01.value-relative-phase.witness.v1",
        "branch": "branch01",
        "round": 63,
        "claim_ids": [claim["id"] for claim in claims],
        "claims": claims,
        "previous_round_commit": None,
        "previous_round_witness": path_label(PREVIOUS_WITNESS),
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "general_proof": result["value_relative_phase_law"],
        "finite_audit_boundary": "Complete enumeration of all 93978 finite size<=3 hypergraph/ordinary-weight systems only; no finite enumeration is exported to an arbitrary infinite model.",
        "infinite_audit_boundary": "The countable cutoff model uses explicit per-edge minima, geometric tails and exact rational certificates; no infinite search is claimed.",
        "normalization_boundary": "Only d/F(t) is newly classified under finite gamma. The eta=gamma=0 zero denominator is excluded, and infinite gamma is not classified by this result.",
        "sequential_boundary": "Constant-sequence realization is proved for M_* when eta=0<gamma and for the explicit cutoff sequence. No general sequential realization is asserted for the positive-slope closure.",
        "git_boundary": "NO_GIT_METADATA: local commit not performed",
        "result": result,
        "result_canonical_sha256": hashlib.sha256(result_bytes).hexdigest(),
        "result_canonical_bytes": len(result_bytes),
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw.decode())
    current = witness_payload(build_audit())
    require(saved["round"] == 63, ("witness round", saved.get("round")))
    require(saved["schema"] == "typeb.branch01.value-relative-phase.witness.v1",
            "witness schema")
    require(saved["claim_ids"] == ["B01-T167", "B01-T168"], "claim identifiers")
    require(saved["previous_round_commit"] is None, "no fabricated local commit")
    require(saved["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness identity")
    require(saved == current, "saved witness differs from fresh deterministic audit")
    return {
        "status": "verified", "round": 63, "witness": path_label(path),
        "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw),
        "claim_count": 2,
    }


def write_unique_witness(path: Path = WITNESS) -> dict:
    """Exclusive creation is the only write path; there is no force option."""
    path = Path(path)
    require(not path.exists(), ("unique witness already exists", str(path)))
    raw = canonical_bytes(audit_payload())
    require(json.loads(raw.decode())["round"] == 63, "round-63 serialization")
    with path.open("xb") as stream:
        stream.write(raw)
    require(path.read_bytes() == raw, "unique witness write mismatch")
    return {
        "status": "written", "witness": path_label(path),
        "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--write-witness", action="store_true")
    args = parser.parse_args()
    require(not (args.verify and args.write_witness), "verify and write are exclusive")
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
                "status": "ok", "round": 63,
                "result_sha256": payload["result_canonical_sha256"],
                "result_bytes": payload["result_canonical_bytes"],
                "finite_systems": payload["result"]["finite_value_relative_audit"]["system_count"],
                "violation_count": payload["result"]["violation_count"],
            }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
