"""Round 62: relative-gap visible closure and infinite-base-cost boundaries.

The general theorem is proved in the round-62 theorem document.  Finite
hypergraphs occur only in a separately named exhaustive audit.  The two infinite
models use explicit transversal rules, geometric tails and exact rational
arithmetic.  No saved target, solver or coefficient search is used.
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
WITNESS = ROOT / "见证/运输/branch01-relative-visible-closure.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-approximate-visible-hierarchy.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "50a3751fcf488e892cea2ced043f20c6fa35fe7b90318539dca9bd90b1ead8fb"
)
INFINITE = None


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


def finite_relative_audit() -> dict:
    """Enumerate all finite size<=3 targets; this is not the infinite proof."""
    counts = {
        "universe_size_total": 0,
        "hypergraph_count": 0,
        "system_count": 0,
        "transversal_cost_row_count": 0,
        "transversal_total": 0,
        "late_value_check_count": 0,
        "relative_gap_identity_check_count": 0,
        "relative_constant_sequence_limit_check_count": 0,
        "absolute_union_membership_check_count": 0,
        "eta_direction_transversal_total": 0,
        "relative_visible_transversal_total": 0,
        "positive_relative_limit_total": 0,
        "nonsecondary_relative_visible_total": 0,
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
                    counts["transversal_cost_row_count"] += len(rows)
                    counts["transversal_total"] += len(rows)
                    (_, _, eta, gamma, horizon) = secondary.actual_parameters(rows)
                    times = (horizon + 1, horizon + 2)
                    values = tuple(secondary.ray_value(rows, time) for time in times)
                    for value, time in zip(values, times):
                        counts["late_value_check_count"] += 1
                        require(value == gamma + eta * time,
                                ("late ray value", value, gamma, eta, time))
                    for selected, base, direction in rows:
                        require(base is not INFINITE and direction is not INFINITE,
                                "finite target costs must be finite")
                        relative_limit = direction - eta
                        require(relative_limit >= 0,
                                ("finite-cost direction lower bound", selected))
                        counts["relative_constant_sequence_limit_check_count"] += 1
                        counts["absolute_union_membership_check_count"] += 1
                        is_visible = direction == eta
                        counts["eta_direction_transversal_total"] += is_visible
                        counts["relative_visible_transversal_total"] += is_visible
                        counts["positive_relative_limit_total"] += not is_visible
                        counts["nonsecondary_relative_visible_total"] += (
                            is_visible and base > gamma)
                        if is_visible:
                            require(base >= gamma,
                                    ("secondary intercept lower bound", selected))
                            require(relative_limit == 0, selected)
                        else:
                            require(relative_limit > 0, selected)
                        for time, value in zip(times, values):
                            gap = secondary.line_cost(base, direction, time) - value
                            relative_gap = gap / time
                            expected = (base / time + relative_limit
                                        - gamma / time)
                            counts["relative_gap_identity_check_count"] += 1
                            require(gap >= 0 and relative_gap == expected,
                                    ("relative gap identity", selected, time,
                                     gap, relative_gap, expected))
    expected = {
        "universe_size_total": 6,
        "hypergraph_count": 138,
        "system_count": 93978,
        "transversal_cost_row_count": 270405,
        "transversal_total": 270405,
        "late_value_check_count": 187956,
        "relative_gap_identity_check_count": 540810,
        "relative_constant_sequence_limit_check_count": 270405,
        "absolute_union_membership_check_count": 270405,
    }
    for name, value in expected.items():
        require(counts[name] == value, (name, counts[name], value))
    require(counts["relative_visible_transversal_total"]
            == counts["eta_direction_transversal_total"], "relative finite closure")
    require(counts["positive_relative_limit_total"]
            == counts["transversal_total"] - counts["eta_direction_transversal_total"],
            "positive relative limits")
    return counts


def triple_gap_certificate(index: int) -> dict:
    """The K-th finite-base transversal in the three-element-edge model."""
    require(type(index) is int and index >= 0, ("triple index", index))
    tail = Fraction(1, 1 << index)
    prefix_checks = []
    for length in range(1, 6):
        endpoint = index + length
        partial = sum((Fraction(1, 1 << (power + 1))
                       for power in range(index, endpoint)), Fraction(0))
        remainder = Fraction(1, 1 << endpoint)
        require(partial == tail - remainder and remainder > 0,
                ("geometric tail", index, length, partial, remainder))
        prefix_checks.append({
            "length": length,
            "partial_tail": str(partial),
            "remainder": str(remainder),
        })
    base = index + tail
    direction = tail
    time = Fraction(1 << index)
    gap = base + time * direction
    relative_gap = gap / time
    elementary_bound = Fraction(index + 2, 1 << index)
    require(gap == index + tail + 1, ("triple gap", index, gap))
    require(relative_gap <= elementary_bound,
            ("triple relative bound", index, relative_gap, elementary_bound))
    require(index < time, ("triple time growth", index, time))
    return {
        "index": index,
        "time": str(time),
        "base_cost": str(base),
        "direction_cost": str(direction),
        "gap": str(gap),
        "relative_gap": str(relative_gap),
        "elementary_bound": str(elementary_bound),
        "prefix_tail_checks": prefix_checks,
        "b_selected": False,
        "a_indices": list(range(index)),
        "c_indices_from": index,
        "matches_infinite_base_limit_through_prefix": index,
        "base_cost_finite": True,
        "direction_cost_finite": True,
    }


def star_branch_certificate(index: int) -> dict:
    """Finite-base points converge in the non-isolated branch, never to R_0."""
    require(type(index) is int and index >= 0, ("star index", index))
    time = Fraction(1 << index)
    base = Fraction(index)
    direction = Fraction(1)
    value = time
    gap = base + time * direction - value
    relative_gap = gap / time
    require(gap == index and relative_gap == Fraction(index, 1 << index),
            ("star branch gap", index, gap, relative_gap))
    return {
        "index": index,
        "time": str(time),
        "finite_branch_base_cost": str(base),
        "finite_branch_direction_cost": "1",
        "eta": "1",
        "gamma": "0",
        "ray_value": str(value),
        "gap": str(gap),
        "relative_gap": str(relative_gap),
        "b_selected": True,
        "a0_selected": True,
        "additional_a_count": index,
    }


def infinite_relative_audit() -> dict:
    """Proof-derived certificates for the two infinite transversal models."""
    triple = [triple_gap_certificate(index) for index in range(13)]
    star = [star_branch_certificate(index) for index in range(13)]
    for row in triple:
        require(Fraction(row["direction_cost"]) > 0, "triple finite approximants")
        require(Fraction(row["base_cost"]) >= 0, "finite triple base cost")
    require(all(Fraction(triple[index + 1]["relative_gap"])
                < Fraction(triple[index]["relative_gap"])
                for index in range(12)), "triple relative gaps vanish monotonically")
    require(all(Fraction(star[index + 1]["relative_gap"])
                < Fraction(star[index]["relative_gap"])
                for index in range(2, 12)), "star branch relative-gap tail vanishes")
    triple_law = {
        "edges": "E_n={b,a_n,c_n}",
        "weights": "w(b)=v(b)=0; w(a_n)=1,v(a_n)=0; w(c_n)=v(c_n)=2^(-n-1)",
        "ray_value": "0",
        "eta": "0",
        "gamma": "0",
        "exact_visible_set": "{{b}}",
        "absolute_level_union": "{{b} union A: A subset N is finite}",
        "absolute_level_union_closure": "{{b} union A: A subset N is arbitrary}",
        "relative_visible_set": "{{b} union A: A subset N} union {{a_n:n in N}}",
        "infinite_base_limit": "{a_n:n in N}",
        "infinite_base_limit_direction": "0",
        "infinite_base_limit_in_relative_visible_set": True,
        "infinite_base_limit_in_absolute_union_closure": False,
        "ordinary_sequence_realization": "S_K at time 2^K",
        "absolute_union_closure_is_strict_subset": True,
    }
    star_law = {
        "edges": "{a_0}; {a_n,b} for n>=0",
        "weights": "w(a_0)=v(a_0)=0; w(b)=0,v(b)=1; w(a_n)=1,v(a_n)=0 for n>=1",
        "ray_value": "t",
        "eta": "1",
        "gamma": "0",
        "finite_base_transversals": "b is selected and only finitely many positive-index a_n are selected",
        "relative_visible_set": "{{a_0,b} union A: A subset positive integers is arbitrary}",
        "isolated_point": "{a_n:n>=0}",
        "isolated_point_base_cost": "infinity",
        "isolated_point_direction_cost": "0",
        "direction_upper_bound_holds": True,
        "isolated_point_in_relative_visible_set": False,
        "direction_upper_bound_is_sufficient": False,
    }
    return {
        "triple_gap_certificate_count": len(triple),
        "triple_prefix_tail_check_count": sum(
            len(row["prefix_tail_checks"]) for row in triple),
        "star_branch_certificate_count": len(star),
        "triple_certificates": triple,
        "star_certificates": star,
        "triple_model": triple_law,
        "isolated_star_model": star_law,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_relative_audit()
    infinite = infinite_relative_audit()
    require(finite["violation_count"] == 0 and infinite["violation_count"] == 0,
            "round-62 audit violation")
    return {
        "general_relative_closure_law": {
            "relative_gap": "d_alpha/t_alpha -> 0",
            "ray_value_decomposition": "F(t)=eta*t+H(t), 0<=H(t)<=gamma",
            "core_identity": "w(S_alpha)+t_alpha*(v(S_alpha)-eta)=H(t_alpha)+d_alpha",
            "eventual_finite_base_cost": True,
            "direction_convergence": True,
            "base_cost_divided_by_time_vanishes": True,
            "visible_set_formula": "intersection_{epsilon>0} closure({R:w(R)<infinity and v(R)<=eta+epsilon})",
            "visible_set_nonempty": True,
            "visible_set_compact": True,
            "contained_in_direction_upper_level": "v(R)<=eta",
            "finite_cost_part_formula": "{R:w(R)<infinity and v(R)=eta}",
            "absolute_level_union_formula": "{R:w(R)<infinity and v(R)=eta}",
            "absolute_union_closure_subset_relative_visible_set": True,
            "common_limit_iff_visible_set_singleton": True,
            "ordinary_sequence_realization_for_every_general_point": False,
            "general_net_realization": True,
            "relative_gap_divided_by_ray_value_classified_when_eta_zero": False,
            "arbitrary_infinite_input_decision_procedure": False,
            "solver_used": False,
            "reads_target_coefficients": False,
        },
        "finite_relative_audit": finite,
        "infinite_relative_audit": infinite,
        "violation_count": 0,
    }


def witness_payload(result: dict) -> dict:
    require(result["violation_count"] == 0, "cannot witness a failed audit")
    result_bytes = canonical_bytes(result)
    claims = [
        {
            "id": "B01-T165",
            "statement": "For relative gaps d_alpha/t_alpha tending to zero, the exact visible cluster set is the nested closure intersection of finite-base-cost transversals with v<=eta+epsilon; it is nonempty compact, its finite-base-cost part is exactly the eta-direction set, and all such nets have a common limit iff this set is a singleton.",
            "proof_scope": "arbitrary nonempty ground set; finite nonempty actual edges; nonnegative extended-real vertex weights; existence of a two-cost-finite transversal; finite gamma",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
        {
            "id": "B01-T166",
            "statement": "A three-element-edge model realizes an infinite-base-cost relative-visible point by an ordinary sequence and makes the relative visible set strictly larger than the closure of the union of every finite absolute-error level; a separate isolated-star model has an infinite-base-cost point with v<eta that is not relatively visible, so v<=eta alone is insufficient.",
            "proof_scope": "two explicit countable hypergraphs with finite actual edges and exact geometric or integer weights",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
    ]
    return {
        "schema": "typeb.branch01.relative-visible-closure.witness.v1",
        "branch": "branch01",
        "round": 62,
        "claim_ids": [claim["id"] for claim in claims],
        "claims": claims,
        "previous_round_commit": None,
        "previous_round_witness": path_label(PREVIOUS_WITNESS),
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "general_proof": result["general_relative_closure_law"],
        "finite_audit_boundary": "Complete enumeration of all 93978 finite size<=3 hypergraph/ordinary-weight systems only; no finite enumeration is exported to an arbitrary infinite model.",
        "infinite_audit_boundary": "The countable models use explicit transversal rules, geometric tails and exact rational identities; no infinite search is claimed.",
        "topological_boundary": "General realization uses nets. Ordinary sequences are certified only for the explicit three-element-edge model; no metrizability or general sequential realization is assumed.",
        "model_boundary": "The quotient d/F(t) is not classified when eta=0; arbitrary infinite-input decidability and other relative-error normalizations are not claimed.",
        "git_boundary": "NO_GIT_METADATA: local commit not performed",
        "result": result,
        "result_canonical_sha256": hashlib.sha256(result_bytes).hexdigest(),
        "result_canonical_bytes": len(result_bytes),
    }


def audit_payload() -> dict:
    result = build_audit()
    return witness_payload(result)


def verify_witness(path: Path = WITNESS) -> dict:
    """Read and rebuild; never repair or overwrite the saved witness."""
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw.decode())
    current = witness_payload(build_audit())
    require(saved["round"] == 62, ("witness round", saved.get("round")))
    require(saved["schema"] == "typeb.branch01.relative-visible-closure.witness.v1",
            "witness schema")
    require(saved["claim_ids"] == ["B01-T165", "B01-T166"], "claim identifiers")
    require(saved["previous_round_commit"] is None, "no fabricated local commit")
    require(saved["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness identity")
    require(saved == current, "saved witness differs from fresh deterministic audit")
    return {
        "status": "verified",
        "round": 62,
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
    require(json.loads(raw.decode())["round"] == 62, "round-62 serialization")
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
                "status": "ok", "round": 62,
                "result_sha256": payload["result_canonical_sha256"],
                "result_bytes": payload["result_canonical_bytes"],
                "finite_systems": payload["result"]["finite_relative_audit"]["system_count"],
                "violation_count": payload["result"]["violation_count"],
            }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
