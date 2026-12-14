"""Round 64: relative visibility without a finite secondary intercept.

The arbitrary-ground-set proofs are in the round-64 theorem document.  Finite
hypergraphs are a separately named exhaustive identity audit.  The countable
models use proof-derived per-edge choices, exact rationals and explicit inverse
lower bounds.  No saved target, solver or coefficient search is used.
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
WITNESS = ROOT / "见证/运输/branch01-unbounded-intercept-visibility.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-value-relative-phase.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "ab96dde2f54840ff107319e192f8a9760e077090a258a0073acca60a3ef893e9"
)
INFINITE = None
SWITCH_INDICES = tuple(range(10))
SEQUENCE_INDICES = tuple(range(13))
OBSTRUCTION_INDICES = tuple(range(4, 13))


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


def finite_unbounded_audit() -> dict:
    """Enumerate finite size<=3 targets; finite gamma infinity is impossible."""
    counts = {
        "universe_size_total": 0,
        "hypergraph_count": 0,
        "system_count": 0,
        "transversal_total": 0,
        "late_value_check_count": 0,
        "finite_cost_direction_lower_bound_check_count": 0,
        "positive_slope_system_count": 0,
        "zero_slope_positive_intercept_system_count": 0,
        "zero_slope_zero_intercept_system_count": 0,
        "positive_slope_normalization_identity_check_count": 0,
        "zero_slope_allocation_identity_check_count": 0,
        "unbounded_intercept_system_count": 0,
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
                                ("late value", value, gamma, eta, time))
                    counts["positive_slope_system_count"] += eta > 0
                    counts["zero_slope_positive_intercept_system_count"] += (
                        eta == 0 and gamma > 0)
                    counts["zero_slope_zero_intercept_system_count"] += (
                        eta == 0 and gamma == 0)
                    for selected, base, direction in rows:
                        require(base is not INFINITE and direction is not INFINITE,
                                "finite target costs must be finite")
                        counts["finite_cost_direction_lower_bound_check_count"] += 1
                        require(direction >= eta,
                                ("finite-cost direction lower bound", selected))
                        for time, value in zip(times, values):
                            gap = secondary.line_cost(base, direction, time) - value
                            require(gap >= 0, ("nonnegative gap", selected, time))
                            if eta > 0:
                                left = gap / value
                                right = (gap / time) / (value / time)
                                counts["positive_slope_normalization_identity_check_count"] += 1
                                require(left == right,
                                        ("positive-slope normalization", selected, time))
                            elif gamma > 0:
                                allocation = (base + time * direction) / gamma
                                counts["zero_slope_allocation_identity_check_count"] += 1
                                require(value == gamma
                                        and allocation == 1 + gap / gamma,
                                        ("zero-slope allocation", selected, time))
                            else:
                                require(value == 0,
                                        ("zero denominator", selected, time))
    expected = {
        "universe_size_total": 6,
        "hypergraph_count": 138,
        "system_count": 93978,
        "transversal_total": 270405,
        "late_value_check_count": 187956,
        "finite_cost_direction_lower_bound_check_count": 270405,
        "positive_slope_system_count": 74490,
        "zero_slope_positive_intercept_system_count": 14094,
        "zero_slope_zero_intercept_system_count": 5394,
        "unbounded_intercept_system_count": 0,
    }
    for name, value in expected.items():
        require(counts[name] == value, (name, counts[name], value))
    return counts


def slow_weight(index: int) -> Fraction:
    """r_n=2^(-2^n), with integer exponents evaluated exactly."""
    require(type(index) is int and index >= 0, ("slow-weight index", index))
    return Fraction(1, 1 << (1 << index))


def ratio_term(index: int, offset: int) -> tuple[Fraction, Fraction, int]:
    """Return r_(n+j)/r_n, its geometric bound and the exact exponent."""
    require(type(offset) is int and offset >= 0, ("ratio offset", offset))
    exponent = (1 << (index + offset)) - (1 << index)
    require(exponent >= offset, ("super-geometric exponent", index, offset, exponent))
    term = Fraction(1, 1 << exponent)
    bound = Fraction(1, 1 << offset)
    require(term <= bound, ("super-geometric bound", index, offset))
    return term, bound, exponent


def good_switch_certificate(index: int) -> dict:
    """At s_K=2^(2^K)-1 the first K slow edges have switched."""
    require(type(index) is int and index >= 0, ("switch index", index))
    time = Fraction((1 << (1 << index)) - 1)
    current = slow_weight(index)
    require((1 + time) * current == 1, ("switch equality", index))
    for position in range(index):
        require((1 + time) * slow_weight(position) > 1,
                ("switch left", index, position))
    for position in range(index + 1, index + 5):
        require((1 + time) * slow_weight(position) < 1,
                ("switch right", index, position))
    rows = []
    for offset in range(5):
        term, bound, exponent = ratio_term(index, offset)
        rows.append({"offset": offset, "exponent": exponent,
                     "term": str(term), "geometric_bound": str(bound)})
    prefix = sum((Fraction(row["term"]) for row in rows), Fraction(0))
    require(1 <= prefix < 2, ("tail-ratio prefix", index, prefix))
    direction_upper = 2 * current
    allocation_bound = None if index == 0 else str(Fraction(2, index))
    return {
        "index": index,
        "time": str(time),
        "current_weight": str(current),
        "left_strict_edge_count": index,
        "right_strict_edge_count": 4,
        "tail_ratio_checks": rows,
        "tail_ratio_checked_prefix": str(prefix),
        "tail_ratio_upper_bound": "2",
        "direction_upper_bound": str(direction_upper),
        "weighted_direction_over_value_elementary_bound": allocation_bound,
        "transversal": "x_n for n<K; y_n for n>=K",
        "exact_optimal_gap": "0",
        "value_relative_gap": "0",
        "base_cost": "K+sum_{n>=K}r_n",
        "direction_cost": "sum_{n>=K}r_n",
        "ray_value": "K+sum_{n>=K}r_n/r_K",
        "base_over_value_tends_to_one": True,
        "weighted_direction_over_value_tends_to_zero": True,
    }


def saturated_count(time: Fraction) -> int:
    count = 0
    while (1 + time) * slow_weight(count) > 1:
        count += 1
    return count


def strict_sequence_certificate(index: int) -> dict:
    """A time-relative sequence whose bad component supplies the entire gap."""
    require(type(index) is int and index >= 0, ("strict sequence index", index))
    time = Fraction(1 << index)
    count = saturated_count(time)
    for position in range(count):
        require((1 + time) * slow_weight(position) > 1,
                ("strict good left", index, position))
    for position in range(count, count + 5):
        require((1 + time) * slow_weight(position) <= 1,
                ("strict good right", index, position))
    tail_checks = []
    for offset in range(5):
        term, bound, exponent = ratio_term(count, offset)
        tail_checks.append({"offset": offset, "exponent": exponent,
                            "term": str(term), "geometric_bound": str(bound)})
    bad_tail = Fraction(1, 1 << index)
    bad_base = index + bad_tail
    gap = bad_base + time * bad_tail
    require(gap == index + 1 + bad_tail, ("strict gap", index, gap))
    time_ratio = gap / time
    elementary_bound = Fraction(index + 2, 1 << index)
    require(time_ratio <= elementary_bound,
            ("strict time-relative bound", index, time_ratio, elementary_bound))
    return {
        "index": index,
        "time": str(time),
        "good_saturated_count": count,
        "good_checked_tail_start": count,
        "good_tail_checks": tail_checks,
        "good_exact_optimal_gap": "0",
        "bad_base_cost": str(bad_base),
        "bad_direction_cost": str(bad_tail),
        "global_gap": str(gap),
        "time_relative_gap": str(time_ratio),
        "time_relative_elementary_bound": str(elementary_bound),
        "good_transversal": "x_n when (1+t)r_n>1; y_n otherwise",
        "bad_transversal": "a_n for n<K; c_n for n>=K; b absent",
        "limit_good_coordinates": "x_n eventually for every fixed n",
        "limit_bad_coordinates": "a_n eventually for every fixed n; b and c_n absent",
    }


def obstruction_certificate(size: int) -> dict:
    """The inverse lower bound divided by p*2^(p+1), for p>=4."""
    require(type(size) is int and size >= 4, ("obstruction size", size))
    exponent = 1 << (size - 3)
    inverse_lower = Fraction((1 << exponent) - 1)
    direction_lower = Fraction(1, 1 << (size + 1))
    lower = inverse_lower * direction_lower / size
    require(lower == (inverse_lower / (size * (1 << (size + 1)))),
            ("obstruction formula", size))
    return {
        "selected_unit_vertex_count": size,
        "direction_cost_lower_bound": str(direction_lower),
        "inverse_time_strict_lower_bound": str(inverse_lower),
        "weighted_direction_over_value_lower_bound": str(lower),
        "growth_exponent": (1 << (size - 3)) - size,
        "earliest_unsaturated_index_bound": size - 2,
        "good_inverse_argument": "T(p)>2^(2^(p-3))-1",
        "bad_direction_argument": "among indices 0,...,p at least one c_n is selected",
    }


def infinite_unbounded_audit() -> dict:
    switches = [good_switch_certificate(index) for index in SWITCH_INDICES]
    sequences = [strict_sequence_certificate(index) for index in SEQUENCE_INDICES]
    obstructions = [obstruction_certificate(size) for size in OBSTRUCTION_INDICES]
    require(all(Fraction(switches[index + 1]["direction_upper_bound"])
                < Fraction(switches[index]["direction_upper_bound"])
                for index in range(len(switches) - 1)),
            "slow-switch directions vanish")
    require(all(Fraction(sequences[index + 1]["time_relative_gap"])
                < Fraction(sequences[index]["time_relative_gap"])
                for index in range(2, len(sequences) - 1)),
            "strict-sequence time-relative tail vanishes")
    require(Fraction(obstructions[3]["weighted_direction_over_value_lower_bound"]) > 1,
            "obstruction exceeds one from p=7")
    require(all(Fraction(obstructions[index + 1]["weighted_direction_over_value_lower_bound"])
                > Fraction(obstructions[index]["weighted_direction_over_value_lower_bound"])
                for index in range(3, len(obstructions) - 1)),
            "obstruction sample tail grows")
    model = {
        "good_edges": "G_n={x_n,y_n}",
        "good_weights": "x_n:(1,0); y_n:(r_n,r_n); r_n=2^(-2^n)",
        "bad_edges": "E_n={b,a_n,c_n}",
        "bad_weights": "b:(0,0); a_n:(1,0); c_n:(q_n,q_n); q_n=2^(-n-1)",
        "components": "disjoint union; transversals and costs are componentwise products and sums",
        "good_ray_value": "G(t)=sum_{n>=0}min(1,(1+t)r_n)",
        "bad_ray_value": "0",
        "global_ray_value": "G(t)",
        "eta": "0",
        "gamma": "infinity",
        "good_ray_value_properties": "finite, continuous, strictly increasing, unbounded, G(t)/t decreasing to 0",
        "good_inverse": "T=G^(-1) on (G(0),infinity); T(h)/h is nondecreasing",
        "good_inverse_lower_bound": "T(p)>2^(2^(p-3))-1 for p>=4",
        "time_relative_sequence": "P(2^K) union S_K, with P good-optimal and S_K the bad cutoff",
        "time_relative_gap": "(K+1+2^(-K))/2^K -> 0",
        "limit_point": "R_*={x_n:n>=0} union {a_n:n>=0}",
        "limit_point_base_cost": "infinity",
        "limit_point_direction_cost": "0",
        "limit_point_time_relative_visible": True,
        "limit_point_value_relative_visible": False,
        "value_relative_strictly_smaller_than_time_relative": True,
        "infinite_base_zero_direction_sufficient": False,
        "bad_branch_unit_count": "p=number of selected a_n; p tends to infinity for any net converging to R_*",
        "bad_branch_direction_lower_bound": "v_b>=2^(-p-1)",
        "bad_branch_base_cost": "w_b=p+v_b>=p",
        "normalized_obstruction": "t*v_b/G(t)>=T(p)*2^(-p-1)/p -> infinity",
        "good_exact_optimal_limit": "{x_n:n>=0} union {b}",
        "good_exact_optimal_limit_value_relative_visible": True,
        "exact_global_value_visible_set_computed": False,
    }
    return {
        "switch_certificate_count": len(switches),
        "switch_edge_comparison_count": sum(
            row["left_strict_edge_count"] + 1 + row["right_strict_edge_count"]
            for row in switches),
        "switch_geometric_term_count": sum(
            len(row["tail_ratio_checks"]) for row in switches),
        "strict_sequence_count": len(sequences),
        "strict_good_edge_comparison_count": sum(
            row["good_saturated_count"] + 5 for row in sequences),
        "strict_geometric_term_count": sum(
            len(row["good_tail_checks"]) for row in sequences),
        "time_relative_vanishing_bound_check_count": len(sequences),
        "obstruction_certificate_count": len(obstructions),
        "switch_certificates": switches,
        "strict_sequence_certificates": sequences,
        "obstruction_certificates": obstructions,
        "strict_separation_model": model,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_unbounded_audit()
    infinite = infinite_unbounded_audit()
    require(finite["violation_count"] == 0 and infinite["violation_count"] == 0,
            "round-64 audit violation")
    return {
        "unbounded_intercept_visibility_law": {
            "gamma_range": "[0,infinity]",
            "time_relative_gap": "d_alpha/t_alpha -> 0",
            "time_relative_visible_set": "intersection_{epsilon>0} closure({R:w(R)<infinity,v(R)<=eta+epsilon})",
            "time_relative_visible_set_nonempty_compact": True,
            "time_relative_visible_set_contained_in_direction_upper_level": True,
            "time_relative_finite_cost_part": "{R:w(R)<infinity,v(R)=eta}; possibly empty",
            "time_relative_general_net_realization": True,
            "time_relative_common_limit_iff_singleton": True,
            "finite_absolute_error_union_extension_claimed": False,
            "positive_slope_value_relative_equivalent_to_time_relative": True,
            "positive_slope_value_relative_visible_set": "V_rel without a finite-gamma assumption",
            "zero_slope_infinite_intercept_value_relative_gap": "d_alpha/H(t_alpha) -> 0",
            "late_near_optimal_pairs": "B_{n,m}={R:w(R)<infinity and exists t>=m,H(t)>0,d_t(R)/H(t)<=1/n}",
            "zero_slope_infinite_intercept_visible_set": "V_infinity=intersection_{n,m>=1}closure(B_{n,m})",
            "nested_closure_uses_single_transversal_and_single_witness_time": True,
            "zero_slope_infinite_intercept_visible_set_nonempty_compact": True,
            "zero_slope_infinite_intercept_base_cost_tends_to_infinity": True,
            "zero_slope_infinite_intercept_direction_tends_to_zero": True,
            "zero_slope_infinite_intercept_base_over_time_tends_to_zero": True,
            "zero_slope_infinite_intercept_normalized_cost_sum_tends_to_one": True,
            "zero_slope_infinite_intercept_visible_subset": "{R:w(R)=infinity,v(R)=0}",
            "zero_slope_infinite_intercept_visible_subset_of_V_rel": True,
            "zero_slope_infinite_intercept_common_limit_iff_singleton": True,
            "zero_slope_finite_positive_intercept_previous_phase_unchanged": True,
            "zero_value_denominator_excluded": True,
            "general_sequential_realization_claimed": False,
            "arbitrary_infinite_input_decision_procedure": False,
            "solver_used": False,
            "reads_target_coefficients": False,
        },
        "finite_unbounded_audit": finite,
        "infinite_unbounded_audit": infinite,
        "violation_count": 0,
    }


def witness_payload(result: dict) -> dict:
    require(result["violation_count"] == 0, "cannot witness a failed audit")
    result_bytes = canonical_bytes(result)
    claims = [
        {
            "id": "B01-T169",
            "statement": "Without any finiteness assumption on the secondary intercept gamma, the time-relative visible cluster set is the nested closure intersection of finite-base-cost transversals with v<=eta+epsilon. It is nonempty compact, contained in v<=eta, its finite-base-cost part is exactly v=eta (possibly empty), every point has a convergent product-net realization, and a common limit exists iff the set is a singleton. If eta>0, value-relative and time-relative gaps are equivalent even when gamma is infinite and have this same visible set. No extension of the finite absolute-error hierarchy formula is asserted.",
            "proof_scope": "arbitrary nonempty ground set; finite nonempty actual edges; nonnegative extended-real vertex weights; a two-cost-finite transversal; arbitrary gamma in [0,infinity]",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
        {
            "id": "B01-T170",
            "statement": "When eta=0 and gamma is infinite, define B_{n,m} using one finite-base-cost transversal and one witness time t>=m with H(t)>0 and d_t(R)/H(t)<=1/n. The value-relative visible set is exactly the intersection of the closures of B_{n,m}; it is nonempty compact and contained in both the time-relative visible set and {w=infinity,v=0}. Every value-relative net has w tending to infinity, v and w/t tending to zero, and w/H+t*v/H tending to one. Every visible point has a convergent net realization, and a common limit exists iff the visible set is a singleton.",
            "proof_scope": "arbitrary nonempty ground set; finite nonempty actual edges; nonnegative extended-real weights; eta=0 and gamma=infinity; general nets rather than asserted ordinary sequences",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
        {
            "id": "B01-T171",
            "statement": "A disjoint-union model combines a slow good binary-edge component with r_n=2^(-2^n) and a zero-valued bad three-element-edge component with q_n=2^(-n-1). It has eta=0 and gamma=infinity. Good exact minimizers at 2^K plus the bad cutoff S_K converge to R_* with infinite base cost and zero direction cost, while their time-relative gap vanishes. Nevertheless R_* is not value-relative visible: along any net converging to R_*, the bad unit count p tends to infinity and the normalized weighted direction is at least T(p)/(p*2^(p+1)), which tends to infinity because T(p)>2^(2^(p-3))-1. Hence the value-relative visible set is strictly smaller than the time-relative visible set, and w=infinity,v=0 is not sufficient.",
            "proof_scope": "one explicit countable hypergraph with finite two- and three-element actual edges and exact super-geometric or geometric rational weights",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
    ]
    return {
        "schema": "typeb.branch01.unbounded-intercept-visibility.witness.v1",
        "branch": "branch01",
        "round": 64,
        "claim_ids": [claim["id"] for claim in claims],
        "claims": claims,
        "previous_round_commit": None,
        "previous_round_witness": path_label(PREVIOUS_WITNESS),
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "general_proof": result["unbounded_intercept_visibility_law"],
        "finite_audit_boundary": "Complete enumeration of all 93978 finite size<=3 hypergraph/ordinary-weight systems only; every finite target has finite gamma and no finite enumeration is exported to an infinite-intercept proof.",
        "infinite_audit_boundary": "The countable models use explicit per-edge minima, super-geometric tails and exact inverse lower bounds; no infinite search or exact global visible-set computation is claimed.",
        "topological_boundary": "General realization uses nets. Ordinary sequences occur only in explicit model certificates; no metrizability or general sequential realization is assumed.",
        "normalization_boundary": "The eta=gamma=0 zero denominator remains excluded. The previous finite-positive-intercept phase is unchanged, and the finite absolute-error hierarchy formula is not extended to gamma=infinity.",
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
    saved = json.loads(raw.decode())
    current = witness_payload(build_audit())
    require(saved["round"] == 64, ("witness round", saved.get("round")))
    require(saved["schema"] == "typeb.branch01.unbounded-intercept-visibility.witness.v1",
            "witness schema")
    require(saved["claim_ids"] == ["B01-T169", "B01-T170", "B01-T171"],
            "claim identifiers")
    require(saved["previous_round_commit"] is None, "no fabricated local commit")
    require(saved["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness identity")
    require(saved == current, "saved witness differs from fresh deterministic audit")
    return {
        "status": "verified",
        "round": 64,
        "witness": path_label(path),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "bytes": len(raw),
        "claim_count": 3,
    }


def write_unique_witness(path: Path = WITNESS) -> dict:
    """Exclusive creation is the only write path; there is no force option."""
    path = Path(path)
    require(not path.exists(), ("unique witness already exists", str(path)))
    raw = canonical_bytes(audit_payload())
    require(json.loads(raw.decode())["round"] == 64, "round-64 serialization")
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
                "status": "ok", "round": 64,
                "result_sha256": payload["result_canonical_sha256"],
                "result_bytes": payload["result_canonical_bytes"],
                "finite_systems": payload["result"]["finite_unbounded_audit"]["system_count"],
                "violation_count": payload["result"]["violation_count"],
            }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
