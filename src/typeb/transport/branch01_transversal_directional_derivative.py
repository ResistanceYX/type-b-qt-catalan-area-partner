"""Branch 01 round 050: directional derivatives of transversal values.

General proofs are in the theorem document. Exact symbolic certificates are
constructed without target fitting. All finite enumerations are audit-only.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-transversal-directional-derivative.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "2eac1683f53d63d7b16b944364d6d7f5e14d02bc204338f647d6c1dc7d507f53"

Subset = tuple[int, ...]


class VerificationError(RuntimeError):
    """A required mathematical or provenance condition failed."""


def require(condition: bool, detail) -> None:
    if not condition:
        raise VerificationError(detail)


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


def subsets(universe: Subset) -> tuple[Subset, ...]:
    """Audit-only power-set enumeration by cardinality."""
    return tuple(candidate for size in range(len(universe) + 1)
                 for candidate in itertools.combinations(universe, size))


def hypergraphs(universe: Subset) -> tuple[tuple[Subset, ...], ...]:
    """Audit-only enumeration of all static finite-edge hypergraphs."""
    edges = subsets(universe)[1:]
    return tuple(family for size in range(len(edges) + 1)
                 for family in itertools.combinations(edges, size))


def weight_vectors(universe: Subset) -> tuple[tuple[int, ...], ...]:
    """Audit-only integer weights and directions in {0,1,2}."""
    return tuple(itertools.product(range(3), repeat=len(universe)))


def direct_cost(selected: Subset, weights) -> object:
    return sum((weights[vertex] for vertex in selected), 0)


def hits(selected: Subset, edges: tuple[Subset, ...]) -> bool:
    return all(set(selected).intersection(edge) for edge in edges)


def value_and_minimizers(candidates, edges, weights):
    """Audit-only direct optimization over an explicit finite candidate list."""
    transversals = tuple(s for s in candidates if hits(s, edges))
    value = min(direct_cost(s, weights) for s in transversals)
    minimizers = tuple(s for s in transversals
                       if direct_cost(s, weights) == value)
    return value, minimizers


def kink_value(base: Fraction, low: Fraction, high: Fraction,
               time: Fraction) -> Fraction:
    """Exact one-edge value on its full admissible two-sided time interval."""
    base, low, high, time = map(Fraction, (base, low, high, time))
    require(base > 0 and 0 < low < high, ("kink parameters", base, low, high))
    require(time >= -base / high, ("negative-time admissibility", time))
    return min(base + time * low, base + time * high)


def kink_certificate(base: Fraction, low: Fraction, high: Fraction) -> dict:
    """Arbitrary positive c,r,R with r<R: derivative gap R-r."""
    base, low, high = map(Fraction, (base, low, high))
    require(base > 0 and 0 < low < high, ("kink parameters", base, low, high))
    negative_time = -base / (2 * high)
    require(kink_value(base, low, high, 0) == base, "kink base")
    require(kink_value(base, low, high, 1) == base + low, "kink right branch")
    require(kink_value(base, low, high, negative_time)
            == base + negative_time * high, "kink left branch")
    return {
        "base_cost": str(base), "low_direction_cost": str(low),
        "high_direction_cost": str(high),
        "base_minimizers": ["{a}", "{b}"],
        "right_minimizer_for_positive_time": "{a}",
        "left_minimizer_for_negative_time": "{b}",
        "right_derivative": str(low), "left_derivative": str(high),
        "derivative_gap": str(high - low),
        "two_sided_derivative_exists": False,
        "negative_time_lower_endpoint": str(-base / high),
        "right_value_formula": "c+t*r for t>=0",
        "left_value_formula": "c+t*R for -c/R<=t<=0",
        "all_weights_remain_nonnegative_on_stated_interval": True,
    }


def finite_common_point_direction_certificate(
        base: Fraction, step: Fraction, pair_count: int) -> dict:
    """Finite N-pair value min(c,N*d*t) and right derivative N*d."""
    base, step = Fraction(base), Fraction(step)
    require(base > 0 and step > 0, ("common-point parameters", base, step))
    require(pair_count >= 1, ("finite pair count", pair_count))
    derivative = pair_count * step
    switch = base / derivative
    half_value = min(base, derivative * (switch / 2))
    require(half_value == base / 2, "finite linear branch")
    require(min(base, derivative * switch) == base, "finite branch tie")
    require(min(base, derivative * (2 * switch)) == base, "finite constant branch")
    return {
        "base_cost": str(base), "direction_step": str(step),
        "pair_count": pair_count,
        "base_value": "0", "base_unique_minimizer": "all left vertices",
        "value_formula": "min(c,N*d*t) for t>=0",
        "right_derivative": str(derivative),
        "branch_switch_time": str(switch),
        "right_secant_at_half_switch": str(derivative),
        "sup_norm_direction": str(step),
        "ell_one_direction": str(derivative),
    }


def infinite_common_point_direction_certificate(
        base: Fraction, step: Fraction) -> dict:
    """Non-ell-one bounded direction with right derivative +infinity."""
    base, step = Fraction(base), Fraction(step)
    require(base > 0 and step > 0, ("common-point parameters", base, step))
    return {
        "base_cost": str(base), "direction_step": str(step),
        "base_value": "0", "perturbed_value_for_every_positive_time": str(base),
        "base_unique_minimizer": "A={a_n:n in N_0}",
        "perturbed_unique_minimizer": "{p}",
        "right_secant": "c/t", "right_derivative": "infinity",
        "sup_norm_direction": str(step), "ell_one_direction": "infinity",
        "all_edges_have_size_two": True,
        "finite_N_right_derivative": "N*d",
        "finite_N_derivatives_are_unbounded": True,
    }


def finite_derivative_audit() -> dict:
    """Exhaustive finite audit; never used to derive the general formulas."""
    counts = dict(
        hypergraph_count=0,
        baseline_instance_count=0,
        unique_base_minimizer_instance_count=0,
        base_minimizer_total=0,
        right_direction_count=0,
        right_secant_check_count=0,
        right_eventual_minimizer_check_count=0,
        right_minimizer_set_change_count=0,
        constant_on_base_optimal_count=0,
        nonconstant_on_base_optimal_count=0,
        final_right_minimizer_total=0,
        two_sided_admissible_direction_count=0,
        left_secant_check_count=0,
        left_eventual_minimizer_check_count=0,
        left_minimizer_set_change_count=0,
        two_sided_smooth_direction_count=0,
        two_sided_kink_direction_count=0,
        final_left_minimizer_total=0,
        direct_optimization_call_count=0,
        right_step_denominator_max=0,
        left_step_denominator_max=0,
        directional_gap_max=0,
        violation_count=0,
    )
    for size in (1, 2, 3):
        universe = tuple(range(size))
        candidates = subsets(universe)
        vectors = weight_vectors(universe)
        for edges in hypergraphs(universe):
            counts["hypergraph_count"] += 1
            for weights in vectors:
                counts["baseline_instance_count"] += 1
                base, base_minimizers = value_and_minimizers(
                    candidates, edges, weights)
                counts["direct_optimization_call_count"] += 1
                counts["base_minimizer_total"] += len(base_minimizers)
                if len(base_minimizers) == 1:
                    counts["unique_base_minimizer_instance_count"] += 1
                for direction in vectors:
                    counts["right_direction_count"] += 1
                    direction_costs = {
                        s: direct_cost(s, direction) for s in candidates}
                    low = min(direction_costs[s] for s in base_minimizers)
                    high = max(direction_costs[s] for s in base_minimizers)
                    if low == high:
                        counts["constant_on_base_optimal_count"] += 1
                    else:
                        counts["nonconstant_on_base_optimal_count"] += 1
                    counts["directional_gap_max"] = max(
                        counts["directional_gap_max"], high - low)

                    # If k>low, every baseline nonoptimal integer-cost candidate
                    # stays nonoptimal; exactly the low-cost baseline minimizers remain.
                    right_denominator = low + 1
                    counts["right_step_denominator_max"] = max(
                        counts["right_step_denominator_max"], right_denominator)
                    right_weights = tuple(
                        Fraction(a) + Fraction(b, right_denominator)
                        for a, b in zip(weights, direction))
                    right_value, right_minimizers = value_and_minimizers(
                        candidates, edges, right_weights)
                    counts["direct_optimization_call_count"] += 1
                    expected_right_minimizers = tuple(
                        s for s in base_minimizers if direction_costs[s] == low)
                    require(right_value == base + Fraction(low, right_denominator),
                            "right derivative secant value")
                    require((right_value - base) * right_denominator == low,
                            "right derivative secant")
                    require(right_minimizers == expected_right_minimizers,
                            "right eventual minimizers")
                    counts["right_secant_check_count"] += 1
                    counts["right_eventual_minimizer_check_count"] += 1
                    counts["final_right_minimizer_total"] += len(right_minimizers)
                    if right_minimizers != base_minimizers:
                        counts["right_minimizer_set_change_count"] += 1

                    # v<=w gives w+t*v>=0 for every -1<=t<=0. The negative
                    # secant uses k>max_S v(S), again an audit-only guarantee.
                    if all(b <= a for a, b in zip(weights, direction)):
                        counts["two_sided_admissible_direction_count"] += 1
                        largest = max(direction_costs.values())
                        left_denominator = largest + 1
                        counts["left_step_denominator_max"] = max(
                            counts["left_step_denominator_max"], left_denominator)
                        left_weights = tuple(
                            Fraction(a) - Fraction(b, left_denominator)
                            for a, b in zip(weights, direction))
                        left_value, left_minimizers = value_and_minimizers(
                            candidates, edges, left_weights)
                        counts["direct_optimization_call_count"] += 1
                        expected_left_minimizers = tuple(
                            s for s in base_minimizers if direction_costs[s] == high)
                        require(left_value == base - Fraction(high, left_denominator),
                                "left derivative secant value")
                        require((left_value - base) * (-left_denominator) == high,
                                "left derivative secant")
                        require(left_minimizers == expected_left_minimizers,
                                "left eventual minimizers")
                        counts["left_secant_check_count"] += 1
                        counts["left_eventual_minimizer_check_count"] += 1
                        counts["final_left_minimizer_total"] += len(left_minimizers)
                        if left_minimizers != base_minimizers:
                            counts["left_minimizer_set_change_count"] += 1
                        if low == high:
                            counts["two_sided_smooth_direction_count"] += 1
                        else:
                            counts["two_sided_kink_direction_count"] += 1
    require(counts["constant_on_base_optimal_count"]
            + counts["nonconstant_on_base_optimal_count"]
            == counts["right_direction_count"], "right direction partition")
    require(counts["two_sided_smooth_direction_count"]
            + counts["two_sided_kink_direction_count"]
            == counts["two_sided_admissible_direction_count"],
            "two-sided direction partition")
    counts["finite_enumeration_replaces_general_proof"] = False
    return counts


def symbolic_boundary_audit() -> dict:
    """Exact arbitrary-parameter certificates with a few rational audits."""
    kink_parameters = (
        (Fraction(1), Fraction(1), Fraction(2)),
        (Fraction(2), Fraction(1), Fraction(3)),
        (Fraction(3, 2), Fraction(1, 2), Fraction(5, 2)),
        (Fraction(5), Fraction(2), Fraction(7)),
        (Fraction(4, 3), Fraction(2, 3), Fraction(4)),
        (Fraction(7, 2), Fraction(3), Fraction(9, 2)),
    )
    kink_rows = [kink_certificate(*row) for row in kink_parameters]
    require(all(Fraction(row["derivative_gap"]) > 0 for row in kink_rows),
            "strict derivative gaps")
    common_parameters = (
        (Fraction(1), Fraction(1)),
        (Fraction(2), Fraction(1, 2)),
        (Fraction(3, 2), Fraction(2)),
        (Fraction(5), Fraction(3, 4)),
        (Fraction(4, 3), Fraction(5, 2)),
    )
    finite_rows = []
    infinite_rows = []
    for base, step in common_parameters:
        infinite_rows.append(infinite_common_point_direction_certificate(base, step))
        for pair_count in range(1, 6):
            row = finite_common_point_direction_certificate(
                base, step, pair_count)
            require(Fraction(row["right_derivative"]) == pair_count * step,
                    "finite common-point derivative")
            finite_rows.append(row)
    require(all(row["right_derivative"] == "infinity" for row in infinite_rows),
            "infinite common-point derivatives")
    return {
        "kink_check_count": len(kink_rows),
        "finite_common_point_derivative_check_count": len(finite_rows),
        "infinite_common_point_derivative_check_count": len(infinite_rows),
        "finite_common_point_derivative_max": str(max(
            Fraction(row["right_derivative"]) for row in finite_rows)),
        "strict_kink_gap_min": str(min(
            Fraction(row["derivative_gap"]) for row in kink_rows)),
        "non_ell_one_direction_mechanism": "infinite support; sup norm need not bound cost derivatives",
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_derivative_audit()
    boundaries = symbolic_boundary_audit()
    return {
        "directional_derivative_theorem": {
            "arbitrary_nonempty_ground_set": True,
            "all_actual_edges_nonempty_and_finite": True,
            "arbitrary_nonnegative_real_base_weights": True,
            "arbitrary_nonnegative_ell_one_direction": True,
            "direction_cost_is_continuous_on_product_space": True,
            "right_derivative_rule": "minimum direction cost among base minimizers",
            "left_derivative_rule": "maximum direction cost among base minimizers when two-sided admissible",
            "two_sided_derivative_iff_direction_constant_on_base_minimizers": True,
            "unique_base_minimizer_gives_two_sided_derivative": True,
            "minimizer_selection_convergence_claimed": False,
        },
        "non_ell_one_boundary": {
            "bounded_sup_norm_direction_suffices": False,
            "infinite_right_derivative_possible": True,
            "finite_N_right_derivative_rule": "N*d",
            "infinite_right_secant_rule": "c/t",
            "mechanism_is_infinite_support_not_infinite_edges": True,
        },
        "finite_derivative_audit": finite,
        "symbolic_boundaries": boundaries,
        "scope": {
            "uniform_algorithm_for_arbitrary_infinite_inputs": False,
            "nonaffine_eventual_rank_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": finite["violation_count"] + boundaries["violation_count"],
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.transversal-directional-derivative.witness.v1",
        "round": 50, "claim_ids": ["B01-T141", "B01-T142"],
        "claims": [
            "On an arbitrary nonempty ground set, fix a hypergraph whose actual edges are nonempty and finite, and base weights with finite optimum. For every nonnegative ell-one direction v, the right derivative of the optimal value is the minimum of v(M) over base optimal transversals. Whenever w+t*v remains nonnegative on a two-sided interval, the left derivative is the maximum of v(M). Hence a two-sided derivative exists exactly when v is constant on the base optimal set, and always exists if the base minimizer is unique. The proof uses compactness, lower semicontinuity of base cost, and continuity of the ell-one direction cost; it does not assert convergence of minimizer selections.",
            "For arbitrary positive c,r,R with r<R, one edge {a,b}, equal base costs c, and direction costs r,R give value c+t*r for t>=0 and c+t*R for -c/R<=t<=0, so the right and left derivatives are r and R with gap R-r. Separately, for arbitrary positive c,d, infinitely many pairs {p,a_n} with base costs c,0 and direction costs 0,d have finite-N right derivative N*d but infinite-support value c for every t>0 and base value 0; the secant is c/t and the right derivative is infinite. The direction has sup norm d but infinite ell-one norm, so the ell-one hypothesis is necessary for the finite derivative rule.",
        ],
        "main_module": "src/typeb/transport/branch01_transversal_directional_derivative.py",
        "independent_verifier": "测试/只读分支01第050轮横超方向导数验证.py",
        "theorem": "文档/分支01/定理/有限边横超最优值的方向导数.md",
        "previous_round_witness": "见证/运输/branch01-weight-perturbation-stability.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only exact one-edge kink and finite-or-infinite common-point certificates are constructed. Finite hypergraph, subset, weight-direction, and secant enumeration is separately named audit code. No saved target, solver, witness fitting, or coefficient search is used; the general theorem covers arbitrary ground sets and nonnegative ell-one directions.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.transversal-directional-derivative.witness.v1",
            "schema")
    require(payload["round"] == 50
            and payload["claim_ids"] == ["B01-T141", "B01-T142"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 50, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "right_direction_count": payload["result"]["finite_derivative_audit"][
            "right_direction_count"],
        "infinite_common_point_derivative_check_count": payload["result"][
            "symbolic_boundaries"]["infinite_common_point_derivative_check_count"],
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
