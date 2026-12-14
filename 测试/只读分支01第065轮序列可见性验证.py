"""Independent standard-library verifier for branch 01 round 065.

No project module is imported. Ordinary construction reads no repository file;
only --verify reads the selected formal witness. Finite targets use independent
bit masks and direct subset costs. The uncountable model uses explicit coordinate
formulas and cardinal arithmetic rather than uncountable computation.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

class VerificationError(Exception):
    pass


def require(condition, detail):
    if not condition:
        raise VerificationError(detail)

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-sequential-visibility.json"
PREVIOUS_WITNESS = ROOT / "见证/运输/branch01-unbounded-intercept-visibility.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "843e159a5ab563456a3047766bfb47cdf6d1bf996b3a45e4a951e9b56aa8bdaf"
)
SAMPLE_STEPS = (1, 2, 4)


def subsets(size):
    return tuple(tuple(i for i in range(size) if mask & (1 << i))
                 for mask in range(1 << size))


def hypergraphs(size):
    possible = tuple(tuple(i for i in range(size) if mask & (1 << i))
                     for mask in range(1, 1 << size))
    return tuple(tuple(possible[i] for i in range(len(possible))
                       if mask & (1 << i))
                 for mask in range(1 << len(possible)))


def hits_all(selected, edges):
    chosen = set(selected)
    return all(chosen.intersection(edge) for edge in edges)


def cost_rows(transversals, base_weights, direction_weights):
    return tuple((selected,
                  Fraction(sum(base_weights[i] for i in selected)),
                  Fraction(sum(direction_weights[i] for i in selected)))
                 for selected in transversals)


def actual_parameters(rows):
    eta = min(direction for _, _, direction in rows)
    gamma = min(base for _, base, direction in rows if direction == eta)
    horizon = Fraction(0)
    for _, base, direction in rows:
        if direction > eta:
            horizon = max(horizon, (gamma - base) / (direction - eta))
    return None, None, eta, gamma, horizon


def ray_value(rows, time):
    return min(base + time * direction for _, base, direction in rows)


def line_cost(base, direction, time):
    return base + time * direction

NET_SIZES = tuple(range(13))
SEQUENCE_INDICES = tuple(range(1, 17))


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


def finite_sequential_audit() -> dict:
    """Enumerate finite size<=3 targets and check explicit sequence bounds."""
    counts = {
        "universe_size_total": 0,
        "hypergraph_count": 0,
        "system_count": 0,
        "transversal_total": 0,
        "late_value_check_count": 0,
        "time_relative_visible_transversal_total": 0,
        "time_relative_sequence_bound_check_count": 0,
        "positive_slope_value_relative_visible_transversal_total": 0,
        "positive_slope_value_relative_sequence_bound_check_count": 0,
        "zero_slope_positive_intercept_phase_classification_check_count": 0,
        "zero_slope_positive_intercept_visible_transversal_total": 0,
        "zero_slope_positive_intercept_nonvisible_transversal_total": 0,
        "zero_value_denominator_system_count": 0,
        "violation_count": 0,
    }
    for universe_size in (1, 2, 3):
        counts["universe_size_total"] += universe_size
        all_subsets = subsets(universe_size)
        for edges in hypergraphs(universe_size):
            counts["hypergraph_count"] += 1
            transversals = tuple(selected for selected in all_subsets
                                 if hits_all(selected, edges))
            for base_weights in itertools.product((0, 1, 2), repeat=universe_size):
                for direction_weights in itertools.product((0, 1, 2),
                                                           repeat=universe_size):
                    counts["system_count"] += 1
                    rows = cost_rows(
                        transversals, base_weights, direction_weights)
                    counts["transversal_total"] += len(rows)
                    (_, _, eta, gamma, horizon) = actual_parameters(rows)
                    late = horizon + 1
                    late_value = ray_value(rows, late)
                    counts["late_value_check_count"] += 1
                    require(late_value == gamma + eta * late,
                            ("late value", late_value, gamma, eta, late))
                    counts["zero_value_denominator_system_count"] += (
                        eta == 0 and gamma == 0)
                    for selected, base, direction in rows:
                        if direction != eta:
                            continue
                        counts["time_relative_visible_transversal_total"] += 1
                        for step in SAMPLE_STEPS:
                            time = horizon + step * (1 + base)
                            value = gamma + eta * time
                            gap = line_cost(base, direction, time) - value
                            require(gap == base - gamma >= 0,
                                    ("constant late gap", selected, time, gap))
                            require(gap / time <= Fraction(1, step),
                                    ("time sequence bound", selected, step))
                            counts["time_relative_sequence_bound_check_count"] += 1
                            if eta > 0:
                                ratio = gap / value
                                require(value > 0 and ratio ==
                                        (gap / time) / (value / time),
                                        ("positive-slope normalization", selected, step))
                                require(ratio <= 1 / (eta * step),
                                        ("value sequence bound", selected, step))
                                counts[
                                    "positive_slope_value_relative_sequence_bound_check_count"
                                ] += 1
                        if eta > 0:
                            counts[
                                "positive_slope_value_relative_visible_transversal_total"
                            ] += 1
                        elif gamma > 0:
                            gap = base - gamma
                            ratio = gap / gamma
                            counts[
                                "zero_slope_positive_intercept_phase_classification_check_count"
                            ] += 1
                            if base == gamma:
                                counts[
                                    "zero_slope_positive_intercept_visible_transversal_total"
                                ] += 1
                                require(gap == 0 and ratio == 0,
                                        "zero-slope constant exact gap")
                            else:
                                counts[
                                    "zero_slope_positive_intercept_nonvisible_transversal_total"
                                ] += 1
                                require(gap > 0 and ratio > 0,
                                        "zero-slope positive residual")
    expected = {
        "universe_size_total": 6,
        "hypergraph_count": 138,
        "system_count": 93978,
        "transversal_total": 270405,
        "late_value_check_count": 93978,
        "time_relative_visible_transversal_total": 136902,
        "time_relative_sequence_bound_check_count": 410706,
        "positive_slope_value_relative_visible_transversal_total": 105117,
        "positive_slope_value_relative_sequence_bound_check_count": 315351,
        "zero_slope_positive_intercept_phase_classification_check_count": 21566,
        "zero_slope_positive_intercept_visible_transversal_total": 16207,
        "zero_slope_positive_intercept_nonvisible_transversal_total": 5359,
        "zero_value_denominator_system_count": 5394,
    }
    for name, value in expected.items():
        require(counts[name] == value, (name, counts[name], value))
    return counts


def finite_binary_model_audit() -> dict:
    """Enumerate all 3^N transversals for N=0,...,8 binary branches."""
    counts = {
        "size_count": 9,
        "binary_edge_total": 0,
        "transversal_total": 0,
        "visible_transversal_total": 0,
        "exact_optimal_transversal_total": 0,
        "time_relative_sequence_bound_check_count": 0,
        "value_relative_sequence_bound_check_count": 0,
        "violation_count": 0,
    }
    sizes = []
    for size in range(9):
        counts["binary_edge_total"] += size
        full = (1 << size) - 1
        size_transversals = 0
        size_optimal = 0
        for codes in itertools.product((1, 2, 3), repeat=size):
            p_mask = sum((1 << index) for index, code in enumerate(codes)
                         if code & 1)
            q_mask = sum((1 << index) for index, code in enumerate(codes)
                         if code & 2)
            require(p_mask | q_mask == full, ("binary transversal", size, codes))
            base = p_mask.bit_count()
            direction = Fraction(1)
            size_transversals += 1
            size_optimal += base == 0
            for step in SAMPLE_STEPS:
                time = Fraction(step * (1 + base))
                value = time
                gap = base + time * direction - value
                require(gap == base and value == time,
                        ("binary ray", size, codes, step))
                require(gap / time <= Fraction(1, step),
                        ("binary time sequence", size, codes, step))
                require(gap / value <= Fraction(1, step),
                        ("binary value sequence", size, codes, step))
                counts["time_relative_sequence_bound_check_count"] += 1
                counts["value_relative_sequence_bound_check_count"] += 1
        require(size_transversals == 3 ** size, ("ternary count", size))
        require(size_optimal == 1, ("unique exact optimum", size))
        counts["transversal_total"] += size_transversals
        counts["visible_transversal_total"] += size_transversals
        counts["exact_optimal_transversal_total"] += size_optimal
        sizes.append({"size": size, "transversal_count": size_transversals,
                      "exact_optimal_transversal_count": size_optimal})
    require(counts["binary_edge_total"] == 36, "binary edge total")
    require(counts["transversal_total"] == 9841, "ternary total")
    require(counts["time_relative_sequence_bound_check_count"] == 29523,
            "binary time-check total")
    require(counts["value_relative_sequence_bound_check_count"] == 29523,
            "binary value-check total")
    counts["per_size"] = sizes
    return counts


def finite_support_net_certificate(size: int) -> dict:
    """One finite-coordinate closure certificate for an arbitrary target."""
    require(type(size) is int and size >= 0, ("finite support size", size))
    samples = []
    for step in SAMPLE_STEPS:
        time = Fraction(step * (1 + size))
        ratio = Fraction(size) / time
        require(ratio <= Fraction(1, step), ("net bound", size, step))
        samples.append({"time_index": step, "time": str(time),
                        "gap": str(size), "gap_over_time": str(ratio),
                        "gap_over_value": str(ratio)})
    return {
        "intersection_size": size,
        "approximant_p_support": "P_F=P intersect F",
        "approximant_q_support": "Q_F=(Q intersect F) union (kappa minus F)",
        "matches_target_on": "F",
        "base_cost": str(size),
        "direction_cost": "1",
        "ray_value": "t",
        "gap": str(size),
        "net_time_rule": "t_(F,k)=k(1+|P intersect F|)",
        "relative_gap_upper_bound": "1/k",
        "samples": samples,
    }


def countable_sequence_certificate(index: int) -> dict:
    """Prefix sequence for a countably infinite p-support P={alpha_j}."""
    require(type(index) is int and index >= 1, ("countable sequence index", index))
    time = Fraction(index * (index + 1))
    ratio = Fraction(index) / time
    require(ratio == Fraction(1, index + 1), ("countable ratio", index))
    return {
        "index": index,
        "finite_prefix_size": index,
        "p_support": "P_k={alpha_j:j<k}",
        "q_support": "Q_k=(Q intersect P_k) union (kappa minus P_k)",
        "base_cost": str(index),
        "direction_cost": "1",
        "time": str(time),
        "gap": str(index),
        "gap_over_time": str(ratio),
        "gap_over_value": str(ratio),
        "eventual_coordinate_rule": "for alpha_j in P, both coordinates match the target for all k>=j+1; outside P, p is absent and q is present",
        "limit_base_cost": "infinity",
        "ordinary_sequence_realizes_target": True,
    }


def infinite_sequential_audit() -> dict:
    nets = [finite_support_net_certificate(size) for size in NET_SIZES]
    sequences = [countable_sequence_certificate(index) for index in SEQUENCE_INDICES]
    model = {
        "index_set": "any uncountable cardinal kappa",
        "edges": "E_alpha={p_alpha,q_alpha} for alpha<kappa, together with singleton {z}",
        "weights": "p_alpha:(1,0); q_alpha:(0,0); z:(0,1)",
        "transversal_coordinates": "P={alpha:p_alpha selected}, Q={alpha:q_alpha selected}, P union Q=kappa; z is always selected",
        "base_cost": "|P| if P is finite; infinity otherwise",
        "direction_cost": "1",
        "ray_value": "t",
        "eta": "1",
        "gamma": "0",
        "exact_optimal_transversal": "P empty and Q=kappa",
        "time_relative_visible_set": "all transversals",
        "value_relative_visible_set": "all transversals",
        "net_realization": "S_F=(P intersect F,(Q intersect F) union (kappa minus F)); t_(F,k)=k(1+|P intersect F|)",
        "ordinary_sequence_visible_set": "exactly transversals whose p-support P is countable",
        "countable_sequence": "exhaust countable P by finite prefixes P_k; Q_k=(Q intersect P_k) union (kappa minus P_k); t_k=k(1+|P_k|)",
        "countable_sequence_relative_gap_bound": "1/k",
        "uncountable_obstruction": "relative terms eventually have finite P_k; convergence would put uncountable P inside the countable union of the finite P_k",
        "net_only_points": "every transversal with uncountable P",
        "sequence_visible_subset_dense": True,
        "sequence_visible_subset_proper": True,
        "sequence_visible_subset_closed": False,
        "infinite_base_cost_prevents_sequence_realization": False,
        "general_sequences_without_countable_local_base": False,
        "finite_support_net_certificates": nets,
        "countable_sequence_certificates": sequences,
        "uncountable_obstruction_certificate": {
            "eventual_finite_term_support": True,
            "target_support_subset_of_countable_union": True,
            "countable_union_of_finite_sets_is_countable": True,
            "uncountable_support_contained_in_countable_union": False,
            "ordinary_sequence_realization": False,
        },
    }
    return {
        "finite_support_net_certificate_count": len(nets),
        "finite_support_net_bound_check_count": sum(len(row["samples"]) for row in nets),
        "countable_sequence_certificate_count": len(sequences),
        "uncountable_obstruction_certificate_count": 1,
        "binary_uncountable_model": model,
        "violation_count": 0,
    }


def build_audit() -> dict:
    finite = finite_sequential_audit()
    binary = finite_binary_model_audit()
    infinite = infinite_sequential_audit()
    require(finite["violation_count"] == 0 and binary["violation_count"] == 0
            and infinite["violation_count"] == 0, "round-65 audit violation")
    return {
        "sequential_visibility_law": {
            "abstract_diagonal_lemma": "if R belongs to every closure(C_n) and has a countable local base, then a sequence R_n in C_n converges to R",
            "countable_local_base_is_pointwise": True,
            "metrizable_transversal_space_suffices": True,
            "countable_ground_set_implies_metrizable_transversal_space": True,
            "exact_optimal_visible_point_sequence_from_tail_closures": True,
            "time_relative_visible_point_sequence": True,
            "positive_slope_value_relative_visible_point_sequence": True,
            "zero_slope_infinite_intercept_visible_point_sequence": True,
            "zero_slope_finite_positive_intercept_constant_sequence_without_metrizability": True,
            "time_relative_sequence_time_rule": "t_n=n(1+w(R_n)) after choosing R_n in A_(1/n) intersect O_n",
            "time_relative_sequence_gap_bound": "d_n/t_n<=2/n",
            "zero_slope_infinite_sequence_choice": "R_n in B_(n,n) intersect O_n with a witness time t_n>=n and d_n/H(t_n)<=1/n",
            "countable_local_base_can_be_deleted_in_general": False,
            "zero_value_denominator_excluded": True,
            "arbitrary_infinite_input_decision_procedure": False,
            "solver_used": False,
            "reads_target_coefficients": False,
        },
        "finite_sequential_audit": finite,
        "finite_binary_model_audit": binary,
        "infinite_sequential_audit": infinite,
        "violation_count": 0,
    }


def witness_payload(result: dict) -> dict:
    require(result["violation_count"] == 0, "cannot witness a failed audit")
    result_bytes = canonical_bytes(result)
    claims = [
        {
            "id": "B01-T172",
            "statement": "Let R have a countable local base in the transversal space. The general nested-closure diagonal lemma upgrades every closure-based realization to an ordinary sequence at R. This applies to exact-optimal tail visibility, time-relative visibility, positive-slope value-relative visibility, and the zero-slope infinite-intercept dynamic closure. The time-relative choice R_n in A_(1/n) with t_n=n(1+w(R_n)) has d_n/t_n<=2/n; the infinite-intercept choice uses B_(n,n) and a witness time at least n. Metrizability of the whole transversal space, in particular a countable ground set, is sufficient. The zero-slope finite-positive-intercept phase retains its constant-sequence realization without metrizability.",
            "proof_scope": "arbitrary nonempty ground set and finite nonempty actual edges under the respective preceding theorem hypotheses; pointwise countable local base, with metrizable and countable-ground-set special cases",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
        {
            "id": "B01-T173",
            "statement": "For any uncountable kappa, take independent edges {p_alpha,q_alpha} and a singleton {z}, with weights (1,0),(0,0),(0,1). Then F(t)=t, eta=1 and gamma=0. Every transversal is both time-relative and value-relative visible by an explicit finite-support net. An ordinary relative sequence realizes exactly those transversals whose p-support is countable: finite-prefix exhaustion works when it is countable, while for uncountable P every relative sequence eventually has finite term supports and convergence would contain P in their countable union. Hence net-only visible points exist even in the simplest positive-slope zero-intercept phase; the sequence-visible subset is dense, proper and nonclosed, and infinite base cost alone does not prevent sequence realization.",
            "proof_scope": "one explicit hypergraph for any uncountable cardinal kappa; finite two-element actual edges and one singleton; exact finite-support formulas and cardinal arithmetic",
            "reads_target_coefficients": False,
            "solver_used": False,
        },
    ]
    return {
        "schema": "typeb.branch01.sequential-visibility.witness.v1",
        "branch": "branch01",
        "round": 65,
        "claim_ids": [claim["id"] for claim in claims],
        "claims": claims,
        "previous_round_commit": None,
        "previous_round_witness": path_label(PREVIOUS_WITNESS),
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "general_proof": result["sequential_visibility_law"],
        "finite_audit_boundary": "Complete enumeration of 93978 finite size<=3 hypergraph/ordinary-weight systems and 9841 finite binary-model transversals checks only finite identities and explicit sequence bounds; it does not prove the arbitrary-space theorem or compute an uncountable space.",
        "infinite_audit_boundary": "The uncountable model is certified by explicit coordinate formulas and cardinal arithmetic. Finite-support samples do not enumerate uncountably many coordinates and are not substituted for the proof.",
        "topological_boundary": "General ordinary sequences are proved only at points with a countable local base, with metrizable and countable-ground-set corollaries. The explicit uncountable model shows that arbitrary visible points still require nets.",
        "normalization_boundary": "The eta=gamma=0 zero denominator remains excluded. No new finite absolute-error hierarchy or arbitrary infinite-input decision procedure is claimed.",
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
    require(saved["round"] == 65, ("witness round", saved.get("round")))
    require(saved["schema"] == "typeb.branch01.sequential-visibility.witness.v1",
            "witness schema")
    require(saved["claim_ids"] == ["B01-T172", "B01-T173"], "claim identifiers")
    require(saved["previous_round_commit"] is None, "no fabricated local commit")
    require(saved["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness identity")
    require(saved == current, "saved witness differs from fresh deterministic audit")
    return {
        "status": "verified",
        "round": 65,
        "witness": path_label(path),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "bytes": len(raw),
        "claim_count": 2,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(), ensure_ascii=False, indent=2))
    else:
        payload = audit_payload()
        if args.audit_json:
            sys.stdout.buffer.write(canonical_bytes(payload))
        else:
            print(json.dumps({
                "status": "ok", "round": 65,
                "result_sha256": payload["result_canonical_sha256"],
                "result_bytes": payload["result_canonical_bytes"],
                "finite_systems": payload["result"]["finite_sequential_audit"]["system_count"],
                "violation_count": payload["result"]["violation_count"],
            }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
