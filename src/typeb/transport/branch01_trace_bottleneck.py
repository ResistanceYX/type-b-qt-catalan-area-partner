"""Branch 01 round 042: traces and bottleneck cutoffs of finite dual bases.

The proof-derived constructions are trace normalization and two bottleneck
formulas.  Antichain enumeration, restriction searches, level assignments,
minimal-transversal searches, and Gaussian rank scans are finite target audits.
No saved target, witness fitting, solver, or target-coefficient scan is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

from . import branch01_finite_dual_certificate as previous

Family = tuple[tuple[int, ...], ...]
require = previous.require
VerificationError = previous.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-trace-bottleneck.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "132ce2cf3d3a0a3e6e8cda82131df7e22dcfbaa51495ac3bed83ef385e7f55b9"
)
AUDIT_Q = (2, 3)
AUDIT_M = tuple(range(1, 9))


def edge_max_level(edge: tuple[int, ...], levels: dict[int, int]) -> int:
    return max((levels[vertex] for vertex in edge), default=0)


def blocker_min_level(blocker: tuple[int, ...],
                      levels: dict[int, int]) -> int | None:
    return min((levels[vertex] for vertex in blocker), default=None)


def trace_basis(canonical: Family, kept: tuple[int, ...]) -> Family:
    """B01-T125: normalize the traces F intersect X of the canonical edges."""
    allowed = set(kept)
    traces = tuple(tuple(sorted(set(edge) & allowed)) for edge in canonical)
    return previous.canonical_upward_basis(traces)


def bottleneck_from_upward_basis(basis: Family,
                                 levels: dict[int, int]) -> int | None:
    """Least k with I_k in the upset; None denotes the infinity endpoint."""
    if not basis:
        return None
    return min(edge_max_level(edge, levels) for edge in basis)


def bottleneck_from_blockers(blockers: Family,
                             levels: dict[int, int]) -> int | None:
    """Dual max-min formula, including the empty-family and empty-edge ends."""
    if not blockers:
        return 0
    if blockers == ((),):
        return None
    require(all(blockers) and () not in blockers, blockers)
    values = [blocker_min_level(blocker, levels) for blocker in blockers]
    require(all(value is not None for value in values), values)
    return max(value for value in values if value is not None)


def complete_basis_cutoff(canonical: Family, levels: dict[int, int]) -> int:
    """Least k such that I_k contains every canonical representing edge."""
    if not canonical:
        return 0
    return max(edge_max_level(edge, levels) for edge in canonical)


def prefix_at_level(universe: tuple[int, ...], levels: dict[int, int],
                    level: int) -> tuple[int, ...]:
    return tuple(vertex for vertex in universe if levels[vertex] <= level)


def canonical_bases_small_audit(universe: tuple[int, ...]) -> tuple[Family, ...]:
    """Finite target audit: enumerate and normalize every raw presentation."""
    subsets = previous.mask_subsets(universe)
    bases = {previous.canonical_upward_basis(raw)
             for raw in previous.mask_subsets(subsets)}
    return tuple(sorted(bases, key=lambda family: (len(family), family)))


def small_universe_audit() -> dict:
    """Audit arbitrary restrictions and levels through size four, not the proof."""
    rows = []
    totals = {
        "canonical_basis_count": 0,
        "trace_restriction_checks": 0,
        "trace_candidate_membership_checks": 0,
        "trace_blocker_selection_checks": 0,
        "trace_maximal_nonmember_checks": 0,
        "trace_support_checks": 0,
        "level_function_checks": 0,
        "threshold_identity_checks": 0,
        "prefix_membership_checks": 0,
        "complete_basis_prefix_checks": 0,
    }
    expected_bases = (2, 3, 6, 20, 168)
    for size in range(5):
        universe = tuple(range(1, size + 1))
        subsets = previous.mask_subsets(universe)
        canonicals = canonical_bases_small_audit(universe)
        require(len(canonicals) == expected_bases[size],
                (size, len(canonicals), "canonical basis count"))
        row = {"universe_size": size, "canonical_basis_count": len(canonicals)}
        local = {key: 0 for key in totals if key != "canonical_basis_count"}
        for canonical in canonicals:
            structure = previous.canonical_structure_audit(universe, canonical)
            blockers = structure["minimal_blockers"]
            representing = frozenset(structure["representing"])
            for kept in subsets:
                allowed = set(kept)
                trace = trace_basis(canonical, kept)
                traced = previous.canonical_structure_audit(kept, trace)
                selected = tuple(blocker for blocker in blockers
                                 if set(blocker) <= allowed)
                require(traced["minimal_blockers"] == selected,
                        (universe, canonical, kept, trace,
                         traced["minimal_blockers"], selected, "trace blockers"))
                expected_maxima = tuple(tuple(vertex for vertex in kept
                                              if vertex not in blocker)
                                        for blocker in selected)
                require(traced["maximal_nonmembers"] == expected_maxima,
                        (universe, canonical, kept, "trace maxima"))
                require(previous.support(trace) == previous.support(selected),
                        (universe, canonical, kept, "trace support"))
                direct_trace = frozenset(
                    tuple(vertex for vertex in member if vertex in allowed)
                    for member in representing)
                for candidate in previous.mask_subsets(kept):
                    generated = previous.generated_by_basis(candidate, trace)
                    dual = previous.hits_every_edge(candidate, selected)
                    require((candidate in direct_trace) == generated == dual,
                            (universe, canonical, kept, candidate, "trace"))
                    local["trace_candidate_membership_checks"] += 1
                local["trace_restriction_checks"] += 1
                local["trace_blocker_selection_checks"] += 1
                local["trace_maximal_nonmember_checks"] += 1
                local["trace_support_checks"] += 1

            for values in itertools.product(range(3), repeat=size):
                levels = dict(zip(universe, values))
                upward = bottleneck_from_upward_basis(canonical, levels)
                dual = bottleneck_from_blockers(blockers, levels)
                complete = complete_basis_cutoff(canonical, levels)
                require(upward == dual,
                        (universe, canonical, values, upward, dual, "bottleneck"))
                support_max = max((levels[vertex] for vertex in
                                   previous.support(canonical)), default=0)
                require(complete == support_max,
                        (universe, canonical, values, complete, support_max,
                         "complete basis cutoff"))
                if upward is not None:
                    earliest = tuple(edge for edge in canonical
                                     if edge_max_level(edge, levels) == upward)
                    require(earliest, (universe, canonical, values, "earliest"))
                    if blockers:
                        latest = tuple(blocker for blocker in blockers
                                       if blocker_min_level(blocker, levels) == upward)
                        require(latest, (universe, canonical, values, "latest"))
                for level in range(4):
                    prefix = prefix_at_level(universe, levels, level)
                    member = prefix in representing
                    dual_member = previous.hits_every_edge(prefix, blockers)
                    predicted = upward is not None and level >= upward
                    require(member == dual_member == predicted,
                            (universe, canonical, values, level, upward,
                             member, dual_member, "prefix membership"))
                    contains_all = all(set(edge) <= set(prefix) for edge in canonical)
                    require(contains_all == (level >= complete),
                            (universe, canonical, values, level, complete,
                             "complete prefix"))
                    local["prefix_membership_checks"] += 1
                    local["complete_basis_prefix_checks"] += 1
                local["level_function_checks"] += 1
                local["threshold_identity_checks"] += 1
        row.update(local)
        rows.append(row)
        totals["canonical_basis_count"] += len(canonicals)
        for key, value in local.items():
            totals[key] += value
    require(totals == {
        "canonical_basis_count": 199,
        "trace_restriction_checks": 2880,
        "trace_candidate_membership_checks": 14213,
        "trace_blocker_selection_checks": 2880,
        "trace_maximal_nonmember_checks": 2880,
        "trace_support_checks": 2880,
        "level_function_checks": 14213,
        "threshold_identity_checks": 14213,
        "prefix_membership_checks": 56852,
        "complete_basis_prefix_checks": 56852,
    }, totals)
    return {"universe_rows": rows, **totals, "violation_count": 0}


def abstract_examples_audit() -> dict:
    universe = (1, 2, 3, 4)
    canonical = ((1, 2), (2, 3))
    kept = (1, 2)
    structure = previous.canonical_structure_audit(universe, canonical)
    trace = trace_basis(canonical, kept)
    traced = previous.canonical_structure_audit(kept, trace)
    require(trace == ((2,),), trace)
    require(traced["minimal_blockers"] == ((2,),), traced)
    trace_example = {
        "universe": list(universe),
        "canonical_basis": [list(edge) for edge in canonical],
        "kept_set": list(kept),
        "original_blockers": [list(edge) for edge in structure["minimal_blockers"]],
        "trace_basis": [list(edge) for edge in trace],
        "trace_blockers": [list(edge) for edge in traced["minimal_blockers"]],
        "trace_common_support": list(previous.support(trace)),
        "naive_original_support_intersection": [1, 2],
        "support_intersection_rule_valid": False,
        "trace_representing_count": len(traced["representing"]),
    }

    separated_universe = (1, 2, 100)
    separated_basis = ((2,), (1, 100))
    separated = previous.canonical_structure_audit(separated_universe, separated_basis)
    levels = {vertex: vertex for vertex in separated_universe}
    representing_cutoff = bottleneck_from_upward_basis(separated_basis, levels)
    dual_cutoff = bottleneck_from_blockers(separated["minimal_blockers"], levels)
    complete = complete_basis_cutoff(separated_basis, levels)
    raw = ((1, 100), (1, 2, 100), (2,))
    require(previous.canonical_upward_basis(raw) == separated_basis, raw)
    require(bottleneck_from_upward_basis(raw, levels) == representing_cutoff, raw)
    require((representing_cutoff, dual_cutoff, complete) == (2, 2, 100),
            (representing_cutoff, dual_cutoff, complete))
    require(prefix_at_level(separated_universe, levels, 1)
            not in separated["representing"], "first prefix must fail")
    require(prefix_at_level(separated_universe, levels, 2)
            in separated["representing"], "second prefix must represent")
    separation_example = {
        "universe": list(separated_universe),
        "canonical_basis": [list(edge) for edge in separated_basis],
        "minimal_blockers": [list(edge) for edge in separated["minimal_blockers"]],
        "common_support": list(previous.support(separated_basis)),
        "optimal_representing_level": representing_cutoff,
        "dual_max_min_level": dual_cutoff,
        "optimal_complete_basis_level": complete,
        "earliest_basis_edges": [[2]],
        "latest_blockers": [[2, 100]],
        "raw_redundant_presentation": [list(edge) for edge in raw],
        "raw_presentation_threshold_invariant": True,
    }

    empty = previous.canonical_structure_audit((1, 2), ())
    full = previous.canonical_structure_audit((1, 2), ((),))
    small_levels = {1: 0, 2: 2}
    require(bottleneck_from_upward_basis((), small_levels) is None, "empty")
    require(bottleneck_from_blockers(((),), small_levels) is None, "empty dual")
    require(bottleneck_from_upward_basis(((),), small_levels) == 0, "full")
    require(bottleneck_from_blockers((), small_levels) == 0, "full dual")
    endpoints = {
        "empty_upset": {"basis": [], "blockers": [[]],
                        "representing_threshold": None,
                        "complete_basis_threshold": 0},
        "full_power_set": {"basis": [[]], "blockers": [],
                           "representing_threshold": 0,
                           "complete_basis_threshold": 0},
        "empty_blocker_count": len(empty["minimal_blockers"]),
        "full_blocker_count": len(full["minimal_blockers"]),
    }
    return {"trace_restriction": trace_example,
            "support_prefix_separation": separation_example,
            "degenerate_endpoints": endpoints}


def gaussian_optimal_cutoffs_audit() -> dict:
    """Finite target replay of the proved Gaussian applications, not construction."""
    from . import branch01_gaussian_terminal_anchor as gaussian

    rows = []
    total_rank_values = total_singleton_replays = 0
    specifications = ((2, "positive"), (2, "infinite_tied_terminal"),
                      (3, "infinite_tied_terminal"))
    for q, model in specifications:
        certificate = gaussian.model_certificate(q, model)
        universe = tuple(certificate["unified_universe"])
        terminal = tuple(vertex for vertex in universe
                         if gaussian.final_offset(q, vertex, model)
                         == certificate["offset"])
        constraints = gaussian.unified_constraints_audit(q, model, certificate)
        basis = tuple(gaussian.direct_minimal_transversals_audit(
            universe, terminal, constraints))
        blockers = previous.minimal_transversals_global_audit(universe, basis)[1]
        levels = {vertex: vertex for vertex in universe}
        representing = bottleneck_from_upward_basis(basis, levels)
        dual = bottleneck_from_blockers(blockers, levels)
        complete = complete_basis_cutoff(basis, levels)
        old_cutoff = certificate["unified_universe_cutoff"]
        if model == "positive":
            require(basis == ((1,),) and blockers == ((1,),), (q, model, basis))
            require((old_cutoff, representing, dual, complete) == (2, 1, 1, 1),
                    (q, model, old_cutoff, representing, dual, complete))
        else:
            require(basis == ((1,), (2,)) and blockers == ((1, 2),),
                    (q, model, basis, blockers))
            require((old_cutoff, representing, dual, complete) == (2, 1, 1, 2),
                    (q, model, old_cutoff, representing, dual, complete))

        rank_values = singleton_replays = 0
        for order in AUDIT_M:
            full = gaussian.direct_family_rank_audit(q, order, model)
            selected_ranks = {}
            for selected in ((), (1,), (2,)):
                selected_ranks[selected] = gaussian.direct_family_rank_audit(
                    q, order, model, selected_types=selected)
                rank_values += 1
            require(full == 2 * order - 1, (q, model, order, full))
            rank_values += 1
            require(selected_ranks[(1,)] == full,
                    (q, model, order, selected_ranks[(1,)], full, "prefix one"))
            singleton_replays += 1
            if model == "infinite_tied_terminal":
                require(selected_ranks[(2,)] == full,
                        (q, model, order, selected_ranks[(2,)], full, "prefix two"))
                singleton_replays += 1
            if order == 2:
                require(selected_ranks[()] < full,
                        (q, model, order, selected_ranks[()], full,
                         "empty prefix failure"))
        total_rank_values += rank_values
        total_singleton_replays += singleton_replays
        rows.append({
            "q": q,
            "model": model,
            "canonical_basis": [list(edge) for edge in basis],
            "minimal_blockers": [list(edge) for edge in blockers],
            "round038_unified_universe_cutoff": old_cutoff,
            "optimal_representing_prefix": representing,
            "dual_max_min_prefix": dual,
            "optimal_complete_basis_prefix": complete,
            "old_bound_strictly_exceeds_complete_basis_optimum": old_cutoff > complete,
            "representing_and_complete_basis_optima_differ": representing < complete,
            "direct_rank_order_count": len(AUDIT_M),
            "direct_rank_value_checks": rank_values,
            "singleton_prefix_representation_checks": singleton_replays,
            "empty_prefix_first_failure_order": 2,
        })
    require(total_rank_values == 96 and total_singleton_replays == 40,
            (total_rank_values, total_singleton_replays))
    return {
        "model_rows": rows,
        "model_count": len(rows),
        "direct_rank_order_checks": 3 * len(AUDIT_M),
        "direct_rank_value_checks": total_rank_values,
        "singleton_prefix_representation_checks": total_singleton_replays,
        "mathematical_scope": "The infinite-tied separation is proved for arbitrary real q>1; the positive strict old-bound example is fixed at q=2.",
        "integer_q_audit_only": True,
        "all_order_claims_use_general_proofs_not_the_eight_order_window": True,
        "round038_unified_universe_cutoff_is_always_optimal": False,
        "round038_unified_tail_start_optimality_claimed": False,
        "arbitrary_infinite_sequence_decidability_claimed": False,
    }


def build_audit() -> dict:
    small = small_universe_audit()
    examples = abstract_examples_audit()
    gaussian = gaussian_optimal_cutoffs_audit()
    return {
        "small_universes": small,
        "abstract_examples": examples,
        "gaussian_optimal_cutoffs": gaussian,
        "scope": {
            "trace_theorem_ground_set": "arbitrary",
            "trace_theorem_restricted_subset": "arbitrary",
            "bottleneck_ground_set": "arbitrary",
            "bottleneck_level_function": "arbitrary nonnegative integer levels",
            "finite_audits_replace_general_proofs": False,
            "optimal_representing_prefix_equals_complete_basis_prefix_in_general": False,
            "round038_unified_universe_bound_is_numerically_optimal_in_general": False,
            "round038_unified_tail_start_optimality_classified": False,
            "arbitrary_infinite_coefficient_sequence_algorithm_claimed": False,
            "non_affine_eventual_rank_classified": False,
            "original_ballot_problem_solved": False,
        },
        "violation_count": 0,
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.trace-bottleneck.witness.v1",
        "round": 42,
        "claim_ids": ["B01-T125", "B01-T126"],
        "claims": [
            "For any finitely generated upset on an arbitrary ground set and any restricted subset X, the trace is generated by the normalized intersections of canonical representing edges with X. Its canonical blockers are exactly the original canonical blockers contained in X, and its maximal nonmembers are their complements in X.",
            "For every nonnegative integer level function, the first representing sublevel set has the min-max bottleneck threshold obtained from the canonical basis and the dual max-min threshold from canonical blockers. The least sublevel set containing the whole canonical basis is the maximum level of the common support. The formulas distinguish optimal representing prefixes from complete classification universes and give Gaussian counterexamples to numerical optimality of the old round-038 K-star bound.",
        ],
        "main_module": "src/typeb/transport/branch01_trace_bottleneck.py",
        "independent_verifier": "测试/只读分支01第042轮迹对偶与瓶颈验证.py",
        "theorem": "文档/分支01/定理/有限生成上升集的迹对偶与瓶颈最优初始段.md",
        "previous_round_witness": "见证/运输/branch01-finite-dual-certificate.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Trace normalization and bottleneck formulas use only finite canonical inputs and level maps. Antichain, restriction, level, transversal, and Gaussian rank enumerations are finite target audits. No saved target, witness fitting, solver, or target-coefficient scan is used.",
        "result": result,
    }


def canonical_bytes(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode()


def canonical_sha256(value: object) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def path_label(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.trace-bottleneck.witness.v1",
            "schema")
    require(payload["claim_ids"] == ["B01-T125", "B01-T126"]
            and payload["round"] == 42, "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 42, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "trace_restriction_checks": payload["result"]["small_universes"][
            "trace_restriction_checks"],
        "level_function_checks": payload["result"]["small_universes"][
            "level_function_checks"],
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
        print(json.dumps(audit_payload(), ensure_ascii=False,
                         indent=2, sort_keys=True))
    elif args.write_witness:
        print(json.dumps(write_unique_witness(args.witness),
                         ensure_ascii=False, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness),
                         ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
