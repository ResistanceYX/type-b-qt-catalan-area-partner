#!/usr/bin/env python3
"""Independent round-042 replay: combinations, deletion minimality, q-Pascal.

No project module is imported and ordinary audits read no repository file.
Only --verify reads the unique witness after independently rebuilding its result.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path

Family = tuple[tuple[int, ...], ...]
ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-trace-bottleneck.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "132ce2cf3d3a0a3e6e8cda82131df7e22dcfbaa51495ac3bed83ef385e7f55b9"
)
AUDIT_Q = (2, 3)
AUDIT_M = tuple(range(1, 9))


class VerificationError(AssertionError):
    pass


def require(condition: bool, detail: object) -> None:
    if not condition:
        raise VerificationError(detail)


def subsets(universe: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    """Independent size-ordered combinations rather than mask enumeration."""
    return tuple(candidate for size in range(len(universe) + 1)
                 for candidate in itertools.combinations(universe, size))


def normalize(edges: Family) -> Family:
    """Incremental antichain normalization with strict-subset deletion."""
    unique = sorted(set(tuple(sorted(set(edge))) for edge in edges),
                    key=lambda edge: (len(edge), edge))
    kept: list[tuple[int, ...]] = []
    for edge in unique:
        if not any(set(other) <= set(edge) for other in kept):
            kept.append(edge)
    return tuple(sorted(kept, key=lambda edge: (len(edge), edge)))


def generated(candidate: tuple[int, ...], basis: Family) -> bool:
    chosen = set(candidate)
    return any(set(edge).issubset(chosen) for edge in basis)


def hits(candidate: tuple[int, ...], edges: Family) -> bool:
    chosen = set(candidate)
    return all(not set(edge).isdisjoint(chosen) for edge in edges)


def blockers_by_deletion(universe: tuple[int, ...], edges: Family) -> Family:
    """Independent one-element deletion minimality."""
    answer = []
    for candidate in subsets(universe):
        if not hits(candidate, edges):
            continue
        minimal = True
        for index in range(len(candidate)):
            reduced = candidate[:index] + candidate[index + 1:]
            if hits(reduced, edges):
                minimal = False
                break
        if minimal:
            answer.append(candidate)
    return tuple(answer)


def structure(universe: tuple[int, ...], canonical: Family) -> dict:
    require(normalize(canonical) == canonical, (universe, canonical))
    candidates = subsets(universe)
    representing = tuple(candidate for candidate in candidates
                         if generated(candidate, canonical))
    blockers = blockers_by_deletion(universe, canonical)
    maxima = tuple(tuple(vertex for vertex in universe if vertex not in blocker)
                   for blocker in blockers)
    require(blockers_by_deletion(universe, blockers) == canonical,
            (universe, canonical, blockers, "independent involution"))
    return {"representing": representing, "minimal_blockers": blockers,
            "maximal_nonmembers": maxima}


def edge_max_level(edge: tuple[int, ...], levels: dict[int, int]) -> int:
    return max([levels[vertex] for vertex in edge], default=0)


def blocker_min_level(blocker: tuple[int, ...],
                      levels: dict[int, int]) -> int | None:
    return min([levels[vertex] for vertex in blocker], default=None)


def trace_basis(canonical: Family, kept: tuple[int, ...]) -> Family:
    allowed = frozenset(kept)
    return normalize(tuple(tuple(sorted(frozenset(edge).intersection(allowed)))
                           for edge in canonical))


def bottleneck_from_upward_basis(basis: Family,
                                 levels: dict[int, int]) -> int | None:
    values = [edge_max_level(edge, levels) for edge in basis]
    return min(values) if values else None


def bottleneck_from_blockers(blockers: Family,
                             levels: dict[int, int]) -> int | None:
    if len(blockers) == 0:
        return 0
    if blockers == ((),):
        return None
    values = [blocker_min_level(blocker, levels) for blocker in blockers]
    require(all(value is not None for value in values), values)
    return max(value for value in values if value is not None)


def complete_basis_cutoff(canonical: Family, levels: dict[int, int]) -> int:
    values = [edge_max_level(edge, levels) for edge in canonical]
    return max(values) if values else 0


def prefix_at_level(universe: tuple[int, ...], levels: dict[int, int],
                    level: int) -> tuple[int, ...]:
    return tuple(vertex for vertex in universe if levels[vertex] <= level)


def support(edges: Family) -> tuple[int, ...]:
    return tuple(sorted({vertex for edge in edges for vertex in edge}))


def canonical_bases_small_audit(universe: tuple[int, ...]) -> tuple[Family, ...]:
    candidates = subsets(universe)
    raw_families = itertools.chain.from_iterable(
        itertools.combinations(candidates, size)
        for size in range(len(candidates) + 1))
    return tuple(sorted({normalize(raw) for raw in raw_families},
                        key=lambda family: (len(family), family)))


def small_universe_audit() -> dict:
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
        candidates = subsets(universe)
        canonicals = canonical_bases_small_audit(universe)
        require(len(canonicals) == expected_bases[size],
                (size, len(canonicals)))
        row = {"universe_size": size, "canonical_basis_count": len(canonicals)}
        local = {key: 0 for key in totals if key != "canonical_basis_count"}
        for canonical in canonicals:
            original = structure(universe, canonical)
            blockers = original["minimal_blockers"]
            representing = frozenset(original["representing"])
            for kept in candidates:
                allowed = frozenset(kept)
                trace = trace_basis(canonical, kept)
                traced = structure(kept, trace)
                selected = tuple(blocker for blocker in blockers
                                 if frozenset(blocker).issubset(allowed))
                require(traced["minimal_blockers"] == selected,
                        (universe, canonical, kept, "selected blockers"))
                maxima = tuple(tuple(vertex for vertex in kept
                                     if vertex not in blocker)
                               for blocker in selected)
                require(traced["maximal_nonmembers"] == maxima,
                        (universe, canonical, kept, "maximal trace nonmembers"))
                require(support(trace) == support(selected),
                        (universe, canonical, kept, "trace support"))
                direct_trace = frozenset(
                    tuple(vertex for vertex in member if vertex in allowed)
                    for member in representing)
                for candidate in subsets(kept):
                    require((candidate in direct_trace)
                            == generated(candidate, trace)
                            == hits(candidate, selected),
                            (universe, canonical, kept, candidate))
                    local["trace_candidate_membership_checks"] += 1
                for key in ("trace_restriction_checks",
                            "trace_blocker_selection_checks",
                            "trace_maximal_nonmember_checks", "trace_support_checks"):
                    local[key] += 1

            for values in itertools.product(range(3), repeat=size):
                levels = dict(zip(universe, values))
                upward = bottleneck_from_upward_basis(canonical, levels)
                dual = bottleneck_from_blockers(blockers, levels)
                complete = complete_basis_cutoff(canonical, levels)
                require(upward == dual, (universe, canonical, values, upward, dual))
                require(complete == max([levels[vertex] for vertex in support(canonical)],
                                        default=0),
                        (universe, canonical, values, "support maximum"))
                if upward is not None:
                    require(any(edge_max_level(edge, levels) == upward
                                for edge in canonical), "earliest edge")
                    if blockers:
                        require(any(blocker_min_level(blocker, levels) == upward
                                    for blocker in blockers), "latest blocker")
                for level in range(4):
                    prefix = prefix_at_level(universe, levels, level)
                    require((prefix in representing) == hits(prefix, blockers)
                            == (upward is not None and level >= upward),
                            (universe, canonical, values, level))
                    contains_all = all(frozenset(edge).issubset(prefix)
                                       for edge in canonical)
                    require(contains_all == (level >= complete),
                            (universe, canonical, values, level, "all basis"))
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
    original = structure(universe, canonical)
    trace = trace_basis(canonical, kept)
    traced = structure(kept, trace)
    require(trace == ((2,),), trace)
    require(traced["minimal_blockers"] == ((2,),), traced)
    trace_example = {
        "universe": list(universe),
        "canonical_basis": [list(edge) for edge in canonical],
        "kept_set": list(kept),
        "original_blockers": [list(edge) for edge in original["minimal_blockers"]],
        "trace_basis": [list(edge) for edge in trace],
        "trace_blockers": [list(edge) for edge in traced["minimal_blockers"]],
        "trace_common_support": list(support(trace)),
        "naive_original_support_intersection": [1, 2],
        "support_intersection_rule_valid": False,
        "trace_representing_count": len(traced["representing"]),
    }

    separated_universe = (1, 2, 100)
    separated_basis = ((2,), (1, 100))
    separated = structure(separated_universe, separated_basis)
    levels = {vertex: vertex for vertex in separated_universe}
    representing = bottleneck_from_upward_basis(separated_basis, levels)
    dual = bottleneck_from_blockers(separated["minimal_blockers"], levels)
    complete = complete_basis_cutoff(separated_basis, levels)
    raw = ((1, 100), (1, 2, 100), (2,))
    require(normalize(raw) == separated_basis, raw)
    require(bottleneck_from_upward_basis(raw, levels) == representing, raw)
    require((representing, dual, complete) == (2, 2, 100),
            (representing, dual, complete))
    require(not generated(prefix_at_level(separated_universe, levels, 1),
                          separated_basis), "first prefix")
    require(generated(prefix_at_level(separated_universe, levels, 2),
                      separated_basis), "second prefix")
    separation_example = {
        "universe": list(separated_universe),
        "canonical_basis": [list(edge) for edge in separated_basis],
        "minimal_blockers": [list(edge) for edge in separated["minimal_blockers"]],
        "common_support": list(support(separated_basis)),
        "optimal_representing_level": representing,
        "dual_max_min_level": dual,
        "optimal_complete_basis_level": complete,
        "earliest_basis_edges": [[2]],
        "latest_blockers": [[2, 100]],
        "raw_redundant_presentation": [list(edge) for edge in raw],
        "raw_presentation_threshold_invariant": True,
    }

    empty = structure((1, 2), ())
    full = structure((1, 2), ((),))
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


@lru_cache(maxsize=None)
def gaussian(q: int, n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n - 1, k - 1) + q ** k * gaussian(q, n - 1, k)


def coefficient_at(q: int, d: int, model: str) -> Fraction:
    require(q in AUDIT_Q and type(d) is int and d >= 1, (q, d, model))
    if model == "positive":
        require(q == 2, (q, model))
        return Fraction(1) if d == 1 else Fraction(2 ** (d * (d - 1) - 2))
    require(model == "infinite_tied_terminal", model)
    if d == 1:
        return Fraction(1)
    if d == 2:
        return Fraction(q ** 2)
    return Fraction(q ** (d * (d - 1) - 1))


@lru_cache(maxsize=None)
def direct_fixed_rank(q: int, d: int, coefficient: Fraction, m: int) -> int:
    require(m >= d, (q, d, m))
    rank = m
    while Fraction(gaussian(q, rank, m), gaussian(q, rank, m - d)) < coefficient:
        rank += 1
    return rank


def direct_rank(q: int, m: int, model: str,
                selected: tuple[int, ...] | None = None) -> int:
    active = tuple(range(1, m + 1)) if selected is None else selected
    ranks = [direct_fixed_rank(q, d, coefficient_at(q, d, model), m)
             for d in active if d <= m]
    return max([m, *ranks])


def exact_onset_to_minus_one(q: int, d: int, model: str) -> int:
    coefficient = coefficient_at(q, d, model)
    order = max(d, 1)
    while direct_fixed_rank(q, d, coefficient, order) != 2 * order - 1:
        order += 1
        require(order <= 20, (q, d, model, "independent onset bound"))
    return order


def gaussian_optimal_cutoffs_audit() -> dict:
    rows = []
    total_rank_values = total_singleton_replays = 0
    specifications = ((2, "positive"), (2, "infinite_tied_terminal"),
                      (3, "infinite_tied_terminal"))
    for q, model in specifications:
        if model == "positive":
            basis = ((1,),)
            anchors = (1,)
        else:
            basis = ((1,), (2,))
            anchors = (1, 2)
        purity = 2
        onsets = [exact_onset_to_minus_one(q, d, model) for d in anchors]
        old_cutoff = max([purity, *onsets])
        universe = (1, 2)
        blockers = blockers_by_deletion(universe, basis)
        levels = {1: 1, 2: 2}
        representing = bottleneck_from_upward_basis(basis, levels)
        dual = bottleneck_from_blockers(blockers, levels)
        complete = complete_basis_cutoff(basis, levels)
        if model == "positive":
            require(blockers == ((1,),), blockers)
            require((old_cutoff, representing, dual, complete) == (2, 1, 1, 1),
                    (q, model, old_cutoff, representing, dual, complete))
        else:
            require(blockers == ((1, 2),), blockers)
            require((old_cutoff, representing, dual, complete) == (2, 1, 1, 2),
                    (q, model, old_cutoff, representing, dual, complete))

        rank_values = singleton_replays = 0
        for order in AUDIT_M:
            full = direct_rank(q, order, model)
            selected_ranks = {}
            for selected in ((), (1,), (2,)):
                selected_ranks[selected] = direct_rank(q, order, model, selected)
                rank_values += 1
            require(full == 2 * order - 1, (q, model, order, full))
            rank_values += 1
            require(selected_ranks[(1,)] == full,
                    (q, model, order, "singleton one"))
            singleton_replays += 1
            if model == "infinite_tied_terminal":
                require(selected_ranks[(2,)] == full,
                        (q, model, order, "singleton two"))
                singleton_replays += 1
            if order == 2:
                require(selected_ranks[()] < full, (q, model, "empty prefix"))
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


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.trace-bottleneck.witness.v1",
            "schema")
    require(payload["round"] == 42
            and payload["claim_ids"] == ["B01-T125", "B01-T126"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "independent witness replay")
    return {
        "status": "verified", "round": 42, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "trace_restriction_checks": payload["result"]["small_universes"][
            "trace_restriction_checks"],
        "level_function_checks": payload["result"]["small_universes"][
            "level_function_checks"],
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.verify != args.audit_json, "choose exactly one operation")
    if args.audit_json:
        result = build_audit()
        print(json.dumps({"schema": "typeb.branch01.trace-bottleneck.independent-audit.v1",
                          "round": 42, "result": result},
                         ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
