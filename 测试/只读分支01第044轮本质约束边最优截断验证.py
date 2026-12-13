#!/usr/bin/env python3
"""Independent round-044 replay: combinations, deletion tests, and q-Pascal.

No project module is imported. Ordinary audits read no repository file; only
--verify reads the unique witness after independently rebuilding its result.
Finite searches audit the arbitrary-parameter proofs and never construct them.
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
TimedEdge = tuple[int, tuple[int, ...]]
ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-essential-edge-horizon.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "4206efe30163c298934b46bb1a25bb9c75ffc299f90ee0baefc7584a6d55dd59"
)
GAUSSIAN_SPECS = (
    (2, Fraction(1, 4)), (2, Fraction(1, 8)),
    (2, Fraction(1, 16)), (2, Fraction(1, 64)),
    (3, Fraction(1, 100)), (3, Fraction(1, 1000)),
)


class VerificationError(AssertionError):
    pass


def require(condition: bool, detail: object) -> None:
    if not condition:
        raise VerificationError(detail)


def subsets(universe: tuple[int, ...]) -> tuple[tuple[int, ...], ...]:
    """Independent size-ordered combinations, not project mask enumeration."""
    return tuple(candidate for size in range(len(universe) + 1)
                 for candidate in itertools.combinations(universe, size))


def normalize(universe: tuple[int, ...], timed: tuple[TimedEdge, ...]) -> tuple[TimedEdge, ...]:
    """Independent first-order validation and lexical timed-edge normalization."""
    require(bool(universe) and len(set(universe)) == len(universe)
            and tuple(sorted(universe)) == universe, universe)
    allowed = frozenset(universe)
    unique: set[TimedEdge] = set()
    terminal_seen = False
    for order, edge in timed:
        require(type(order) is int and order >= 0, (order, edge))
        canonical = tuple(sorted(set(edge)))
        require(bool(canonical) and frozenset(canonical) <= allowed,
                (order, edge, universe))
        terminal_seen = terminal_seen or order == 0
        unique.add((order, canonical))
    require(terminal_seen, "nonempty order-zero terminal edge required")
    return tuple(sorted(unique))


def essential_data(universe: tuple[int, ...], timed: tuple[TimedEdge, ...]
                   ) -> tuple[Family, dict[tuple[int, ...], int], tuple[TimedEdge, ...]]:
    """Independent antichain basis by strict-superset deletion."""
    normalized = normalize(universe, timed)
    distinct = sorted({edge for _, edge in normalized}, key=lambda edge: (len(edge), edge))
    essential = tuple(edge for edge in distinct
                      if not any(frozenset(other) < frozenset(edge) for other in distinct))
    first = {edge: min(order for order, current in normalized if current == edge)
             for edge in essential}
    for edge in essential:
        require(all(current == edge or not frozenset(current) < frozenset(edge)
                    for _, current in normalized), (edge, normalized))
    return essential, first, normalized


def optimal_horizon(universe: tuple[int, ...], timed: tuple[TimedEdge, ...]) -> int:
    _, first, _ = essential_data(universe, timed)
    return 1 + max(first.values())


def exact_horizon(universe: tuple[int, ...], timed: tuple[TimedEdge, ...], horizon: int) -> bool:
    require(type(horizon) is int and horizon >= 1, horizon)
    _, first, _ = essential_data(universe, timed)
    return all(time < horizon for time in first.values())


def hits(candidate: tuple[int, ...], edges: Family) -> bool:
    chosen = frozenset(candidate)
    return all(not chosen.isdisjoint(edge) for edge in edges)


def hitting_and_minimal(universe: tuple[int, ...], edges: Family
                        ) -> tuple[frozenset[tuple[int, ...]], Family]:
    """All hitting sets by combinations; minimality by one-element deletion."""
    hitting = tuple(candidate for candidate in subsets(universe) if hits(candidate, edges))
    minimal = tuple(candidate for candidate in hitting
                    if all(not hits(candidate[:index] + candidate[index + 1:], edges)
                           for index in range(len(candidate))))
    return frozenset(hitting), tuple(sorted(minimal, key=lambda edge: (len(edge), edge)))


def prefix(timed: tuple[TimedEdge, ...], horizon: int) -> Family:
    return tuple(edge for order, edge in timed if order < horizon)


def failure_certificate(universe: tuple[int, ...], timed: tuple[TimedEdge, ...],
                        horizon: int) -> dict:
    """Independent complement construction, with no saved target or solver."""
    require(type(horizon) is int and horizon >= 1, horizon)
    essential, first, normalized = essential_data(universe, timed)
    missing = [edge for edge in essential if first[edge] >= horizon]
    require(bool(missing), (horizon, "already exact"))
    edge = max(missing, key=lambda current: (first[current], current))
    failure = tuple(vertex for vertex in universe if vertex not in edge)
    early = prefix(normalized, horizon)
    require(hits(failure, early), (universe, timed, horizon, edge, failure))
    require(not hits(failure, tuple(current for _, current in normalized)),
            (universe, timed, horizon, edge, failure))
    return {
        "horizon": horizon, "missing_essential_edge": list(edge),
        "first_occurrence": first[edge],
        "maximal_early_admissible_nonrepresenting_family": list(failure),
        "proper_superset_cannot_replace_essential_edge": True,
    }


def abstract_audit() -> dict:
    totals = {
        "system_count": 0,
        "optimal_horizon_one_count": 0,
        "optimal_horizon_two_count": 0,
        "optimal_horizon_three_count": 0,
        "horizon_checks": 0,
        "exact_horizon_checks": 0,
        "premature_horizon_checks": 0,
        "candidate_membership_checks": 0,
        "maximal_failure_certificate_checks": 0,
        "premature_minimal_witness_checks": 0,
        "essential_transversal_involution_checks": 0,
    }
    examples = {}
    for size in (1, 2, 3):
        universe = tuple(range(1, size + 1))
        nonempty = tuple(candidate for candidate in subsets(universe) if candidate)
        optional = ((),) + nonempty
        for terminal in nonempty:
            for first_edge in optional:
                for second_edge in optional:
                    raw = [(0, terminal)]
                    if first_edge:
                        raw.append((1, first_edge))
                    if second_edge:
                        raw.extend(((2, second_edge), (3, second_edge)))
                    timed = tuple(raw)
                    essential, first, normalized = essential_data(universe, timed)
                    optimum = optimal_horizon(universe, timed)
                    require(optimum in (1, 2, 3), (universe, timed, optimum))
                    global_edges = tuple(edge for _, edge in normalized)
                    global_hitting, global_minimal = hitting_and_minimal(universe, global_edges)
                    _, involution = hitting_and_minimal(universe, global_minimal)
                    require(involution == essential,
                            (universe, timed, global_minimal, essential, involution))
                    totals["essential_transversal_involution_checks"] += 1
                    for horizon in range(1, 6):
                        early_hitting, early_minimal = hitting_and_minimal(
                            universe, prefix(normalized, horizon))
                        exact = exact_horizon(universe, timed, horizon)
                        require((early_hitting == global_hitting) == exact,
                                (universe, timed, horizon, "hitting-family equality"))
                        require((early_minimal == global_minimal) == exact,
                                (universe, timed, horizon, "minimal-transversal equality"))
                        require(exact == (horizon >= optimum),
                                (universe, timed, horizon, optimum))
                        totals["horizon_checks"] += 1
                        totals["exact_horizon_checks" if exact else
                               "premature_horizon_checks"] += 1
                        totals["candidate_membership_checks"] += len(subsets(universe))
                        if not exact:
                            certificate = failure_certificate(universe, timed, horizon)
                            failure = tuple(certificate[
                                "maximal_early_admissible_nonrepresenting_family"])
                            require(failure in early_hitting and failure not in global_hitting,
                                    (universe, timed, horizon, certificate))
                            witnesses = [family for family in early_minimal
                                         if frozenset(family) <= frozenset(failure)]
                            require(bool(witnesses), (universe, timed, horizon, failure))
                            premature = min(witnesses, key=lambda family: (len(family), family))
                            require(premature not in global_hitting,
                                    (universe, timed, horizon, premature))
                            totals["maximal_failure_certificate_checks"] += 1
                            totals["premature_minimal_witness_checks"] += 1
                    totals["system_count"] += 1
                    totals[f"optimal_horizon_{('one', 'two', 'three')[optimum - 1]}_count"] += 1
                    key = (universe, terminal, first_edge, second_edge)
                    if key == ((1, 2), (1, 2), (1,), (2,)):
                        premature = failure_certificate(universe, timed, 2)
                        require(premature["missing_essential_edge"] == [2]
                                and premature["maximal_early_admissible_nonrepresenting_family"]
                                == [1], premature)
                        examples["latest_essential_edge"] = {
                            "universe": [1, 2], "terminal_edge": [1, 2],
                            "essential_edges": [list(edge) for edge in essential],
                            "first_occurrences": {str(list(edge)): first[edge]
                                                  for edge in essential},
                            "optimal_horizon": optimum,
                            "premature_witness_at_T2": premature,
                            "global_minimal_basis": [list(edge) for edge in global_minimal],
                        }
                    if key == ((1, 2), (1,), (1, 2), (1, 2)):
                        require(optimum == 1 and essential == ((1,),),
                                (universe, timed, essential, optimum))
                        examples["early_compression_through_redundant_supersets"] = {
                            "universe": [1, 2], "terminal_edge": [1],
                            "positive_edges_are_proper_supersets": True,
                            "essential_edges": [[1]], "first_occurrence_of_essential_edge": 0,
                            "optimal_horizon": optimum,
                            "global_minimal_basis": [list(edge) for edge in global_minimal],
                        }
    require(totals == {
        "system_count": 500, "optimal_horizon_one_count": 132,
        "optimal_horizon_two_count": 170, "optimal_horizon_three_count": 198,
        "horizon_checks": 2500, "exact_horizon_checks": 1934,
        "premature_horizon_checks": 566, "candidate_membership_checks": 18920,
        "maximal_failure_certificate_checks": 566,
        "premature_minimal_witness_checks": 566,
        "essential_transversal_involution_checks": 500,
    }, totals)
    require(len(examples) == 2, examples)
    return {
        **totals, "universe_sizes": [1, 2, 3],
        "positive_order_presentations": "orders 1 and 2 are arbitrary; order 3 repeats order 2",
        "audited_horizons": [1, 2, 3, 4, 5], "examples": examples,
        "finite_audits_replace_arbitrary_finite_universe_proof": False,
        "violation_count": 0,
    }


@lru_cache(maxsize=None)
def choose_q(q: int, n: int, k: int) -> int:
    """Independent integer q-Pascal recurrence."""
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return choose_q(q, n - 1, k - 1) + q ** k * choose_q(q, n - 1, k)


def fixed_rank(q: int, d: int, coefficient: Fraction, order: int) -> int:
    require(order >= d, (q, d, order))
    rank = order
    while Fraction(choose_q(q, rank, order),
                   choose_q(q, rank, order - d)) < coefficient:
        rank += 1
    return rank


def q_power(q: int, exponent: int) -> Fraction:
    return Fraction(q ** exponent) if exponent >= 0 else Fraction(1, q ** (-exponent))


def independent_offset(q: int, d: int, coefficient: Fraction) -> tuple[int, bool]:
    for offset in range(-8, 9):
        limit = q_power(q, d * (offset + d))
        passes = coefficient < limit or (coefficient == limit and offset + d >= 0)
        if passes:
            return offset, coefficient == limit
    raise VerificationError((q, d, coefficient, "offset search"))


def independent_onset(q: int, d: int, coefficient: Fraction, offset: int = 1) -> int:
    order = max(1, d)
    while fixed_rank(q, d, coefficient, order) != 2 * order + offset:
        order += 1
        require(order <= 64, (q, d, coefficient, offset, "onset audit bound"))
    return order


def two_type_certificate(q: int, epsilon: Fraction) -> dict:
    upper = min(Fraction(1, q + 1), Fraction(q * q - q))
    require(Fraction(0) < epsilon < upper, (q, epsilon))
    a1, a2 = q + epsilon, Fraction(q ** 6)
    offset1, critical1 = independent_offset(q, 1, a1)
    offset2, critical2 = independent_offset(q, 2, a2)
    require((offset1, offset2, critical1, critical2) == (1, 1, False, True),
            (q, epsilon, offset1, offset2, critical1, critical2))
    m1, m2 = independent_onset(q, 1, a1), independent_onset(q, 2, a2)
    require(m1 > m2 >= 2, (q, epsilon, m1, m2))
    return {"a1": a1, "a2": a2, "m1": m1, "purity": m2, "old_tail_start": m1}


def rank_of(q: int, order: int, coefficients: dict[int, Fraction]) -> int:
    return max([order, *(fixed_rank(q, d, value, order)
                         for d, value in coefficients.items() if d <= order)])


def gaussian_audit() -> dict:
    rows = []
    totals = {
        "direct_rank_order_checks": 0,
        "direct_rank_value_checks": 0,
        "direct_attainer_checks": 0,
        "horizon_checks": 0,
        "premature_horizon_checks": 0,
        "singleton_representation_rank_checks": 0,
    }
    for q, epsilon in GAUSSIAN_SPECS:
        certificate = two_type_certificate(q, epsilon)
        a1, a2 = certificate["a1"], certificate["a2"]
        m1, purity = certificate["m1"], certificate["purity"]
        timed = [(0, (1, 2))]
        for order in range(1, m1 + 2):
            coefficients = {1: a1} if order == 1 else {1: a1, 2: a2}
            full = rank_of(q, order, coefficients)
            fixed = {d: fixed_rank(q, d, value, order)
                     for d, value in coefficients.items()}
            attainers = tuple(d for d in sorted(fixed) if fixed[d] == full)
            if full > order:
                require(bool(attainers), (q, epsilon, order, full))
                timed.append((order, attainers))
            totals["direct_rank_order_checks"] += 1
            totals["direct_attainer_checks"] += 1
            totals["direct_rank_value_checks"] += 1 + len(fixed)
        essential, first, normalized = essential_data((1, 2), tuple(timed))
        optimum = optimal_horizon((1, 2), tuple(timed))
        require(essential == ((1,), (2,)) and first == {(1,): 1, (2,): purity},
                (q, epsilon, essential, first))
        require(optimum == purity + 1, (q, epsilon, optimum, purity))
        _, global_minimal = hitting_and_minimal(
            (1, 2), tuple(edge for _, edge in normalized))
        require(global_minimal == ((1, 2),), (q, epsilon, global_minimal))
        for horizon in range(1, m1 + 3):
            _, current = hitting_and_minimal((1, 2), prefix(normalized, horizon))
            require((current == global_minimal) == (horizon >= optimum),
                    (q, epsilon, horizon, current, global_minimal, optimum))
            totals["horizon_checks"] += 1
            totals["premature_horizon_checks"] += horizon < optimum
        failure = failure_certificate((1, 2), tuple(timed), purity)
        require(failure["missing_essential_edge"] == [2]
                and failure["maximal_early_admissible_nonrepresenting_family"] == [1],
                (q, epsilon, failure))
        rows.append({
            "family": "round043_two_type", "q": q, "epsilon": str(epsilon),
            "purity_start": purity, "old_tail_start": certificate["old_tail_start"],
            "essential_edges": [list(edge) for edge in essential],
            "first_occurrences": {"[1]": 1, "[2]": purity},
            "absolute_optimal_horizon": optimum,
            "global_minimal_basis": [[1, 2]],
            "premature_maximal_failure_at_purity": failure,
            "direct_audit_last_order": m1 + 1,
        })

    for q in (2, 3):
        model = "infinite_tied_terminal"
        # Independently check the certified terminal universe and both onset scans.
        for d, value in ((1, Fraction(1)), (2, q_power(q, 2))):
            offset, critical = independent_offset(q, d, value)
            onset = independent_onset(q, d, value, offset)
            require(offset == -1 and onset == (1 if d == 1 else 2),
                    (q, d, offset, critical, onset))
        timed = [(0, (1, 2))]
        for order in range(1, 9):
            coefficients = {d: (Fraction(1) if d == 1 else q_power(q, 2) if d == 2
                                else q_power(q, d * (d - 1) - 1))
                            for d in range(1, order + 1)}
            full = rank_of(q, order, coefficients)
            fixed = {d: fixed_rank(q, d, value, order)
                     for d, value in coefficients.items()}
            require(full == 2 * order - 1, (q, order, full))
            trace = tuple(d for d in (1, 2) if fixed.get(d) == full)
            if full > order:
                require(trace == (1, 2), (q, order, trace, fixed, full))
                timed.append((order, trace))
            for selected in (1, 2):
                selected_coefficients = ({selected: coefficients[selected]}
                                         if selected in coefficients else {})
                selected_rank = rank_of(q, order, selected_coefficients)
                require(selected_rank == full, (q, order, selected, selected_rank, full))
                totals["singleton_representation_rank_checks"] += 1
            totals["direct_rank_order_checks"] += 1
            totals["direct_attainer_checks"] += 1
            totals["direct_rank_value_checks"] += 1 + len(fixed)
        essential, first, normalized = essential_data((1, 2), tuple(timed))
        optimum = optimal_horizon((1, 2), tuple(timed))
        require(essential == ((1, 2),) and first == {(1, 2): 0} and optimum == 1,
                (q, essential, first, optimum))
        _, global_minimal = hitting_and_minimal(
            (1, 2), tuple(edge for _, edge in normalized))
        require(global_minimal == ((1,), (2,)), (q, global_minimal))
        for horizon in range(1, 10):
            _, current = hitting_and_minimal((1, 2), prefix(normalized, horizon))
            require(current == global_minimal, (q, horizon, current, global_minimal))
            totals["horizon_checks"] += 1
        rows.append({
            "family": model, "q": q, "purity_start": 2,
            "old_tail_start": 2, "essential_edges": [[1, 2]],
            "first_occurrences": {"[1, 2]": 0},
            "absolute_optimal_horizon": 1,
            "global_minimal_basis": [[1], [2]],
            "direct_audit_last_order": 8,
        })

    symbolic_infinite = ((0, (1, 2)), (2, (1, 2)))
    symbolic_two_type = ((0, (1, 2)), (1, (1,)), (2, (2,)))
    require(optimal_horizon((1, 2), symbolic_infinite) == 1,
            "symbolic infinite-tied horizon")
    require(optimal_horizon((1, 2), symbolic_two_type) == 3,
            "symbolic two-type horizon")
    # Independent replay of round 043's anchor test in both Boolean branches.
    forced = all(not frozenset(generator).isdisjoint((1, 2))
                 for generator in ((1,), (2,)))
    missing = all(not frozenset(generator).isdisjoint((2,))
                  for generator in ((1,),))
    require(2 + (0 if forced else 1) == 2 and 2 + (0 if missing else 1) == 3,
            "symbolic pure horizon mismatch")
    return {
        "model_rows": rows, "model_count": len(rows), **totals,
        "round043_two_type_model_count": 6,
        "infinite_tied_integer_q_model_count": 2,
        "all_two_type_absolute_optima_equal_purity_plus_one": True,
        "all_infinite_tied_absolute_optima_equal_one": True,
        "arbitrary_real_q_infinite_tied_absolute_optimum": 1,
        "arbitrary_real_q_infinite_tied_purity_certified_optimum": 2,
        "arbitrary_real_q_infinite_tied_strict_pre_purity_compression": True,
        "round043_family_absolute_optimum_formula": "b+1 for every b=M_2^sharp",
        "round043_upper_bound_remains_sharp": True,
        "pure_certificate_horizon_is_not_always_absolute": True,
        "integer_q_rational_audit_only": True,
        "finite_windows_replace_all_order_proof": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    return {
        "abstract_temporal_hypergraphs": abstract_audit(),
        "gaussian_essential_horizons": gaussian_audit(),
        "scope": {
            "timed_constraint_universe": "arbitrary finite nonempty universe",
            "optimal_horizon_range": "every positive integer T",
            "essential_first_occurrence_formula_proved": True,
            "premature_maximal_failure_witness_proved": True,
            "round038_pre_purity_tail_horizon_classified_under_finite_timed_certificate": True,
            "round043_pure_certificate_bounds_preserved": True,
            "round043_pure_horizon_always_absolute": False,
            "arbitrary_infinite_coefficient_sequence_algorithm_claimed": False,
            "non_affine_eventual_rank_classified": False,
            "original_ballot_problem_solved": False,
            "finite_audits_replace_general_proofs": False,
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
    require(payload["schema"] == "typeb.branch01.essential-edge-horizon.witness.v1",
            "schema")
    require(payload["round"] == 44
            and payload["claim_ids"] == ["B01-T129", "B01-T130"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "independent witness replay")
    return {
        "status": "verified", "round": 44, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "abstract_system_count": payload["result"]["abstract_temporal_hypergraphs"]["system_count"],
        "gaussian_model_count": payload["result"]["gaussian_essential_horizons"]["model_count"],
    }


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.verify != args.audit_json, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps({
            "schema": "typeb.branch01.essential-edge-horizon.independent-audit.v1",
            "round": 44, "result": build_audit(),
        }, ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
