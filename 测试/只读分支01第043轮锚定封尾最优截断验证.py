#!/usr/bin/env python3
"""Independent round-043 replay: combinations, deletion tests, and q-Pascal.

No project module is imported.  Ordinary audits read no repository file; only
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
ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-anchor-tail-cutoff.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "80d5ae5bd3843eed3432ad0ab25f7d21cef34f7d49666338ef3673e5247370a3"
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


def admissible(candidate: tuple[int, ...], terminal: frozenset[int],
               edges: Family) -> bool:
    chosen = frozenset(candidate)
    return not chosen.isdisjoint(terminal) and all(
        not chosen.isdisjoint(edge) for edge in edges)


def minimal_by_deletion(universe: tuple[int, ...], terminal_types: tuple[int, ...],
                        edges: Family) -> Family:
    """Independent one-element deletion characterization of inclusion-minimality."""
    terminal = frozenset(terminal_types)
    answer = []
    for candidate in subsets(universe):
        if not admissible(candidate, terminal, edges):
            continue
        if all(not admissible(candidate[:index] + candidate[index + 1:],
                              terminal, edges)
               for index in range(len(candidate))):
            answer.append(candidate)
    return tuple(answer)


def anchor_forced(generators: Family, anchor: tuple[int, ...]) -> bool:
    require(bool(generators) and bool(anchor), (generators, anchor))
    target = frozenset(anchor)
    return all(not target.isdisjoint(generator) for generator in generators)


def optimal_horizon(purity: int, generators: Family,
                    anchor: tuple[int, ...]) -> int:
    require(type(purity) is int and purity >= 1, purity)
    return purity + (0 if anchor_forced(generators, anchor) else 1)


def old_horizon(purity: int, effective: dict[int, int]) -> int:
    require(effective and purity >= 1, (purity, effective))
    return max([purity, *effective.values()])


def edge_table(terminal: tuple[int, ...], early: tuple[int, ...],
               effective: dict[int, int], last: int) -> dict[int, Family]:
    table = {1: (early,) if early else ()}
    for order in range(2, last + 1):
        edge = tuple(c for c in terminal if effective[c] <= order)
        table[order] = (edge,) if edge else ()
    return table


def abstract_audit() -> dict:
    totals = {
        "system_count": 0, "horizon_at_purity_count": 0,
        "horizon_after_purity_count": 0, "old_bound_strictly_excessive_count": 0,
        "old_bound_tight_count": 0, "candidate_minimality_checks": 0,
        "global_minimality_checks": 0, "direct_exact_horizon_checks": 0,
        "old_bound_sufficiency_checks": 0,
    }
    examples = {}
    for size in (1, 2, 3):
        universe = tuple(range(1, size + 1))
        for terminal in subsets(universe):
            if not terminal:
                continue
            onset_choices = [tuple(range(max(2, c), 5)) for c in terminal]
            for onset_values in itertools.product(*onset_choices):
                effective = dict(zip(terminal, onset_values))
                anchor = tuple(c for c in terminal if effective[c] <= 2)
                if not anchor:
                    continue
                for early in subsets(universe):
                    old = old_horizon(2, effective)
                    table = edge_table(terminal, early, effective, old)
                    global_basis = minimal_by_deletion(
                        universe, terminal,
                        tuple(edge for order in sorted(table) for edge in table[order]))
                    early_basis = minimal_by_deletion(
                        universe, terminal, (early,) if early else ())
                    predicted = optimal_horizon(2, early_basis, anchor)
                    exact = []
                    for horizon in (2, 3):
                        constraints = tuple(edge for order in range(1, horizon)
                                            for edge in table[order])
                        current = minimal_by_deletion(universe, terminal, constraints)
                        totals["candidate_minimality_checks"] += len(current)
                        if current == global_basis:
                            exact.append(horizon)
                    require(exact == ([2, 3] if predicted == 2 else [3]),
                            (universe, terminal, effective, early, predicted, exact))
                    old_constraints = tuple(edge for order in range(1, old)
                                            for edge in table[order])
                    require(minimal_by_deletion(universe, terminal, old_constraints)
                            == global_basis,
                            (universe, terminal, effective, early, "old bound"))
                    totals["system_count"] += 1
                    totals["horizon_at_purity_count" if predicted == 2 else
                           "horizon_after_purity_count"] += 1
                    totals["old_bound_strictly_excessive_count" if old > predicted else
                           "old_bound_tight_count"] += 1
                    totals["global_minimality_checks"] += len(global_basis)
                    totals["direct_exact_horizon_checks"] += 2
                    totals["old_bound_sufficiency_checks"] += 1
                    key = (universe, terminal, tuple(sorted(effective.items())), early)
                    if key == ((1, 2), (1, 2), ((1, 2), (2, 4)), (1,)):
                        examples["anchor_forced_at_purity"] = {
                            "early_generators": [list(edge) for edge in early_basis],
                            "anchor": list(anchor),
                            "global_basis": [list(edge) for edge in global_basis],
                            "old_tail_start": old, "optimal_horizon": predicted,
                        }
                    if key == ((1, 2), (1, 2), ((1, 2), (2, 3)), ()):
                        examples["old_bound_tight_after_purity"] = {
                            "early_generators": [list(edge) for edge in early_basis],
                            "anchor": list(anchor),
                            "global_basis": [list(edge) for edge in global_basis],
                            "old_tail_start": old, "optimal_horizon": predicted,
                        }
    require(totals == {
        "system_count": 198, "horizon_at_purity_count": 64,
        "horizon_after_purity_count": 134,
        "old_bound_strictly_excessive_count": 107, "old_bound_tight_count": 91,
        "candidate_minimality_checks": 570, "global_minimality_checks": 236,
        "direct_exact_horizon_checks": 396, "old_bound_sufficiency_checks": 198,
    }, totals)
    require(len(examples) == 2, examples)
    return {**totals, "purity_start": 2, "universe_sizes": [1, 2, 3],
            "effective_onset_range": [2, 3, 4], "examples": examples,
            "pre_purity_horizons_classified": False, "violation_count": 0}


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


def rank_of(q: int, order: int, a1: Fraction, a2: Fraction,
            selected: tuple[int, ...] | None = None) -> int:
    types = (1, 2) if selected is None else selected
    ranks = [fixed_rank(q, d, a1 if d == 1 else a2, order)
             for d in types if d <= order]
    return max([order, *ranks])


def q_power(q: int, exponent: int) -> Fraction:
    return Fraction(q ** exponent) if exponent >= 0 else Fraction(1, q ** (-exponent))


def independent_offset(q: int, d: int, coefficient: Fraction) -> tuple[int, bool]:
    for offset in range(-8, 9):
        limit = q_power(q, d * (offset + d))
        passes = (coefficient < limit or
                  (coefficient == limit and offset + d >= 0))
        if passes:
            return offset, coefficient == limit
    raise VerificationError((q, d, coefficient, "offset search"))


def independent_onset(q: int, d: int, coefficient: Fraction) -> int:
    order = max(1, d)
    while fixed_rank(q, d, coefficient, order) != 2 * order + 1:
        order += 1
        require(order <= 64, (q, d, coefficient, "onset audit bound"))
    return order


def certificate(q: int, epsilon: Fraction) -> dict:
    upper = min(Fraction(1, q + 1), Fraction(q * q - q))
    require(Fraction(0) < epsilon < upper, (q, epsilon))
    a1, a2 = q + epsilon, Fraction(q ** 6)
    offset1, critical1 = independent_offset(q, 1, a1)
    offset2, critical2 = independent_offset(q, 2, a2)
    require((offset1, offset2, critical1, critical2) == (1, 1, False, True),
            (q, epsilon, offset1, offset2, critical1, critical2))
    m1, m2 = independent_onset(q, 1, a1), independent_onset(q, 2, a2)
    purity = m2
    require(m1 > purity and purity >= 2, (q, epsilon, m1, m2))
    effective = {1: m1, 2: max(2, m2)}
    old = old_horizon(purity, effective)
    optimal = optimal_horizon(purity, ((1,),), (2,))
    require((old, optimal) == (m1, purity + 1), (q, epsilon, old, optimal))
    return {"q": q, "epsilon": epsilon, "a1": a1, "a2": a2,
            "exact_onsets": {1: m1, 2: m2}, "old_universe_cutoff": m1,
            "old_tail_start": old, "optimal_horizon": optimal,
            "purity_start": purity}


def gaussian_audit() -> dict:
    rows = []
    orders_total = values_total = attainers_total = 0
    for q, epsilon in GAUSSIAN_SPECS:
        cert = certificate(q, epsilon)
        a1, a2, m1 = cert["a1"], cert["a2"], cert["exact_onsets"][1]
        purity = cert["purity_start"]
        require(purity == 2, (q, epsilon, purity, "audited integer models"))
        surviving = {candidate: True for candidate in ((), (1,), (2,), (1, 2))}
        ratio_checks = 0
        for order in range(1, m1 + 2):
            full = rank_of(q, order, a1, a2)
            expected = (2 if order == 1 else
                        2 * order if order < purity else 2 * order + 1)
            require(full == expected, (q, epsilon, order, full))
            active = (1,) if order == 1 else (1, 2)
            fixed = {d: fixed_rank(q, d, a1 if d == 1 else a2, order)
                     for d in active}
            attainers = tuple(d for d in active if fixed[d] == full)
            if order < purity:
                require(1 in attainers and fixed[1] == full,
                        (q, epsilon, order, attainers, fixed, "early type one"))
            else:
                require(attainers == ((1, 2) if order >= m1 else (2,)),
                        (q, epsilon, order, attainers))
            if order >= 2:
                if order < purity:
                    require(fixed[2] <= 2 * order,
                            (q, epsilon, order, "type two before onset"))
                else:
                    require(fixed[2] == 2 * order + 1,
                            (q, epsilon, order, "type two"))
                ratio = Fraction(choose_q(q, 2 * order, order),
                                 choose_q(q, 2 * order, order - 1))
                require(ratio == Fraction(q ** (order + 1) - 1,
                                          q ** order - 1),
                        (q, epsilon, order, ratio))
                if order < m1:
                    require(a1 <= ratio and fixed[1] == 2 * order,
                            (q, epsilon, order, "before onset"))
                else:
                    require(a1 > ratio and fixed[1] == 2 * order + 1,
                            (q, epsilon, order, "at onset"))
                ratio_checks += 1
            for candidate in surviving:
                surviving[candidate] = (surviving[candidate] and
                                        rank_of(q, order, a1, a2, candidate) == full)
                values_total += 1
            values_total += 1 + len(fixed)
            attainers_total += 1
            orders_total += 1
        basis = tuple(candidate for candidate, represents in surviving.items() if represents)
        require(basis == ((1, 2),), (q, epsilon, surviving))
        terminal = (1, 2)
        at_one = minimal_by_deletion((1, 2), terminal, ())
        at_two = minimal_by_deletion((1, 2), terminal, ((1,),))
        at_three = minimal_by_deletion((1, 2), terminal, ((1,), (2,)))
        at_old = minimal_by_deletion((1, 2), terminal, ((1,), (2,)))
        require(at_one == ((1,), (2,)) and at_two == ((1,),)
                and at_three == at_old == ((1, 2),),
                (q, epsilon, at_one, at_two, at_three, at_old))
        rows.append({
            "q": q, "epsilon": str(epsilon), "A1": str(a1), "A2": str(a2),
            "eventual_offsets": {"1": 1, "2": 1},
            "full_rank_rule": "R(1)=2; R(m)=2m+1 for every m>=2",
            "affine_onset": purity, "purity_start": purity,
            "exact_onsets": {"1": m1, "2": purity},
            "attainer_rule": "T(1)={1}; T(m)={2} for 2<=m<M_1; T(m)={1,2} for m>=M_1",
            "old_universe_cutoff": cert["old_universe_cutoff"],
            "old_tail_start": cert["old_tail_start"],
            "early_generators_at_purity": [[1]], "purity_anchor": [2],
            "optimal_certified_horizon": purity + 1,
            "optimal_horizon_over_all_positive_T_in_this_model": purity + 1,
            "old_minus_optimal_gap": m1 - (purity + 1),
            "old_bound_strictly_excessive": m1 > purity + 1,
            "global_minimal_basis": [[1, 2]],
            "minimal_admissible_at_T1": [[1], [2]],
            "minimal_admissible_at_T2": [[1]],
            "minimal_admissible_at_T3": [[1, 2]],
            "direct_audit_last_order": m1 + 1,
            "zero_offset_ratio_checks": ratio_checks,
        })
    strict = [row for row in rows if row["old_bound_strictly_excessive"]]
    require(len(strict) == 5 and max(row["old_minus_optimal_gap"] for row in rows) == 4,
            rows)
    return {
        "model_rows": rows, "model_count": len(rows),
        "strict_old_bound_counterexample_count": len(strict),
        "direct_rank_order_checks": orders_total,
        "direct_rank_value_checks": values_total,
        "direct_attainer_checks": attainers_total,
        "arbitrary_real_q_family_proved": True,
        "epsilon_interval": "0<epsilon<min(1/(q+1),q^2-q), with epsilon small enough that M_1>M_2",
        "delay_condition": "It suffices that epsilon<=(q-1)/(q^b-1), where b=M_2^sharp",
        "old_tail_start_equals_M1": True,
        "optimal_certified_horizon_equals_purity_plus_one": True,
        "integer_q_audited_purity_equals_two": True,
        "integer_q_audited_optimal_horizon_equals_three": True,
        "old_minus_new_gap_unbounded_as_epsilon_tends_to_zero": True,
        "old_classification_theorem_remains_sufficient": True,
        "integer_q_rational_audit_only": True,
        "finite_windows_replace_all_order_proof": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    return {
        "abstract_anchor_horizon": abstract_audit(),
        "gaussian_counterexamples": gaussian_audit(),
        "scope": {
            "abstract_finite_universe": "arbitrary",
            "terminal_purity_certificate": "fixed but arbitrary",
            "optimal_horizon_range": "integer T>=B_1; B_1 or B_1+1 exactly",
            "pre_purity_horizons_classified_in_general": False,
            "round038_tail_start_sufficiency_preserved": True,
            "round038_tail_start_numerically_optimal_in_general": False,
            "round038_tail_start_optimality_within_pure_certificate_classified": True,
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
    require(payload["schema"] == "typeb.branch01.anchor-tail-cutoff.witness.v1",
            "schema")
    require(payload["round"] == 43
            and payload["claim_ids"] == ["B01-T127", "B01-T128"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "independent witness replay")
    return {
        "status": "verified", "round": 43, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "abstract_system_count": payload["result"]["abstract_anchor_horizon"]["system_count"],
        "gaussian_model_count": payload["result"]["gaussian_counterexamples"]["model_count"],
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
            "schema": "typeb.branch01.anchor-tail-cutoff.independent-audit.v1",
            "round": 43, "result": build_audit(),
        }, ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
