"""Branch 01 round 043: optimal certified tail cutoffs from anchor edges.

The proof-derived construction is a binary redundancy test on any generating
set of the early admissible upset.  Subset enumeration, finite-system searches,
exact-onset scans, and original Gaussian rank evaluations are target audits.
No saved target, witness fitting, solver, or coefficient search constructs a
horizon.  Mathematical q is real q>1; executable Gaussian audits use integer q.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path

from . import branch01_finite_dual_certificate as dual
from . import branch01_gaussian_limit_offset as offsets
from . import branch01_gaussian_offset_onset as onsets
from . import branch01_gaussian_second_model as gaussian

Family = tuple[tuple[int, ...], ...]
require = dual.require
VerificationError = dual.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-anchor-tail-cutoff.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "80d5ae5bd3843eed3432ad0ab25f7d21cef34f7d49666338ef3673e5247370a3"
)
GAUSSIAN_SPECS = (
    (2, Fraction(1, 4)),
    (2, Fraction(1, 8)),
    (2, Fraction(1, 16)),
    (2, Fraction(1, 64)),
    (3, Fraction(1, 100)),
    (3, Fraction(1, 1000)),
)


def anchor_is_forced(generators: Family, anchor: tuple[int, ...]) -> bool:
    """B01-T127: every early admissible family meets A iff every generator does."""
    require(generators and anchor, (generators, anchor, "nonempty pure inputs"))
    target = set(anchor)
    return all(not set(edge).isdisjoint(target) for edge in generators)


def optimal_pure_horizon(purity_start: int, generators: Family,
                         anchor: tuple[int, ...]) -> int:
    """Least horizon in the purity-certified range T>=b; b+1 always suffices."""
    require(type(purity_start) is int and purity_start >= 1, purity_start)
    return purity_start if anchor_is_forced(generators, anchor) else purity_start + 1


def old_terminal_onset_horizon(purity_start: int,
                               effective_onsets: dict[int, int]) -> int:
    """The old max-of-all-terminal-onsets bound, using effective onsets max(d,M_d)."""
    require(type(purity_start) is int and purity_start >= 1 and effective_onsets,
            (purity_start, effective_onsets))
    require(all(type(value) is int and value >= 1
                for value in effective_onsets.values()), effective_onsets)
    return max([purity_start, *effective_onsets.values()])


def two_type_certificate(q: int, epsilon: Fraction) -> dict:
    """B01-T128: proof-derived certificate for A_1=q+epsilon, A_2=q^6."""
    require(type(q) is int and q >= 2 and type(epsilon) is Fraction,
            (q, epsilon))
    upper = min(Fraction(1, q + 1), Fraction(q * q - q))
    require(Fraction(0) < epsilon < upper, (q, epsilon, upper))
    a1 = Fraction(q) + epsilon
    a2 = Fraction(q ** 6)
    offset1 = offsets.eventual_offset_data(q, 1, a1)
    offset2 = offsets.eventual_offset_data(q, 2, a2)
    require(offset1["eventual_offset"] == offset2["eventual_offset"] == 1,
            (q, epsilon, offset1, offset2))
    require(not offset1["critical"] and offset2["critical"],
            (q, epsilon, offset1, offset2))
    m1 = onsets.fixed_onset_data(q, 1, a1)["exact_onset"]
    m2 = onsets.fixed_onset_data(q, 2, a2)["exact_onset"]
    purity = m2
    require(m1 > purity and purity >= 2, (q, epsilon, m1, m2))
    effective = {1: max(1, m1), 2: max(2, m2)}
    old = old_terminal_onset_horizon(purity, effective)
    old_universe = max(purity, m2, m1)
    early_generators = ((1,),)
    anchor = (2,)
    optimal = optimal_pure_horizon(purity, early_generators, anchor)
    require((old_universe, old, optimal) == (m1, m1, purity + 1),
            (q, epsilon, old_universe, old, optimal))
    return {
        "q": q, "epsilon": epsilon, "a1": a1, "a2": a2,
        "offset": 1, "affine_onset": purity, "purity_start": purity,
        "terminal_types": (1, 2), "exact_onsets": {1: m1, 2: m2},
        "effective_onsets": effective, "old_universe_cutoff": old_universe,
        "old_tail_start": old, "early_generators": early_generators,
        "anchor": anchor, "optimal_horizon": optimal,
        "canonical_global_basis": ((1, 2),),
    }


def admissible_audit(candidate: tuple[int, ...], terminal: frozenset[int],
                     edges: Family) -> bool:
    chosen = set(candidate)
    return bool(chosen & terminal) and all(chosen & set(edge) for edge in edges)


def minimal_admissible_audit(universe: tuple[int, ...],
                             terminal_types: tuple[int, ...],
                             edges: Family) -> Family:
    """Finite target audit by subset enumeration and global strict-subset tests."""
    terminal = frozenset(terminal_types)
    candidates = [candidate for candidate in dual.mask_subsets(universe)
                  if admissible_audit(candidate, terminal, edges)]
    return tuple(candidate for candidate in candidates
                 if not any(set(other) < set(candidate) for other in candidates))


def abstract_edges_audit(terminal: tuple[int, ...], early_edge: tuple[int, ...],
                         effective: dict[int, int], last: int) -> dict[int, Family]:
    """Finite target audit of a terminal-pure sequence with purity start two."""
    edges: dict[int, Family] = {1: (early_edge,) if early_edge else ()}
    for order in range(2, last + 1):
        edge = tuple(c for c in terminal if effective[c] <= order)
        edges[order] = (edge,) if edge else ()
    return edges


def small_terminal_systems_audit() -> dict:
    """Exhaustive finite audit only; the theorem itself has arbitrary finite U."""
    totals = {
        "system_count": 0,
        "horizon_at_purity_count": 0,
        "horizon_after_purity_count": 0,
        "old_bound_strictly_excessive_count": 0,
        "old_bound_tight_count": 0,
        "candidate_minimality_checks": 0,
        "global_minimality_checks": 0,
        "direct_exact_horizon_checks": 0,
        "old_bound_sufficiency_checks": 0,
    }
    examples = {}
    for size in range(1, 4):
        universe = tuple(range(1, size + 1))
        for terminal in dual.mask_subsets(universe):
            if not terminal:
                continue
            choices = [tuple(range(max(2, c), 5)) for c in terminal]
            for values in itertools.product(*choices):
                effective = dict(zip(terminal, values))
                anchor = tuple(c for c in terminal if effective[c] <= 2)
                if not anchor:
                    continue
                for early_edge in dual.mask_subsets(universe):
                    old = old_terminal_onset_horizon(2, effective)
                    all_edges = abstract_edges_audit(terminal, early_edge,
                                                     effective, old)
                    global_basis = minimal_admissible_audit(
                        universe, terminal,
                        tuple(edge for order in sorted(all_edges)
                              for edge in all_edges[order]))
                    early_edges = (early_edge,) if early_edge else ()
                    early_basis = minimal_admissible_audit(universe, terminal,
                                                           early_edges)
                    predicted = optimal_pure_horizon(2, early_basis, anchor)
                    direct_horizons = []
                    for horizon in (2, 3):
                        constraints = tuple(edge for order in range(1, horizon)
                                            for edge in all_edges[order])
                        current = minimal_admissible_audit(universe, terminal,
                                                           constraints)
                        totals["candidate_minimality_checks"] += len(current)
                        if current == global_basis:
                            direct_horizons.append(horizon)
                    require(direct_horizons == ([2, 3] if predicted == 2 else [3]),
                            (universe, terminal, effective, early_edge,
                             early_basis, anchor, global_basis, direct_horizons,
                             predicted))
                    old_constraints = tuple(edge for order in range(1, old)
                                            for edge in all_edges[order])
                    old_basis = minimal_admissible_audit(universe, terminal,
                                                         old_constraints)
                    require(old_basis == global_basis,
                            (universe, terminal, effective, early_edge,
                             old, old_basis, global_basis, "old sufficiency"))
                    totals["system_count"] += 1
                    totals["horizon_at_purity_count" if predicted == 2 else
                           "horizon_after_purity_count"] += 1
                    totals["old_bound_strictly_excessive_count" if old > predicted else
                           "old_bound_tight_count"] += 1
                    totals["global_minimality_checks"] += len(global_basis)
                    totals["direct_exact_horizon_checks"] += 2
                    totals["old_bound_sufficiency_checks"] += 1
                    key = (universe, terminal, tuple(sorted(effective.items())),
                           early_edge)
                    if key == ((1, 2), (1, 2), ((1, 2), (2, 4)), (1,)):
                        examples["anchor_forced_at_purity"] = {
                            "early_generators": [list(edge) for edge in early_basis],
                            "anchor": list(anchor), "global_basis": [list(edge) for edge in global_basis],
                            "old_tail_start": old, "optimal_horizon": predicted,
                        }
                    if key == ((1, 2), (1, 2), ((1, 2), (2, 3)), ()):
                        examples["old_bound_tight_after_purity"] = {
                            "early_generators": [list(edge) for edge in early_basis],
                            "anchor": list(anchor), "global_basis": [list(edge) for edge in global_basis],
                            "old_tail_start": old, "optimal_horizon": predicted,
                        }
    require(len(examples) == 2, examples)
    require(totals == {
        "system_count": 198,
        "horizon_at_purity_count": 64,
        "horizon_after_purity_count": 134,
        "old_bound_strictly_excessive_count": 107,
        "old_bound_tight_count": 91,
        "candidate_minimality_checks": 570,
        "global_minimality_checks": 236,
        "direct_exact_horizon_checks": 396,
        "old_bound_sufficiency_checks": 198,
    }, totals)
    return {**totals, "purity_start": 2, "universe_sizes": [1, 2, 3],
            "effective_onset_range": [2, 3, 4], "examples": examples,
            "pre_purity_horizons_classified": False, "violation_count": 0}


def direct_gaussian_rank(q: int, m: int, a1: Fraction, a2: Fraction,
                         selected: tuple[int, ...] | None = None) -> int:
    """Finite target audit of original ranks; never used to construct a horizon."""
    types = (1, 2) if selected is None else selected
    coefficients = {d: a1 if d == 1 else a2 for d in types if d <= m}
    return gaussian.subset_family_rank(coefficients, q, m)


def gaussian_counterexample_audit() -> dict:
    rows = []
    total_orders = total_rank_values = total_attainers = 0
    for q, epsilon in GAUSSIAN_SPECS:
        certificate = two_type_certificate(q, epsilon)
        a1, a2 = certificate["a1"], certificate["a2"]
        m1 = certificate["exact_onsets"][1]
        purity = certificate["purity_start"]
        require(purity == 2, (q, epsilon, purity, "audited integer models"))
        surviving = {candidate: True for candidate in ((), (1,), (2,), (1, 2))}
        ratio_checks = 0
        for order in range(1, m1 + 2):
            full = direct_gaussian_rank(q, order, a1, a2)
            expected = (2 if order == 1 else
                        2 * order if order < purity else 2 * order + 1)
            require(full == expected, (q, epsilon, order, full, expected))
            active = (1,) if order == 1 else (1, 2)
            fixed = {d: gaussian.fixed_type_rank(a1 if d == 1 else a2,
                                                 q, order, d) for d in active}
            attainers = tuple(d for d in active if fixed[d] == full)
            if order < purity:
                require(1 in attainers and fixed[1] == full,
                        (q, epsilon, order, attainers, fixed, "early type one"))
            else:
                expected_attainers = (1, 2) if order >= m1 else (2,)
                require(attainers == expected_attainers,
                        (q, epsilon, order, attainers, expected_attainers))
            if order >= 2:
                if order < purity:
                    require(fixed[2] <= 2 * order,
                            (q, epsilon, order, fixed[2], "type two before onset"))
                else:
                    require(fixed[2] == 2 * order + 1,
                            (q, epsilon, order, fixed[2], "terminal tail"))
                zero_ratio = gaussian.gaussian_ratio(q, order, 1, 2 * order)
                expected_zero = Fraction(q ** (order + 1) - 1,
                                         q ** order - 1)
                require(zero_ratio == expected_zero,
                        (q, epsilon, order, zero_ratio, expected_zero))
                if order < m1:
                    require(a1 <= zero_ratio and fixed[1] == 2 * order,
                            (q, epsilon, order, a1, zero_ratio, fixed[1]))
                else:
                    require(a1 > zero_ratio and fixed[1] == 2 * order + 1,
                            (q, epsilon, order, a1, zero_ratio, fixed[1]))
                ratio_checks += 1
            for candidate in surviving:
                rank = direct_gaussian_rank(q, order, a1, a2, candidate)
                surviving[candidate] = surviving[candidate] and rank == full
                total_rank_values += 1
            total_rank_values += 1 + len(fixed)
            total_attainers += 1
            total_orders += 1
        global_basis = tuple(candidate for candidate, represents in surviving.items()
                             if represents)
        require(global_basis == ((1, 2),), (q, epsilon, surviving))
        terminal = (1, 2)
        at_one = minimal_admissible_audit((1, 2), terminal, ())
        at_two = minimal_admissible_audit((1, 2), terminal, ((1,),))
        at_three = minimal_admissible_audit((1, 2), terminal, ((1,), (2,)))
        at_old = minimal_admissible_audit((1, 2), terminal, ((1,), (2,)))
        require(at_one == ((1,), (2,)), (q, epsilon, at_one))
        require(at_two == ((1,),), (q, epsilon, at_two))
        require(at_three == at_old == ((1, 2),),
                (q, epsilon, at_three, at_old))
        rows.append({
            "q": q, "epsilon": str(epsilon), "A1": str(a1), "A2": str(a2),
            "eventual_offsets": {"1": 1, "2": 1},
            "full_rank_rule": "R(1)=2; R(m)=2m+1 for every m>=2",
            "affine_onset": purity, "purity_start": purity,
            "exact_onsets": {"1": m1, "2": purity},
            "attainer_rule": "T(1)={1}; T(m)={2} for 2<=m<M_1; T(m)={1,2} for m>=M_1",
            "old_universe_cutoff": certificate["old_universe_cutoff"],
            "old_tail_start": certificate["old_tail_start"],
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
    strict_rows = [row for row in rows if row["old_bound_strictly_excessive"]]
    require(strict_rows and any(not row["old_bound_strictly_excessive"] for row in rows),
            "both tight and strict rows are required")
    require(max(row["old_minus_optimal_gap"] for row in rows) >= 4,
            "large finite gap audit")
    return {
        "model_rows": rows, "model_count": len(rows),
        "strict_old_bound_counterexample_count": len(strict_rows),
        "direct_rank_order_checks": total_orders,
        "direct_rank_value_checks": total_rank_values,
        "direct_attainer_checks": total_attainers,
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
    abstract = small_terminal_systems_audit()
    gaussian_rows = gaussian_counterexample_audit()
    return {
        "abstract_anchor_horizon": abstract,
        "gaussian_counterexamples": gaussian_rows,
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


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.anchor-tail-cutoff.witness.v1",
        "round": 43, "claim_ids": ["B01-T127", "B01-T128"],
        "claims": [
            "For any finite certified universe with terminal purity at b and a nonempty anchor A_b, b+1 always gives the same minimal admissible transversals as the global minimal representing families. Horizon b works exactly when every early admissible transversal meets A_b, equivalently when every edge of any generating set of the early admissible upset meets A_b. Thus the least purity-certified horizon is b or b+1; the old maximum of all terminal effective onsets is sufficient but need not be numerically optimal.",
            "For arbitrary real q>1, let b=M_2^sharp for A_2=q^6 and choose 0<epsilon<min(1/(q+1),q^2-q) small enough that A_1=q+epsilon has M_1^sharp>b. The Gaussian two-type family has R(1)=2, R(m)=2m for 2<=m<b, and R(m)=2m+1 for m>=b, unique global minimal representing family {1,2}, and exact optimal horizon b+1. The old round-038 T_* equals M_1^sharp, so it can strictly exceed b+1 and the excess is unbounded as epsilon tends to zero; its old sufficient classification theorem remains valid. Integer-q audits have b=2 and horizon 3.",
        ],
        "main_module": "src/typeb/transport/branch01_anchor_tail_cutoff.py",
        "independent_verifier": "测试/只读分支01第043轮锚定封尾最优截断验证.py",
        "theorem": "文档/分支01/定理/终端纯化超图的最优封尾截断与旧界反例.md",
        "previous_round_witness": "见证/运输/branch01-trace-bottleneck.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only generator-anchor incidence and proof-derived onset formulas construct horizons. Finite systems, transversals, exact-onset replay, coefficient instances, and original rank scans are separately named audits. No saved target, solver, or witness fitting is used.",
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
    require(payload["schema"] == "typeb.branch01.anchor-tail-cutoff.witness.v1",
            "schema")
    require(payload["round"] == 43
            and payload["claim_ids"] == ["B01-T127", "B01-T128"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 43, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "abstract_system_count": payload["result"]["abstract_anchor_horizon"]["system_count"],
        "gaussian_model_count": payload["result"]["gaussian_counterexamples"]["model_count"],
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
