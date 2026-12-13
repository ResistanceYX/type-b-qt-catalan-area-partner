"""Branch 01 round 044: essential edges and exact temporal cutoffs.

The proof-derived construction normalizes explicitly supplied timed constraint
edges, takes their inclusion-minimal global basis, and computes first-appearance
times.  A premature cutoff has an explicit maximal failure U\\C.  Subset
searches, transversal comparisons, and original Gaussian ranks are only finite
target audits.  No saved target, witness fitting, solver, or coefficient search
constructs a horizon.  Mathematical q is real q>1; executable q is an integer.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from . import branch01_anchor_tail_cutoff as anchor
from . import branch01_finite_dual_certificate as dual
from . import branch01_gaussian_terminal_anchor as gaussian

Family = tuple[tuple[int, ...], ...]
TimedEdge = tuple[int, tuple[int, ...]]
require = dual.require
VerificationError = dual.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-essential-edge-horizon.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "4206efe30163c298934b46bb1a25bb9c75ffc299f90ee0baefc7584a6d55dd59"
)
GAUSSIAN_SPECS = anchor.GAUSSIAN_SPECS


def normalize_timed_edges(universe: tuple[int, ...],
                          timed_edges: tuple[TimedEdge, ...]) -> tuple[TimedEdge, ...]:
    """Validate a finite nonempty terminal-certified temporal presentation."""
    require(universe and tuple(sorted(set(universe))) == universe, universe)
    allowed = set(universe)
    normalized = set()
    has_terminal = False
    for order, edge in timed_edges:
        require(type(order) is int and order >= 0, (order, edge))
        canonical = tuple(sorted(set(edge)))
        require(canonical and set(canonical) <= allowed, (order, edge, universe))
        has_terminal = has_terminal or order == 0
        normalized.add((order, canonical))
    require(has_terminal, "a nonempty terminal constraint at order zero is required")
    return tuple(sorted(normalized))


def essential_edge_data(universe: tuple[int, ...],
                        timed_edges: tuple[TimedEdge, ...]) -> tuple[
                            Family, dict[tuple[int, ...], int], tuple[TimedEdge, ...]]:
    """B01-T129: global inclusion-minimal constraints and their first times."""
    normalized = normalize_timed_edges(universe, timed_edges)
    essential = dual.canonical_upward_basis(tuple(edge for _, edge in normalized))
    first = {edge: min(order for order, current in normalized if current == edge)
             for edge in essential}
    # No global constraint can be a proper subset of an essential edge.
    for edge in essential:
        require(all(current == edge or not set(current) < set(edge)
                    for _, current in normalized), (edge, normalized))
    return essential, first, normalized


def essential_edge_horizon(universe: tuple[int, ...],
                           timed_edges: tuple[TimedEdge, ...]) -> int:
    """Least positive T whose prefix has exactly the global hitting families."""
    _, first, _ = essential_edge_data(universe, timed_edges)
    return 1 + max(first.values())


def horizon_is_exact(universe: tuple[int, ...], timed_edges: tuple[TimedEdge, ...],
                     horizon: int) -> bool:
    require(type(horizon) is int and horizon >= 1, horizon)
    _, first, _ = essential_edge_data(universe, timed_edges)
    return all(value < horizon for value in first.values())


def maximal_failure_certificate(universe: tuple[int, ...],
                                timed_edges: tuple[TimedEdge, ...],
                                horizon: int) -> dict:
    """Return U\\C for a latest missing essential C; no subset search is used."""
    require(type(horizon) is int and horizon >= 1, horizon)
    essential, first, normalized = essential_edge_data(universe, timed_edges)
    missing = [edge for edge in essential if first[edge] >= horizon]
    require(missing, (horizon, "the horizon is already exact"))
    edge = max(missing, key=lambda current: (first[current], current))
    failure = tuple(vertex for vertex in universe if vertex not in edge)
    early = tuple(current for order, current in normalized if order < horizon)
    require(dual.hits_every_edge(failure, early),
            (universe, horizon, edge, failure, early))
    require(not dual.hits_every_edge(
        failure, tuple(current for _, current in normalized)),
        (universe, horizon, edge, failure, "global failure"))
    return {
        "horizon": horizon, "missing_essential_edge": list(edge),
        "first_occurrence": first[edge],
        "maximal_early_admissible_nonrepresenting_family": list(failure),
        "proper_superset_cannot_replace_essential_edge": True,
    }


def direct_hitting_families_audit(universe: tuple[int, ...],
                                  edges: Family) -> tuple[Family, Family]:
    """Finite target audit: all hitting sets and global strict-subset minimality."""
    hitting, minimal = dual.minimal_transversals_global_audit(universe, edges)
    return hitting, minimal


def prefix_edges_audit(timed_edges: tuple[TimedEdge, ...], horizon: int) -> Family:
    """Finite target selection of constraints with order strictly below T."""
    return tuple(edge for order, edge in timed_edges if order < horizon)


def small_timed_hypergraphs_audit() -> dict:
    """Exhaust 500 finite timed systems; the theorem allows any finite U."""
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
        nonempty = dual.mask_subsets(universe)[1:]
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
                    essential, first, normalized = essential_edge_data(universe, timed)
                    optimum = essential_edge_horizon(universe, timed)
                    require(optimum in (1, 2, 3), (universe, timed, optimum))
                    global_edges = tuple(edge for _, edge in normalized)
                    global_hitting, global_minimal = direct_hitting_families_audit(
                        universe, global_edges)
                    # The essential constraints are dual to the minimal representing basis.
                    _, dual_essential = dual.minimal_transversals_global_audit(
                        universe, global_minimal)
                    require(dual_essential == essential,
                            (universe, timed, global_minimal, essential, dual_essential))
                    totals["essential_transversal_involution_checks"] += 1
                    for horizon in range(1, 6):
                        early_edges = prefix_edges_audit(normalized, horizon)
                        early_hitting, early_minimal = direct_hitting_families_audit(
                            universe, early_edges)
                        exact = horizon_is_exact(universe, timed, horizon)
                        require((early_hitting == global_hitting) == exact,
                                (universe, timed, horizon, "hitting-family equality"))
                        require((early_minimal == global_minimal) == exact,
                                (universe, timed, horizon, "minimal-transversal equality"))
                        require(exact == (horizon >= optimum),
                                (universe, timed, horizon, optimum))
                        totals["horizon_checks"] += 1
                        totals["exact_horizon_checks" if exact else
                               "premature_horizon_checks"] += 1
                        totals["candidate_membership_checks"] += len(dual.mask_subsets(universe))
                        if not exact:
                            certificate = maximal_failure_certificate(
                                universe, timed, horizon)
                            failure = tuple(certificate[
                                "maximal_early_admissible_nonrepresenting_family"])
                            require(failure in early_hitting and failure not in global_hitting,
                                    (universe, timed, horizon, certificate))
                            witnesses = [family for family in early_minimal
                                         if set(family) <= set(failure)]
                            require(witnesses, (universe, timed, horizon, failure))
                            premature = min(witnesses, key=lambda family: (len(family), family))
                            require(premature not in global_hitting,
                                    (universe, timed, horizon, premature))
                            totals["maximal_failure_certificate_checks"] += 1
                            totals["premature_minimal_witness_checks"] += 1
                    totals["system_count"] += 1
                    totals[f"optimal_horizon_{('one', 'two', 'three')[optimum - 1]}_count"] += 1
                    key = (universe, terminal, first_edge, second_edge)
                    if key == ((1, 2), (1, 2), (1,), (2,)):
                        premature = maximal_failure_certificate(universe, timed, 2)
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
    require(totals["system_count"] == 500 and len(examples) == 2, (totals, examples))
    return {
        **totals, "universe_sizes": [1, 2, 3],
        "positive_order_presentations": "orders 1 and 2 are arbitrary; order 3 repeats order 2",
        "audited_horizons": [1, 2, 3, 4, 5], "examples": examples,
        "finite_audits_replace_arbitrary_finite_universe_proof": False,
        "violation_count": 0,
    }


def gaussian_essential_horizons_audit() -> dict:
    """Finite original-rank replay plus symbolic arbitrary-real-q separation."""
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
        certificate = anchor.two_type_certificate(q, epsilon)
        a1, a2 = certificate["a1"], certificate["a2"]
        m1 = certificate["exact_onsets"][1]
        purity = certificate["purity_start"]
        timed = [(0, (1, 2))]
        for order in range(1, m1 + 2):
            full = anchor.direct_gaussian_rank(q, order, a1, a2)
            active = (1,) if order == 1 else (1, 2)
            fixed = {d: gaussian.base.fixed_type_rank(
                a1 if d == 1 else a2, q, order, d) for d in active}
            attainers = tuple(d for d in active if fixed[d] == full)
            if full > order:
                require(attainers, (q, epsilon, order, full))
                timed.append((order, attainers))
            totals["direct_rank_order_checks"] += 1
            totals["direct_attainer_checks"] += 1
            totals["direct_rank_value_checks"] += 1 + len(fixed)
        essential, first, normalized = essential_edge_data((1, 2), tuple(timed))
        optimum = essential_edge_horizon((1, 2), tuple(timed))
        require(essential == ((1,), (2,)) and first == {(1,): 1, (2,): purity},
                (q, epsilon, essential, first))
        require(optimum == purity + 1, (q, epsilon, optimum, purity))
        _, global_minimal = direct_hitting_families_audit(
            (1, 2), tuple(edge for _, edge in normalized))
        require(global_minimal == ((1, 2),), (q, epsilon, global_minimal))
        for horizon in range(1, m1 + 3):
            _, current = direct_hitting_families_audit(
                (1, 2), prefix_edges_audit(normalized, horizon))
            require((current == global_minimal) == (horizon >= optimum),
                    (q, epsilon, horizon, current, global_minimal, optimum))
            totals["horizon_checks"] += 1
            totals["premature_horizon_checks"] += horizon < optimum
        failure = maximal_failure_certificate((1, 2), tuple(timed), purity)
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
        certificate = gaussian.model_certificate(q, model)
        require(certificate["terminal_purity_start"] == 2
                and certificate["unified_universe"] == [1, 2]
                and certificate["unified_tail_start"] == 2,
                (q, certificate))
        timed = [(0, (1, 2))]
        for order in range(1, 9):
            coefficients = gaussian.active_coefficients(q, order, model)
            full = gaussian.base.subset_family_rank(coefficients, q, order)
            fixed = {d: gaussian.base.fixed_type_rank(value, q, order, d)
                     for d, value in coefficients.items()}
            require(full == 2 * order - 1, (q, order, full))
            trace = tuple(d for d in (1, 2) if fixed.get(d) == full)
            if full > order:
                require(trace == (1, 2), (q, order, trace, fixed, full))
                timed.append((order, trace))
            for selected in (1, 2):
                selected_coefficients = ({selected: coefficients[selected]}
                                         if selected in coefficients else {})
                selected_rank = gaussian.base.subset_family_rank(
                    selected_coefficients, q, order)
                require(selected_rank == full, (q, order, selected, selected_rank, full))
                totals["singleton_representation_rank_checks"] += 1
            totals["direct_rank_order_checks"] += 1
            totals["direct_attainer_checks"] += 1
            totals["direct_rank_value_checks"] += 1 + len(fixed)
        essential, first, normalized = essential_edge_data((1, 2), tuple(timed))
        optimum = essential_edge_horizon((1, 2), tuple(timed))
        require(essential == ((1, 2),) and first == {(1, 2): 0} and optimum == 1,
                (q, essential, first, optimum))
        _, global_minimal = direct_hitting_families_audit(
            (1, 2), tuple(edge for _, edge in normalized))
        require(global_minimal == ((1,), (2,)), (q, global_minimal))
        for horizon in range(1, 10):
            _, current = direct_hitting_families_audit(
                (1, 2), prefix_edges_audit(normalized, horizon))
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

    # Arbitrary real q>1 proof: in infinite_tied_terminal, both {1} and {2}
    # represent every order, so every nonbaseline trace contains both vertices.
    # Its terminal edge {1,2} at order zero is therefore the only essential edge.
    symbolic_infinite = ((0, (1, 2)), (2, (1, 2)))
    symbolic_two_type = ((0, (1, 2)), (1, (1,)), (2, (2,)))
    require(essential_edge_horizon((1, 2), symbolic_infinite) == 1,
            "symbolic infinite-tied horizon")
    require(essential_edge_horizon((1, 2), symbolic_two_type) == 3,
            "symbolic two-type horizon")
    require(anchor.optimal_pure_horizon(2, ((1,), (2,)), (1, 2)) == 2,
            "symbolic pure horizon")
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
        "abstract_temporal_hypergraphs": small_timed_hypergraphs_audit(),
        "gaussian_essential_horizons": gaussian_essential_horizons_audit(),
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


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.essential-edge-horizon.witness.v1",
        "round": 44, "claim_ids": ["B01-T129", "B01-T130"],
        "claims": [
            "On any finite nonempty universe with a nonempty order-zero terminal constraint and arbitrary nonempty timed constraints, let E be the inclusion-minimal global constraint basis and t_C the first occurrence of C in E. The prefix before a positive integer T has exactly the global hitting families, equivalently the same inclusion-minimal hitting sets, if and only if t_C<T for every C in E. The absolute optimal cutoff is 1+max_C t_C. If T is premature and C is missing, U\\C is early admissible but globally nonrepresenting, and every inclusion-minimal early admissible subfamily of it is an explicit premature witness. Earlier proper supersets cannot replace C.",
            "For arbitrary real q>1, the Gaussian infinite-tied terminal model has unified universe {1,2}, global minimal representing families {1} and {2}, and every nonbaseline trace contains both vertices. Its order-zero terminal edge {1,2} is the only essential constraint, so the absolute optimal cutoff is 1, strictly below the purity-certified optimum 2. In the round-043 two-type family, the essential edges {1} and {2} first occur at orders 1 and b=M_2^sharp, so the same formula gives b+1 and preserves the sharpness of the pure upper bound. Integer-q finite rank scans audit these symbolic claims only.",
        ],
        "main_module": "src/typeb/transport/branch01_essential_edge_horizon.py",
        "independent_verifier": "测试/只读分支01第044轮本质约束边最优截断验证.py",
        "theorem": "文档/分支01/定理/计时超图的本质约束基与绝对最优截断.md",
        "previous_round_witness": "见证/运输/branch01-anchor-tail-cutoff.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only explicit timed edges, inclusion normalization, first occurrences, and the complement of a missing essential edge construct the cutoff and failure certificate. Finite hitting-set searches, minimal-transversal comparisons, coefficient instances, and original Gaussian rank scans are separately named audits. No saved target, solver, or witness fitting is used.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.essential-edge-horizon.witness.v1",
            "schema")
    require(payload["round"] == 44
            and payload["claim_ids"] == ["B01-T129", "B01-T130"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 44, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "abstract_system_count": payload["result"]["abstract_temporal_hypergraphs"]["system_count"],
        "gaussian_model_count": payload["result"]["gaussian_essential_horizons"]["model_count"],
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
