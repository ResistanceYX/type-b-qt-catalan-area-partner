"""Independent standard-library replay for branch 01 round 045.

Ordinary audit reads no repository file and imports no project module.  It uses
size-ordered combinations and one-element deletion for transversal minimality.
Only --verify reads the unique witness.  Infinite examples remain symbolic.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-layered-finite-edge-horizon.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "f7143b04623cc3ced66c8e56b142566354c94050b3c41f4678810b84b8e0a3af"
)


class VerificationError(AssertionError):
    pass


def require(condition: bool, detail: object) -> None:
    if not condition:
        raise VerificationError(detail)


def subsets(universe):
    """Size-ordered combinations, independent of the main mask enumeration."""
    return tuple(candidate for size in range(len(universe) + 1)
                 for candidate in itertools.combinations(universe, size))


def hits(candidate, edges):
    chosen = frozenset(candidate)
    return all(not chosen.isdisjoint(edge) for edge in edges)


def hitting_and_minimal(universe, edges):
    hitting = tuple(candidate for candidate in subsets(universe)
                    if hits(candidate, edges))
    # One-element deletion is equivalent to inclusion-minimality for hitting sets.
    minimal = tuple(candidate for candidate in hitting
                    if all(not hits(candidate[:index] + candidate[index + 1:], edges)
                           for index in range(len(candidate))))
    return hitting, tuple(sorted(minimal, key=lambda edge: (len(edge), edge)))


def normalize(universe, timed_layers):
    require(universe and tuple(sorted(set(universe))) == universe, universe)
    allowed = frozenset(universe)
    normalized = set()
    for order, layer in timed_layers:
        require(type(order) is int and order >= 0, (order, layer))
        for edge in layer:
            canonical = tuple(sorted(set(edge)))
            require(canonical and frozenset(canonical) <= allowed,
                    (order, edge, universe))
            normalized.add((order, canonical))
    return tuple(sorted(normalized))


def essential_data(universe, timed_layers):
    normalized = normalize(universe, timed_layers)
    distinct = tuple(sorted(set(edge for _, edge in normalized),
                            key=lambda edge: (len(edge), edge)))
    essential = tuple(edge for edge in distinct
                      if all(not frozenset(other) < frozenset(edge)
                             for other in distinct))
    first = {edge: min(order for order, current in normalized if current == edge)
             for edge in essential}
    require((not normalized or bool(essential)) and all(edge for edge in essential),
            normalized)
    return essential, first, normalized


def optimal_horizon(universe, timed_layers):
    _, first, _ = essential_data(universe, timed_layers)
    return 1 + max(first.values(), default=0)


def exact(universe, timed_layers, horizon):
    require(type(horizon) is int and horizon >= 1, horizon)
    _, first, _ = essential_data(universe, timed_layers)
    return all(value < horizon for value in first.values())


def kernel(universe, timed_layers):
    essential, _, _ = essential_data(universe, timed_layers)
    return tuple(sorted({vertex for edge in essential for vertex in edge}))


def prefix(normalized, horizon):
    return tuple(edge for order, edge in normalized if order < horizon)


def failure_certificate(universe, timed_layers, horizon):
    normalized = normalize(universe, timed_layers)
    essential, first, _ = essential_data(universe, timed_layers)
    missing = [edge for edge in essential if first[edge] >= horizon]
    require(missing, (horizon, "already exact"))
    edge = max(missing, key=lambda current: (first[current], current))
    failure = tuple(vertex for vertex in universe if vertex not in edge)
    early = prefix(normalized, horizon)
    require(hits(failure, early), (horizon, edge, failure, early))
    require(not hits(failure, tuple(current for _, current in normalized)),
            (horizon, edge, failure, "global"))
    return {
        "horizon": horizon, "missing_essential_edge": list(edge),
        "first_occurrence": first[edge],
        "maximal_early_admissible_nonrepresenting_family": list(failure),
        "proper_superset_cannot_replace_essential_edge": True,
    }


def layer_families(universe):
    """Combinations of edges, rather than the main bit-mask layer enumeration."""
    edges = subsets(universe)[1:]
    return tuple(layer for size in range(len(edges) + 1)
                 for layer in itertools.combinations(edges, size))


def finite_layered_audit():
    totals = {
        "presentation_count": 0,
        "empty_global_presentation_count": 0,
        "optimal_horizon_one_count": 0,
        "optimal_horizon_two_count": 0,
        "optimal_horizon_three_count": 0,
        "horizon_checks": 0,
        "exact_horizon_checks": 0,
        "premature_horizon_checks": 0,
        "candidate_membership_checks": 0,
        "maximal_failure_certificate_checks": 0,
        "premature_minimal_witness_checks": 0,
        "kernel_membership_checks": 0,
        "finite_layer_equivalence_checks": 0,
    }
    examples = {}
    for size in (1, 2):
        universe = tuple(range(1, size + 1))
        layers = layer_families(universe)
        candidates = subsets(universe)
        for zeroth_layer in layers:
            for first_layer in layers:
                for second_layer in layers:
                    raw = ((0, zeroth_layer), (1, first_layer), (2, second_layer))
                    essential, first, normalized = essential_data(universe, raw)
                    optimum = optimal_horizon(universe, raw)
                    current_kernel = kernel(universe, raw)
                    totals["empty_global_presentation_count"] += not normalized
                    global_edges = tuple(edge for _, edge in normalized)
                    global_hitting, global_minimal = hitting_and_minimal(
                        universe, global_edges)
                    for candidate in candidates:
                        restricted = tuple(vertex for vertex in candidate
                                           if vertex in current_kernel)
                        require(hits(candidate, global_edges) == hits(restricted, essential),
                                (universe, raw, candidate, current_kernel))
                        totals["kernel_membership_checks"] += 1
                    require(len(current_kernel) <= size and optimum in (1, 2, 3),
                            (universe, raw, current_kernel, optimum))
                    totals["finite_layer_equivalence_checks"] += 1
                    for horizon in range(1, 6):
                        early_hitting, early_minimal = hitting_and_minimal(
                            universe, prefix(normalized, horizon))
                        is_exact = exact(universe, raw, horizon)
                        require((early_hitting == global_hitting) == is_exact,
                                (universe, raw, horizon, "all families"))
                        require((early_minimal == global_minimal) == is_exact,
                                (universe, raw, horizon, "minimal families"))
                        require(is_exact == (horizon >= optimum),
                                (universe, raw, horizon, optimum))
                        totals["horizon_checks"] += 1
                        totals["exact_horizon_checks" if is_exact else
                               "premature_horizon_checks"] += 1
                        totals["candidate_membership_checks"] += len(candidates)
                        if not is_exact:
                            certificate = failure_certificate(universe, raw, horizon)
                            failure = tuple(certificate[
                                "maximal_early_admissible_nonrepresenting_family"])
                            require(failure in early_hitting
                                    and failure not in global_hitting, certificate)
                            require(any(set(family) <= set(failure)
                                        and family not in global_hitting
                                        for family in early_minimal),
                                    (universe, raw, horizon, failure))
                            totals["maximal_failure_certificate_checks"] += 1
                            totals["premature_minimal_witness_checks"] += 1
                    totals["presentation_count"] += 1
                    totals[f"optimal_horizon_{('one', 'two', 'three')[optimum - 1]}_count"] += 1
                    key = (universe, zeroth_layer, first_layer, second_layer)
                    if key == ((1,), (), (), ()):
                        require(optimum == 1 and not essential and current_kernel == ()
                                and global_minimal == ((),),
                                (key, optimum, essential, current_kernel, global_minimal))
                        examples["empty_global_constraints"] = {
                            "universe": [1], "optimal_horizon": 1,
                            "essential_edges": [], "essential_kernel": [],
                            "global_minimal_basis": [[]],
                        }
                    if key == ((1, 2), ((1,), (1, 2)), ((2,),), ((1, 2),)):
                        failure = failure_certificate(universe, raw, 1)
                        require(failure["missing_essential_edge"] == [2]
                                and failure["maximal_early_admissible_nonrepresenting_family"]
                                == [1], failure)
                        examples["simultaneous_redundant_initial_layer"] = {
                            "universe": [1, 2],
                            "initial_layer": [[1], [1, 2]],
                            "essential_edges": [[1], [2]],
                            "first_occurrences": {"[1]": 0, "[2]": 1},
                            "optimal_horizon": optimum,
                            "essential_kernel": [1, 2],
                            "premature_witness_at_T1": failure,
                            "global_minimal_basis": [[1, 2]],
                        }
    require(totals["presentation_count"] == 520
            and totals["empty_global_presentation_count"] == 2
            and len(examples) == 2, (totals, examples))
    return {
        **totals, "universe_sizes": [1, 2],
        "presentation_scheme": "all layer families at orders 0,1,2, including all-empty input",
        "empty_layers_allowed": True,
        "audited_horizons": [1, 2, 3, 4, 5],
        "examples": examples,
        "finite_audits_replace_arbitrary_ground_set_proof": False,
        "violation_count": 0,
    }


def external_vertex_audit():
    universe = (1, 2, 3)
    timed = ((0, ((1,),)), (1, ((2,),)), (2, ()))
    essential, first, normalized = essential_data(universe, timed)
    current_kernel = kernel(universe, timed)
    require(essential == ((1,), (2,)) and first == {(1,): 0, (2,): 1}
            and current_kernel == (1, 2), (essential, first, current_kernel))
    global_hitting, global_minimal = hitting_and_minimal(
        universe, tuple(edge for _, edge in normalized))
    checks = 0
    for candidate in subsets(universe):
        restricted = tuple(vertex for vertex in candidate if vertex in current_kernel)
        require(hits(candidate, essential) == hits(restricted, essential), candidate)
        checks += 1
    require(global_hitting == ((1, 2), (1, 2, 3))
            and global_minimal == ((1, 2),), (global_hitting, global_minimal))
    return {
        "universe": [1, 2, 3], "essential_kernel": [1, 2],
        "outside_kernel_vertex": 3, "candidate_membership_checks": checks,
        "global_hitting_families": [list(edge) for edge in global_hitting],
        "global_minimal_basis": [[1, 2]],
        "outside_vertex_is_freely_addable": True,
        "all_minimal_transversals_contained_in_kernel": True,
    }


def infinite_audit():
    checked_horizons = (1, 2, 3, 5, 8)
    singleton_checks = 0
    for horizon in checked_horizons:
        missing = horizon
        require(set(range(horizon)).isdisjoint((missing,)),
                ("singleton early", horizon))
        require(missing == max(range(horizon + 1)),
                ("singleton global", horizon))
        singleton_checks += 1
    tail_checks = 0
    for horizon in checked_horizons:
        witness = horizon - 1
        require(witness == max(range(horizon)), ("tail early", horizon))
        require(witness not in set(range(horizon, horizon + 3)),
                ("tail global", horizon))
        tail_checks += 1
    return {
        "unbounded_singleton_finite_layers": {
            "universe": "N_0", "layer_at_order_m": "{{m}}",
            "every_edge_finite": True, "every_layer_finite": True,
            "essential_basis_finite": False, "essential_kernel_finite": False,
            "first_occurrence_supremum": "infinity",
            "finite_exact_horizon_exists": False,
            "checked_premature_horizons": list(checked_horizons),
            "symbolic_failure_checks": singleton_checks,
            "failure_certificate": "N_0\\{T} at each positive horizon T",
        },
        "infinite_initial_layer_of_finite_edges": {
            "universe": "N_0", "layer_at_order_zero": "{{n}: n in N_0}",
            "every_edge_finite": True, "every_layer_finite": False,
            "essential_basis_finite": False, "essential_kernel_finite": False,
            "first_occurrence_supremum": 0, "optimal_horizon": 1,
            "early_and_global_transversals": "only N_0",
            "finite_exact_horizon_exists": True,
            "refutes_finite_horizon_implies_finite_basis_without_finite_layers": True,
        },
        "infinite_tail_edges": {
            "universe": "N_0", "edge_at_order_m": "{m,m+1,...}",
            "every_edge_finite": False, "essential_basis_empty": True,
            "complete_essentialization": False,
            "global_transversals": "all infinite subsets of N_0",
            "global_minimal_transversal_exists": False,
            "checked_premature_horizons": list(checked_horizons),
            "symbolic_failure_checks": tail_checks,
            "early_admissible_global_failure": "{T-1}",
            "vacuous_empty_essential_condition_is_not_a_valid_exactness_proof": True,
        },
        "infinite_sets_enumerated": False,
        "violation_count": 0,
    }


def build_audit() -> dict:
    return {
        "finite_layered_presentations": finite_layered_audit(),
        "external_vertex_kernel": external_vertex_audit(),
        "infinite_boundaries": infinite_audit(),
        "scope": {
            "ground_set": "arbitrary nonempty, with no finiteness assumption",
            "constraint_layers": "arbitrary indexed families of nonempty finite edges",
            "order_zero_terminal_constraint_required": False,
            "empty_global_hypergraph_handled": True,
            "complete_essentialization_automatic_for_finite_edges": True,
            "all_hitting_family_first_occurrence_formula_proved": True,
            "minimal_transversal_equivalence_proved_using_B01_T119": True,
            "extended_infinite_horizon_classified": True,
            "finite_layer_finite_horizon_iff_finite_essential_basis": True,
            "finite_layer_finite_horizon_iff_finite_essential_kernel": True,
            "finite_kernel_reduction_proved": True,
            "round044_finite_universe_single_edge_theorem_recovered": True,
            "infinite_edges_covered_without_complete_essentialization": False,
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
    require(payload["schema"] == "typeb.branch01.layered-finite-edge-horizon.witness.v1",
            "schema")
    require(payload["round"] == 45
            and payload["claim_ids"] == ["B01-T131", "B01-T132"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "independent witness replay")
    return {
        "status": "verified", "round": 45, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "finite_presentation_count": payload["result"][
            "finite_layered_presentations"]["presentation_count"],
        "symbolic_infinite_example_count": 3,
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
            "schema": "typeb.branch01.layered-finite-edge-horizon.independent-audit.v1",
            "round": 45, "result": build_audit(),
        }, ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
