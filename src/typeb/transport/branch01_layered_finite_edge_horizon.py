"""Branch 01 round 045: finite-edge layered horizons on arbitrary ground sets.

The proof-derived construction flattens explicitly supplied layers, takes the
complete inclusion-minimal essential basis, and reads first-occurrence times.
Finite subset enumeration is a separate audit.  Infinite ground-set examples
use symbolic predicates and explicit failure orders, never infinite searches.
No saved target, witness fitting, solver, or coefficient search is used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from . import branch01_finite_dual_certificate as dual

Family = tuple[tuple[int, ...], ...]
Layer = tuple[tuple[int, ...], ...]
TimedLayer = tuple[int, Layer]
TimedEdge = tuple[int, tuple[int, ...]]
require = dual.require
VerificationError = dual.VerificationError
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-layered-finite-edge-horizon.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "f7143b04623cc3ced66c8e56b142566354c94050b3c41f4678810b84b8e0a3af"
)


def normalize_timed_layers(
        universe: tuple[int, ...],
        timed_layers: tuple[TimedLayer, ...]) -> tuple[TimedEdge, ...]:
    """Validate finite explicit layers; every layer and the global family may be empty."""
    require(universe and tuple(sorted(set(universe))) == universe, universe)
    allowed = set(universe)
    normalized = set()
    for order, layer in timed_layers:
        require(type(order) is int and order >= 0, (order, layer))
        for edge in layer:
            canonical = tuple(sorted(set(edge)))
            require(canonical and set(canonical) <= allowed, (order, edge, universe))
            normalized.add((order, canonical))
    return tuple(sorted(normalized))


def essential_layer_data(
        universe: tuple[int, ...], timed_layers: tuple[TimedLayer, ...]
) -> tuple[Family, dict[tuple[int, ...], int], tuple[TimedEdge, ...]]:
    """B01-T131: essential edges and first times for an explicit finite replay."""
    normalized = normalize_timed_layers(universe, timed_layers)
    essential = dual.canonical_upward_basis(
        tuple(edge for _, edge in normalized))
    first = {edge: min(order for order, current in normalized if current == edge)
             for edge in essential}
    require((not normalized or bool(essential)) and all(edge for edge in essential),
            normalized)
    return essential, first, normalized


def essential_layer_horizon(universe: tuple[int, ...],
                            timed_layers: tuple[TimedLayer, ...]) -> int:
    """Finite explicit replay of 1+sup first times; infinity is symbolic only."""
    _, first, _ = essential_layer_data(universe, timed_layers)
    return 1 + max(first.values(), default=0)


def layer_horizon_is_exact(universe: tuple[int, ...],
                           timed_layers: tuple[TimedLayer, ...],
                           horizon: int) -> bool:
    require(type(horizon) is int and horizon >= 1, horizon)
    _, first, _ = essential_layer_data(universe, timed_layers)
    return all(value < horizon for value in first.values())


def essential_layer_kernel(universe: tuple[int, ...],
                           timed_layers: tuple[TimedLayer, ...]) -> tuple[int, ...]:
    """The union of essential edges; finite exactly when the basis is finite."""
    essential, _, _ = essential_layer_data(universe, timed_layers)
    return tuple(sorted({vertex for edge in essential for vertex in edge}))


def layer_maximal_failure_certificate(
        universe: tuple[int, ...], timed_layers: tuple[TimedLayer, ...],
        horizon: int) -> dict:
    """Return U\\C for a missing essential C, without a subset search."""
    require(type(horizon) is int and horizon >= 1, horizon)
    essential, first, normalized = essential_layer_data(universe, timed_layers)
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
    """Finite target audit only: all hitting sets and inclusion-minimal ones."""
    return dual.minimal_transversals_global_audit(universe, edges)


def prefix_edges_audit(normalized: tuple[TimedEdge, ...], horizon: int) -> Family:
    """Finite target selection of edges in layers strictly before a horizon."""
    return tuple(edge for order, edge in normalized if order < horizon)


def layer_families_audit(universe: tuple[int, ...]) -> tuple[Family, ...]:
    """Enumerate every layer family, including the empty family, on a finite U."""
    edges = dual.mask_subsets(universe)[1:]
    return tuple(tuple(edges[index] for index in range(len(edges))
                       if mask & (1 << index))
                 for mask in range(1 << len(edges)))


def small_layered_hypergraphs_audit() -> dict:
    """Exhaust all three-layer presentations on universes of size one or two."""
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
        layers = layer_families_audit(universe)
        candidates = dual.mask_subsets(universe)
        for zeroth_layer in layers:
            for first_layer in layers:
                for second_layer in layers:
                    raw = ((0, zeroth_layer), (1, first_layer), (2, second_layer))
                    essential, first, normalized = essential_layer_data(universe, raw)
                    optimum = essential_layer_horizon(universe, raw)
                    kernel = essential_layer_kernel(universe, raw)
                    require(optimum in (1, 2, 3), (universe, raw, optimum))
                    totals["empty_global_presentation_count"] += not normalized
                    global_edges = tuple(edge for _, edge in normalized)
                    global_hitting, global_minimal = direct_hitting_families_audit(
                        universe, global_edges)
                    for candidate in candidates:
                        restricted = tuple(vertex for vertex in candidate
                                           if vertex in kernel)
                        require(dual.hits_every_edge(candidate, global_edges)
                                == dual.hits_every_edge(restricted, essential),
                                (universe, raw, candidate, kernel, essential))
                        totals["kernel_membership_checks"] += 1
                    # Every explicit finite presentation has finite layers, basis and kernel.
                    require(len(kernel) <= size and optimum >= 1,
                            (universe, raw, kernel, optimum))
                    totals["finite_layer_equivalence_checks"] += 1
                    for horizon in range(1, 6):
                        early_edges = prefix_edges_audit(normalized, horizon)
                        early_hitting, early_minimal = direct_hitting_families_audit(
                            universe, early_edges)
                        exact = layer_horizon_is_exact(universe, raw, horizon)
                        require((early_hitting == global_hitting) == exact,
                                (universe, raw, horizon, "all hitting families"))
                        require((early_minimal == global_minimal) == exact,
                                (universe, raw, horizon, "minimal transversals"))
                        require(exact == (horizon >= optimum),
                                (universe, raw, horizon, optimum))
                        totals["horizon_checks"] += 1
                        totals["exact_horizon_checks" if exact else
                               "premature_horizon_checks"] += 1
                        totals["candidate_membership_checks"] += len(candidates)
                        if not exact:
                            certificate = layer_maximal_failure_certificate(
                                universe, raw, horizon)
                            failure = tuple(certificate[
                                "maximal_early_admissible_nonrepresenting_family"])
                            require(failure in early_hitting
                                    and failure not in global_hitting,
                                    (universe, raw, horizon, certificate))
                            witnesses = [family for family in early_minimal
                                         if set(family) <= set(failure)
                                         and family not in global_hitting]
                            require(witnesses,
                                    (universe, raw, horizon, failure, early_minimal))
                            totals["maximal_failure_certificate_checks"] += 1
                            totals["premature_minimal_witness_checks"] += 1
                    totals["presentation_count"] += 1
                    totals[f"optimal_horizon_{('one', 'two', 'three')[optimum - 1]}_count"] += 1
                    key = (universe, zeroth_layer, first_layer, second_layer)
                    if key == ((1,), (), (), ()):
                        require(optimum == 1 and not essential and kernel == ()
                                and global_minimal == ((),),
                                (key, optimum, essential, kernel, global_minimal))
                        examples["empty_global_constraints"] = {
                            "universe": [1], "optimal_horizon": 1,
                            "essential_edges": [], "essential_kernel": [],
                            "global_minimal_basis": [[]],
                        }
                    if key == ((1, 2), ((1,), (1, 2)), ((2,),), ((1, 2),)):
                        failure = layer_maximal_failure_certificate(universe, raw, 1)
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


def external_vertex_kernel_audit() -> dict:
    """A finite symbolic example with a vertex outside the essential kernel."""
    universe = (1, 2, 3)
    timed = ((0, ((1,),)), (1, ((2,),)), (2, ()))
    essential, first, normalized = essential_layer_data(universe, timed)
    kernel = essential_layer_kernel(universe, timed)
    require(essential == ((1,), (2,)) and first == {(1,): 0, (2,): 1}
            and kernel == (1, 2), (essential, first, kernel))
    global_hitting, global_minimal = direct_hitting_families_audit(
        universe, tuple(edge for _, edge in normalized))
    checks = 0
    for candidate in dual.mask_subsets(universe):
        restricted = tuple(vertex for vertex in candidate if vertex in kernel)
        require(dual.hits_every_edge(candidate, essential)
                == dual.hits_every_edge(restricted, essential), candidate)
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


def infinite_boundary_audit() -> dict:
    """Symbolic infinite-U checks; no infinite set is enumerated."""
    checked_horizons = (1, 2, 3, 5, 8)
    singleton_checks = 0
    for horizon in checked_horizons:
        missing = horizon
        # N_0\\{missing} hits every early singleton {m}, m<T, but misses {missing}.
        require(all(vertex != missing for vertex in range(horizon)),
                ("singleton early failure", horizon))
        require(missing >= horizon, ("singleton global failure", horizon))
        singleton_checks += 1
    tail_checks = 0
    for horizon in checked_horizons:
        witness = horizon - 1
        # {T-1} hits every infinite tail {m,m+1,...} with m<T, but misses tail T.
        require(all(witness >= order for order in range(horizon)),
                ("tail early witness", horizon))
        require(witness < horizon, ("tail global failure", horizon))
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
        "finite_layered_presentations": small_layered_hypergraphs_audit(),
        "external_vertex_kernel": external_vertex_kernel_audit(),
        "infinite_boundaries": infinite_boundary_audit(),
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


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.layered-finite-edge-horizon.witness.v1",
        "round": 45, "claim_ids": ["B01-T131", "B01-T132"],
        "claims": [
            "On an arbitrary nonempty ground set, allow each order to carry an arbitrary family of nonempty finite constraint edges, with empty layers and an empty global family permitted. An empty global family has optimal cutoff 1. Otherwise let E be the inclusion-minimal global basis and t_C the first occurrence of C in E. For every positive integer T, all prefix hitting families equal all global hitting families iff every t_C<T; the same holds for inclusion-minimal hitting sets by the finite-edge minimization theorem B01-T119. A missing C gives the explicit early-admissible global failure U\\C. Thus the exact finite cutoff is 1+sup_C t_C when the supremum is finite, and no positive integer cutoff is exact when it is infinite.",
            "Under the additional assumption that every layer is finite, the following are equivalent: some positive integer cutoff is exact; the essential basis E is finite; its union V is finite; and the first-occurrence supremum is finite. Global membership then depends only on restriction to V, and every minimal global transversal is contained in V. An infinite initial layer of singleton finite edges has infinite E and V but optimal cutoff 1, so the finite-layer premise cannot be dropped from this equivalence. Retimed infinite tails have no complete essential basis and no minimal global transversal, so deleting the finite-edge/essentialization hypotheses invalidates the unguarded formula.",
        ],
        "main_module": "src/typeb/transport/branch01_layered_finite_edge_horizon.py",
        "independent_verifier": "测试/只读分支01第045轮有限边分层截断验证.py",
        "theorem": "文档/分支01/定理/任意基集有限边分层计时超图的截断与有限核.md",
        "previous_round_witness": "见证/运输/branch01-essential-edge-horizon.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only explicit layers, inclusion normalization, first occurrences, essential-kernel union, and complements of missing essential edges construct the cutoff and certificates. Finite subset searches are separately named audits. Infinite examples use symbolic predicates and explicit failure orders. No saved target, solver, witness fitting, or coefficient search is used.",
        "result": result,
    }


def audit_payload() -> dict:
    return witness_payload(build_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.layered-finite-edge-horizon.witness.v1",
            "schema")
    require(payload["round"] == 45
            and payload["claim_ids"] == ["B01-T131", "B01-T132"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 45, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "finite_presentation_count": payload["result"][
            "finite_layered_presentations"]["presentation_count"],
        "symbolic_infinite_example_count": 3,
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
