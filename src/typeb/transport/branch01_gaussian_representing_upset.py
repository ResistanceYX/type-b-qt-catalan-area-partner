"""Branch 01 round 039: finite bases for all representing subfamilies.

Proof-derived certificates are inherited from round 038.  Original rank scans,
subset enumeration, exterior extensions, and generating-collection searches are
separately named finite target audits.  No saved target or solver is used.
Mathematical q is real q>1; executable q is an integer >=2.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from . import branch01_gaussian_terminal_anchor as previous

VerificationError = previous.VerificationError
require = previous.require
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-representing-upset.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "a451cc94e6ce50023faa5b147b2082513ef18ce1735a76ab2cb337321f86fd08"
AUDIT_Q = previous.AUDIT_Q
AUDIT_M = previous.AUDIT_M


def models_at(q: int) -> tuple[str, ...]:
    return previous.models_at(q)


def domain_contains(model: str, d: int) -> bool:
    return previous.domain_contains(model, d)


def model_certificate(q: int, model: str) -> dict:
    return previous.model_certificate(q, model)


def all_subsets(universe: tuple[int, ...]) -> list[tuple[int, ...]]:
    return [tuple(universe[i] for i in range(len(universe)) if mask & (1 << i))
            for mask in range(1 << len(universe))]


def generated_by_basis(candidate: tuple[int, ...],
                       basis: list[tuple[int, ...]] | tuple[tuple[int, ...], ...]) -> bool:
    chosen = set(candidate)
    return any(set(family) <= chosen for family in basis)


def terminal_transversal(candidate: tuple[int, ...], terminal_types: tuple[int, ...],
                         constraints: list[tuple[int, ...]]) -> bool:
    chosen = set(candidate)
    return bool(chosen & set(terminal_types)) and all(
        chosen & set(edge) for edge in constraints)


def direct_generating_collections_audit(
        universe: tuple[int, ...], edges: tuple[tuple[int, ...], ...]) -> dict:
    """Finite target audit for the nontrivial two-doubleton abstract basis."""
    candidates = all_subsets(universe)
    representing = tuple(candidate for candidate in candidates if all(
        set(candidate) & set(edge) for edge in edges))
    minimal = tuple(candidate for candidate in representing
                    if not any(set(other) < set(candidate)
                               for other in representing))
    generating_collections = []
    for mask in range(1 << len(representing)):
        collection = tuple(representing[i] for i in range(len(representing))
                           if mask & (1 << i))
        if all(generated_by_basis(candidate, collection)
               for candidate in representing):
            generating_collections.append(collection)
    inclusion_minimal_generators = [
        collection for collection in generating_collections
        if not any(set(other) < set(collection)
                   for other in generating_collections)]
    require(minimal == ((1, 2), (2, 3)),
            (universe, edges, minimal, "abstract basis"))
    require(len(representing) == 6 and inclusion_minimal_generators == [minimal],
            (representing, inclusion_minimal_generators, "unique generator"))
    require(min(map(len, minimal)) == 2, minimal)
    return {
        "universe": list(universe),
        "edges": [list(edge) for edge in edges],
        "minimal_basis": [list(family) for family in minimal],
        "representing_subfamily_count": len(representing),
        "generating_collection_count": len(generating_collections),
        "inclusion_minimal_generating_sets": [
            [list(family) for family in collection]
            for collection in inclusion_minimal_generators],
        "minimum_representing_cardinality": 2,
        "irrelevant_exterior_type_in_finite_universe": 4,
    }


def infinite_edge_tail_counterexample_audit() -> dict:
    """Every finite candidate fails a named tail; the infinite proof is symbolic."""
    universe = tuple(range(1, 7))
    checks = 0
    for candidate in all_subsets(universe):
        failure_order = max(candidate, default=0) + 1
        tail = set(range(failure_order, failure_order + 8))
        require(not set(candidate) & tail,
                (candidate, failure_order, "tail counterexample"))
        checks += 1
    require(checks == 64, checks)
    return {
        "edges": "T_n={n,n+1,...} for every n>=1",
        "finite_candidates_checked": checks,
        "finite_candidate_failure_order": "max(E)+1, or 1 for the empty set",
        "all_infinite_subsets_are_transversals_by_proof": True,
        "no_inclusion_minimal_transversal_by_proof": True,
        "reason": "Deleting any element from an infinite subset leaves an infinite subset.",
        "finite_window_is_not_the_arbitrary_parameter_proof": True,
    }


def build_model_audit() -> dict:
    model_rows = []
    subset_candidate_checks = 0
    basis_containment_checks = 0
    direct_rank_order_checks = 0
    representing_subset_count = 0
    minimum_cardinality_checks = 0
    exterior_extension_checks = 0
    exterior_rank_order_checks = 0

    for q in AUDIT_Q:
        for model in models_at(q):
            certificate = model_certificate(q, model)
            universe = tuple(certificate["unified_universe"])
            terminal_types = tuple(
                d for d in universe
                if previous.final_offset(q, d, model) == certificate["offset"])
            constraints = previous.unified_constraints_audit(q, model, certificate)
            # Main-side size-pruned finite classification inherited from round 038.
            minimal = previous.direct_minimal_transversals_audit(
                universe, terminal_types, constraints)
            basis = tuple(minimal)
            require(basis, (q, model, "empty finite basis"))
            full_ranks = {m: previous.direct_family_rank_audit(q, m, model)
                          for m in AUDIT_M}
            cutoff = certificate["unified_universe_cutoff"]
            exterior = next((d for d in range(cutoff + 1, cutoff + 9)
                             if domain_contains(model, d)), None)
            candidate_rows = []
            model_representing_count = 0
            model_extension_count = 0
            minimum = min(map(len, basis))
            minimum_families = [family for family in basis if len(family) == minimum]

            for candidate in all_subsets(universe):
                admissible = terminal_transversal(candidate, terminal_types, constraints)
                generated = generated_by_basis(candidate, basis)
                subset_candidate_checks += 1
                basis_containment_checks += 1
                require(admissible == generated,
                        (q, model, candidate, admissible, generated, "upward closure"))
                contained = [family for family in basis
                             if set(family) <= set(candidate)]
                direct_matches = True
                for m in AUDIT_M:
                    selected_rank = previous.direct_family_rank_audit(
                        q, m, model, candidate)
                    direct_matches &= selected_rank == full_ranks[m]
                    direct_rank_order_checks += 1
                require(direct_matches == admissible,
                        (q, model, candidate, direct_matches, admissible,
                         "direct subset replay"))
                if admissible:
                    model_representing_count += 1
                    representing_subset_count += 1
                    require(contained, (q, model, candidate, "no contained basis"))
                    if len(candidate) == minimum:
                        minimum_cardinality_checks += 1
                        require(candidate in minimum_families,
                                (q, model, candidate, minimum_families,
                                 "minimum cardinality"))
                    if exterior is not None:
                        extended = tuple(sorted(candidate + (exterior,)))
                        require(generated_by_basis(extended, basis),
                                (q, model, extended, "exterior basis"))
                        for m in AUDIT_M:
                            selected_rank = previous.direct_family_rank_audit(
                                q, m, model, extended)
                            require(selected_rank == full_ranks[m],
                                    (q, model, extended, m, selected_rank,
                                     full_ranks[m], "exterior extension"))
                            exterior_rank_order_checks += 1
                        exterior_extension_checks += 1
                        model_extension_count += 1
                candidate_rows.append({
                    "subfamily": list(candidate),
                    "representing": admissible,
                    "contained_minimal_families": [list(x) for x in contained],
                    "direct_rank_window_matches": direct_matches,
                })

            if q == 3 and model == "positive":
                require(basis == ((1,), (2,)),
                        (q, model, basis, "round-037 erratum not preserved"))
            model_rows.append({
                "q": q, "model": model,
                "unified_universe": list(universe),
                "unified_tail_start": certificate["unified_tail_start"],
                "finite_minimal_basis": [list(x) for x in basis],
                "minimum_representing_cardinality": minimum,
                "minimum_cardinality_families": [list(x) for x in minimum_families],
                "subset_candidate_count": len(candidate_rows),
                "representing_subset_count": model_representing_count,
                "exterior_type_used": exterior,
                "exterior_extension_count": model_extension_count,
                "all_arbitrary_representing_subfamilies_generated_by_proof": True,
                "not_every_representing_subfamily_is_inside_unified_universe": True,
                "candidates": candidate_rows,
            })

    abstract = direct_generating_collections_audit(
        (1, 2, 3, 4), ((2,), (1, 3)))
    tail = infinite_edge_tail_counterexample_audit()
    require(len(model_rows) == 12, len(model_rows))
    require(subset_candidate_checks == 56 and representing_subset_count == 33,
            (subset_candidate_checks, representing_subset_count))
    require(direct_rank_order_checks == 448, direct_rank_order_checks)
    return {
        "model_rows": model_rows,
        "abstract_nontrivial_basis": abstract,
        "infinite_edge_counterexample": tail,
        "model_count": len(model_rows),
        "subset_candidate_checks": subset_candidate_checks,
        "basis_containment_checks": basis_containment_checks,
        "direct_rank_order_checks": direct_rank_order_checks,
        "representing_subset_count": representing_subset_count,
        "minimum_cardinality_checks": minimum_cardinality_checks,
        "exterior_extension_checks": exterior_extension_checks,
        "exterior_rank_order_checks": exterior_rank_order_checks,
        "round037_positive_q3_erratum_preserved": True,
        "all_minimal_bases_are_nonempty_finite_antichains": True,
        "arbitrary_real_q_proof_not_replaced_by_integer_audit": True,
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.gaussian.representing-upset.witness.v1",
        "round": 39,
        "claim_ids": ["B01-T119", "B01-T120"],
        "claims": [
            "Every transversal of a finite-edge hypergraph contains an inclusion-minimal transversal, proved by reverse-inclusion chains and Zorn's lemma. The tail hypergraph on the positive integers has transversals but no inclusion-minimal transversal, so finite edges are essential; finite edges alone do not make minimal transversals finite.",
            "Under the Gaussian fixed finite prefix and affine-tail hypotheses of rounds 037-038, every representing subfamily contains a finite minimal representing subfamily. All representing subfamilies are exactly the upward closure of the finite minimal antichain; this antichain is the unique inclusion-minimal generating set and determines the minimum representing cardinality and all minimizers. Arbitrary exterior types and infinite extensions are covered.",
        ],
        "main_module": "src/typeb/transport/branch01_gaussian_representing_upset.py",
        "independent_verifier": "测试/只读分支01第039轮高斯代表子族上升闭包验证.py",
        "theorem": "文档/分支01/定理/高斯代表子族上升闭包与有限生成基.md",
        "previous_round_witness": "见证/运输/branch01-gaussian-terminal-anchor.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived round-038 certificates construct universes and tails. Rank scans, subset enumeration, exterior extensions, generating-collection searches, and finite-tail checks are target audits. No saved target, witness fitting, or solver is used.",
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
    return witness_payload(build_model_audit())


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.representing-upset.witness.v1",
            "schema")
    require(payload["claim_ids"] == ["B01-T119", "B01-T120"]
            and payload["round"] == 39, "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "witness replay")
    return {
        "status": "verified", "round": 39, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "counts": {key: value for key, value in payload["result"].items()
                   if isinstance(value, int) and key.endswith("checks")},
    }


def write_unique_witness(path: Path = WITNESS) -> dict:
    require(not path.exists(), ("unique witness already exists", str(path)))
    payload = witness_payload(build_model_audit())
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
