"""Branch 01 round 040: dual certificates and maximal nonrepresenting families.

Proof-derived Gaussian certificates are inherited from rounds 038-039.  Rank
scans, finite subset enumeration, blocker minimization, and exterior extensions
are separately named finite target audits.  No saved target or solver is used.
Mathematical q is real q>1; executable q is an integer >=2.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path

from . import branch01_gaussian_representing_upset as previous
from . import branch01_gaussian_terminal_anchor as terminal_anchor

VerificationError = previous.VerificationError
require = previous.require
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-nonrepresenting-downset.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "2e7fe22f68f66502a3c8962bad2300110c8d8925e9f13528ad27b78dd3cd1e22"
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
                       basis: tuple[tuple[int, ...], ...]) -> bool:
    return previous.generated_by_basis(candidate, basis)


def blocks_every_edge(candidate: tuple[int, ...],
                      basis: tuple[tuple[int, ...], ...]) -> bool:
    chosen = set(candidate)
    return all(chosen & set(edge) for edge in basis)


def minimal_blockers_global_audit(
        universe: tuple[int, ...], basis: tuple[tuple[int, ...], ...]) -> dict:
    """Finite target audit: mask enumeration and global proper-subset minimality."""
    candidates = all_subsets(universe)
    blockers = tuple(candidate for candidate in candidates
                     if blocks_every_edge(candidate, basis))
    minimal = tuple(candidate for candidate in blockers
                    if not any(set(other) < set(candidate) for other in blockers))
    minimal = tuple(sorted(minimal, key=lambda family: (len(family), family)))
    vertex_union = set().union(*(set(edge) for edge in basis)) if basis else set()
    for blocker in minimal:
        require(set(blocker) <= vertex_union,
                (universe, basis, blocker, "blocker outside edge vertices"))
        for d in blocker:
            reduced = tuple(x for x in blocker if x != d)
            require(not blocks_every_edge(reduced, basis),
                    (blocker, d, "nonminimal blocker"))
    require(not any(set(left) < set(right)
                    for left in minimal for right in minimal),
            (minimal, "blockers not an antichain"))
    return {
        "candidates": candidates,
        "blockers": blockers,
        "minimal": minimal,
        "vertex_union": vertex_union,
    }


def finite_dual_structure_audit(
        universe: tuple[int, ...], basis: tuple[tuple[int, ...], ...]) -> dict:
    """Replay the abstract downset theorem on one explicitly finite universe."""
    blocker_data = minimal_blockers_global_audit(universe, basis)
    candidates = blocker_data["candidates"]
    blockers = blocker_data["blockers"]
    minimal = blocker_data["minimal"]
    representing = tuple(candidate for candidate in candidates
                         if generated_by_basis(candidate, basis))
    nonrepresenting = tuple(candidate for candidate in candidates
                            if candidate not in representing)
    maximal = tuple(tuple(d for d in universe if d not in blocker)
                    for blocker in minimal)
    inclusion_maximal = tuple(
        candidate for candidate in nonrepresenting
        if not any(set(candidate) < set(other) for other in nonrepresenting))
    require(set(maximal) == set(inclusion_maximal),
            (universe, basis, maximal, inclusion_maximal, "complement bijection"))
    for candidate in candidates:
        chosen = set(candidate)
        complement_blocks = blocks_every_edge(
            tuple(d for d in universe if d not in chosen), basis)
        dual_certificate = any(not chosen & set(blocker) for blocker in minimal)
        covered = any(chosen <= set(maximum) for maximum in maximal)
        is_representing = candidate in representing
        require(complement_blocks == (not is_representing),
                (universe, candidate, "complement blocker"))
        require(dual_certificate == (not is_representing),
                (universe, candidate, "dual certificate"))
        require(covered == (not is_representing),
                (universe, candidate, "maximal nonrepresenting cover"))
    transversal_number = min(map(len, minimal)) if minimal else None
    maximum_cardinality = max(map(len, nonrepresenting)) if nonrepresenting else None
    if maximum_cardinality is not None:
        require(maximum_cardinality == len(universe) - transversal_number,
                (universe, basis, maximum_cardinality, transversal_number))
        largest = tuple(candidate for candidate in nonrepresenting
                        if len(candidate) == maximum_cardinality)
        expected = tuple(maximum for maximum in maximal
                         if len(maximum) == maximum_cardinality)
        require(set(largest) == set(expected),
                (universe, basis, largest, expected, "largest failure"))
    else:
        largest = ()
        require(not maximal and transversal_number is None,
                (universe, basis, "empty-edge degeneration"))
    return {
        "universe": list(universe),
        "basis": [list(edge) for edge in basis],
        "blocker_candidate_count": len(candidates),
        "blocking_subfamily_count": len(blockers),
        "minimal_blockers": [list(blocker) for blocker in minimal],
        "maximal_nonrepresenting_subfamilies": [list(family) for family in maximal],
        "representing_subfamily_count": len(representing),
        "nonrepresenting_subfamily_count": len(nonrepresenting),
        "transversal_number": transversal_number,
        "maximum_nonrepresenting_cardinality": maximum_cardinality,
        "maximum_cardinality_nonrepresenting_families": [list(x) for x in largest],
        "sperner_bound": math.comb(len(universe), len(universe) // 2),
        "all_nonrepresenting_subfamilies_covered": True,
    }


def abstract_and_degenerate_audits() -> dict:
    abstract = finite_dual_structure_audit((1, 2, 3, 4), ((1, 2), (2, 3)))
    require(abstract["minimal_blockers"] == [[2], [1, 3]], abstract)
    require(abstract["maximal_nonrepresenting_subfamilies"]
            == [[1, 3, 4], [2, 4]], abstract)
    require(abstract["nonrepresenting_subfamily_count"] == 10
            and abstract["representing_subfamily_count"] == 6, abstract)
    require(abstract["maximum_nonrepresenting_cardinality"] == 3
            and abstract["maximum_cardinality_nonrepresenting_families"]
            == [[1, 3, 4]], abstract)
    empty_basis = finite_dual_structure_audit((1, 2), ())
    require(empty_basis["minimal_blockers"] == [[]]
            and empty_basis["maximal_nonrepresenting_subfamilies"] == [[1, 2]]
            and empty_basis["nonrepresenting_subfamily_count"] == 4
            and empty_basis["transversal_number"] == 0, empty_basis)
    empty_edge = finite_dual_structure_audit((1, 2), ((),))
    require(empty_edge["minimal_blockers"] == []
            and empty_edge["maximal_nonrepresenting_subfamilies"] == []
            and empty_edge["nonrepresenting_subfamily_count"] == 0
            and empty_edge["representing_subfamily_count"] == 4, empty_edge)
    return {
        "nontrivial_two_edge_basis": abstract,
        "empty_basis": empty_basis,
        "empty_edge": empty_edge,
        "infinite_domain_maximal_failures_are_cofinite_by_proof": True,
        "all_transversals_need_not_be_finite_on_an_infinite_domain": True,
    }


def build_model_audit() -> dict:
    model_rows = []
    subset_candidate_checks = basis_containment_checks = 0
    complement_blocking_checks = dual_certificate_checks = 0
    maximal_cover_checks = direct_rank_order_checks = 0
    representing_subset_count = nonrepresenting_subset_count = 0
    blocker_candidate_checks = maximum_cardinality_checks = 0
    exterior_extension_checks = exterior_rank_order_checks = 0

    for q in AUDIT_Q:
        for model in models_at(q):
            certificate = model_certificate(q, model)
            universe = tuple(certificate["unified_universe"])
            terminal_types = tuple(
                d for d in universe
                if terminal_anchor.final_offset(q, d, model) == certificate["offset"])
            constraints = terminal_anchor.unified_constraints_audit(q, model, certificate)
            basis = tuple(terminal_anchor.direct_minimal_transversals_audit(
                universe, terminal_types, constraints))
            require(basis and all(basis), (q, model, basis, "model basis"))
            blocker_data = minimal_blockers_global_audit(universe, basis)
            blockers = blocker_data["minimal"]
            blocker_candidate_checks += len(blocker_data["candidates"])
            maximal = tuple(tuple(d for d in universe if d not in blocker)
                            for blocker in blockers)
            require(len(blockers) <= math.comb(len(universe), len(universe) // 2),
                    (q, model, blockers, "Sperner bound"))
            full_ranks = {m: terminal_anchor.direct_family_rank_audit(q, m, model)
                          for m in AUDIT_M}
            cutoff = certificate["unified_universe_cutoff"]
            exterior = next((d for d in range(cutoff + 1, cutoff + 9)
                             if domain_contains(model, d)), None)
            transversal_number = min(map(len, blockers))
            maximum_cardinality = len(universe) - transversal_number
            maximum_families = tuple(family for family in maximal
                                     if len(family) == maximum_cardinality)
            candidate_rows = []
            model_representing_count = model_nonrepresenting_count = 0
            model_extension_count = 0

            for candidate in all_subsets(universe):
                chosen = set(candidate)
                admissible = previous.terminal_transversal(
                    candidate, terminal_types, constraints)
                generated = generated_by_basis(candidate, basis)
                contained = [family for family in basis if set(family) <= chosen]
                complement = tuple(d for d in universe if d not in chosen)
                complement_blocks = blocks_every_edge(complement, basis)
                disjoint_blockers = [blocker for blocker in blockers
                                     if not chosen & set(blocker)]
                containing_maxima = [family for family in maximal
                                     if chosen <= set(family)]
                subset_candidate_checks += 1
                basis_containment_checks += 1
                complement_blocking_checks += 1
                dual_certificate_checks += 1
                maximal_cover_checks += 1
                require(admissible == generated,
                        (q, model, candidate, "upward certificate"))
                require(complement_blocks == (not admissible),
                        (q, model, candidate, "complement blocks"))
                require(bool(disjoint_blockers) == (not admissible),
                        (q, model, candidate, "finite blocking certificate"))
                require(bool(containing_maxima) == (not admissible),
                        (q, model, candidate, "maximum cover"))
                direct_matches = True
                for m in AUDIT_M:
                    selected_rank = terminal_anchor.direct_family_rank_audit(
                        q, m, model, candidate)
                    direct_matches &= selected_rank == full_ranks[m]
                    direct_rank_order_checks += 1
                require(direct_matches == admissible,
                        (q, model, candidate, direct_matches, admissible,
                         "direct subset replay"))
                if admissible:
                    model_representing_count += 1
                    representing_subset_count += 1
                else:
                    model_nonrepresenting_count += 1
                    nonrepresenting_subset_count += 1
                    if len(candidate) == maximum_cardinality:
                        maximum_cardinality_checks += 1
                        require(candidate in maximum_families,
                                (q, model, candidate, maximum_families,
                                 "maximum failure cardinality"))
                if exterior is not None:
                    extended = tuple(sorted(candidate + (exterior,)))
                    require(generated_by_basis(extended, basis) == admissible,
                            (q, model, extended, "exterior upward status"))
                    require(bool([b for b in blockers if not set(extended) & set(b)])
                            == (not admissible),
                            (q, model, extended, "exterior dual status"))
                    extended_window_matches = True
                    for m in AUDIT_M:
                        selected_rank = terminal_anchor.direct_family_rank_audit(
                            q, m, model, extended)
                        matches = selected_rank == full_ranks[m]
                        extended_window_matches &= matches
                        if admissible:
                            require(matches,
                                    (q, model, extended, m, selected_rank,
                                     full_ranks[m], "representing exterior extension"))
                        exterior_rank_order_checks += 1
                    require(extended_window_matches == admissible,
                            (q, model, extended, extended_window_matches, admissible,
                             "some-order exterior failure certificate"))
                    exterior_extension_checks += 1
                    model_extension_count += 1
                candidate_rows.append({
                    "subfamily": list(candidate),
                    "representing": admissible,
                    "nonrepresenting": not admissible,
                    "contained_minimal_families": [list(x) for x in contained],
                    "complement_blocks_every_basis_edge": complement_blocks,
                    "disjoint_minimal_blockers": [list(x) for x in disjoint_blockers],
                    "containing_maximal_nonrepresenting_families": [
                        list(x) for x in containing_maxima],
                    "direct_rank_window_matches": direct_matches,
                })

            if q == 3 and model == "positive":
                require(basis == ((1,), (2,)) and blockers == ((1, 2),),
                        (q, model, basis, blockers, "round-037 erratum"))
            model_rows.append({
                "q": q, "model": model,
                "unified_universe": list(universe),
                "unified_tail_start": certificate["unified_tail_start"],
                "finite_minimal_basis": [list(x) for x in basis],
                "minimal_blockers": [list(x) for x in blockers],
                "maximal_nonrepresenting_subfamilies": [list(x) for x in maximal],
                "transversal_number": transversal_number,
                "maximum_nonrepresenting_cardinality": maximum_cardinality,
                "maximum_cardinality_nonrepresenting_families": [
                    list(x) for x in maximum_families],
                "sperner_bound": math.comb(len(universe), len(universe) // 2),
                "subset_candidate_count": len(candidate_rows),
                "representing_subset_count": model_representing_count,
                "nonrepresenting_subset_count": model_nonrepresenting_count,
                "exterior_type_used": exterior,
                "exterior_extension_count": model_extension_count,
                "all_arbitrary_nonrepresenting_subfamilies_generated_by_proof": True,
                "all_maximal_nonrepresenting_subfamilies_are_complements_by_proof": True,
                "candidates": candidate_rows,
            })

    abstract = abstract_and_degenerate_audits()
    require(len(model_rows) == 12, len(model_rows))
    require(subset_candidate_checks == 56 and representing_subset_count == 33
            and nonrepresenting_subset_count == 23,
            (subset_candidate_checks, representing_subset_count,
             nonrepresenting_subset_count))
    require(direct_rank_order_checks == 448, direct_rank_order_checks)
    return {
        "model_rows": model_rows,
        "abstract_and_degenerate_audits": abstract,
        "model_count": len(model_rows),
        "subset_candidate_checks": subset_candidate_checks,
        "basis_containment_checks": basis_containment_checks,
        "complement_blocking_checks": complement_blocking_checks,
        "dual_certificate_checks": dual_certificate_checks,
        "maximal_cover_checks": maximal_cover_checks,
        "direct_rank_order_checks": direct_rank_order_checks,
        "representing_subset_count": representing_subset_count,
        "nonrepresenting_subset_count": nonrepresenting_subset_count,
        "blocker_candidate_checks": blocker_candidate_checks,
        "maximum_cardinality_checks": maximum_cardinality_checks,
        "exterior_extension_checks": exterior_extension_checks,
        "exterior_rank_order_checks": exterior_rank_order_checks,
        "round037_positive_q3_erratum_preserved": True,
        "arbitrary_real_q_proof_not_replaced_by_integer_audit": True,
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.gaussian.nonrepresenting-downset.witness.v1",
        "round": 40,
        "claim_ids": ["B01-T121", "B01-T122"],
        "claims": [
            "For a finite family of finite edges on an arbitrary ground set, nonmembership in the upward closure is equivalent to the complement being a transversal. All nonrepresenting subfamilies are the union of the principal ideals generated by complements of inclusion-minimal blockers; every nonrepresenting subfamily lies in a maximal one, and maximal nonrepresenting subfamilies correspond bijectively to minimal blockers. On a finite ground set the largest failure size is the ground-set size minus the transversal number.",
            "Under the Gaussian fixed finite prefix and affine-tail hypotheses of rounds 037-039, the finite minimal representing antichain and its finite minimal blocker antichain give mutually exclusive finite certificates for every subfamily. All nonrepresenting subfamilies are finitely downward generated, all blockers lie in the unified finite universe and obey Sperner's bound, maximal failures are cofinite when the ground set is infinite, and the finite-ground-set largest failure cardinality is governed by the blocker number.",
        ],
        "main_module": "src/typeb/transport/branch01_gaussian_nonrepresenting_downset.py",
        "independent_verifier": "测试/只读分支01第040轮高斯非代表子族下降闭包验证.py",
        "theorem": "文档/分支01/定理/高斯代表子族对偶下降闭包与最大非代表族.md",
        "previous_round_witness": "见证/运输/branch01-gaussian-representing-upset.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only proof-derived round-038/039 certificates construct universes, tails, and representing bases. Rank scans, subset enumeration, blocker minimization, exterior extensions, and degenerate finite checks are target audits. No saved target, witness fitting, or solver is used.",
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
    require(payload["schema"] == "typeb.branch01.gaussian.nonrepresenting-downset.witness.v1",
            "schema")
    require(payload["claim_ids"] == ["B01-T121", "B01-T122"]
            and payload["round"] == 40, "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "witness replay")
    return {
        "status": "verified", "round": 40, "claim_ids": payload["claim_ids"],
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
