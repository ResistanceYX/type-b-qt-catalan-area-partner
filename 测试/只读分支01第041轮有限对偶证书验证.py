#!/usr/bin/env python3
"""Independent round-041 replay using only the Python standard library.

Normal construction imports no project module and reads no repository file.
Only --verify reads the unique witness after independently rebuilding it.
The algorithms use combinations, incremental antichain normalization, and
one-element deletion minimality rather than the main module's mask/global scan.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from functools import lru_cache
from pathlib import Path
from typing import TypeVar

T = TypeVar("T")
Family = tuple[tuple[int, ...], ...]
ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-finite-dual-certificate.json"
PREVIOUS_ROUND_WITNESS_SHA256 = (
    "1671a4aff8cac135034019f8c4c9f8904cb04b0d4ab4644aaf940bc0e4db3346"
)


class VerificationError(AssertionError):
    pass


def require(condition: bool, detail: object) -> None:
    if not condition:
        raise VerificationError(detail)


def combination_subsets(items: tuple[T, ...]) -> tuple[tuple[T, ...], ...]:
    return tuple(tuple(items[i] for i in chosen)
                 for size in range(len(items) + 1)
                 for chosen in itertools.combinations(range(len(items)), size))


def canonical_upward_basis(edges: Family) -> Family:
    """Incremental antichain normalization, independent of global pairwise scan."""
    ordered = sorted(set(tuple(sorted(set(edge))) for edge in edges),
                     key=lambda edge: (len(edge), edge))
    accepted = []
    for edge in ordered:
        if not any(set(previous) <= set(edge) for previous in accepted):
            accepted.append(edge)
    return tuple(accepted)


def generated_by_basis(candidate: tuple[int, ...], basis: Family) -> bool:
    chosen = set(candidate)
    return any(set(edge).issubset(chosen) for edge in basis)


def downward_generated(candidate: tuple[int, ...], generators: Family) -> bool:
    chosen = set(candidate)
    return any(chosen.issubset(generator) for generator in generators)


def hits_every_edge(candidate: tuple[int, ...], edges: Family) -> bool:
    chosen = set(candidate)
    return all(not chosen.isdisjoint(edge) for edge in edges)


def private_edge_certificate(blocker: tuple[int, ...], edges: Family) -> bool:
    chosen = set(blocker)
    return all(any(chosen.intersection(edge) == {vertex} for edge in edges)
               for vertex in blocker)


def support(edges: Family) -> tuple[int, ...]:
    vertices = set()
    for edge in edges:
        vertices.update(edge)
    return tuple(sorted(vertices))


def minimal_transversals_deletion_audit(
        universe: tuple[int, ...], edges: Family) -> tuple[Family, Family]:
    """Finite target audit using combinations and one-element deletion minimality."""
    candidates = combination_subsets(universe)
    blockers = tuple(candidate for candidate in candidates
                     if hits_every_edge(candidate, edges))
    minimal = []
    for blocker in blockers:
        deletion_fails = True
        for index in range(len(blocker)):
            reduced = blocker[:index] + blocker[index + 1:]
            if hits_every_edge(reduced, edges):
                deletion_fails = False
        if deletion_fails:
            minimal.append(blocker)
    minimal.sort(key=lambda edge: (len(edge), edge))
    return blockers, tuple(minimal)


@lru_cache(maxsize=None)
def canonical_structure_audit(universe: tuple[int, ...], canonical: Family) -> dict:
    require(canonical_upward_basis(canonical) == canonical,
            (universe, canonical, "canonical cache key"))
    candidates = combination_subsets(universe)
    representing = tuple(candidate for candidate in candidates
                         if generated_by_basis(candidate, canonical))
    nonrepresenting = tuple(candidate for candidate in candidates
                            if candidate not in representing)
    blockers, minimal_blockers = minimal_transversals_deletion_audit(
        universe, canonical)
    round_trip_blockers, round_trip = minimal_transversals_deletion_audit(
        universe, minimal_blockers)
    require(round_trip == canonical,
            (universe, canonical, minimal_blockers, round_trip,
             "transversal involution"))
    maxima = tuple(tuple(vertex for vertex in universe if vertex not in blocker)
                   for blocker in minimal_blockers)
    direct_maxima = tuple(
        candidate for candidate in nonrepresenting
        if all(tuple(sorted(candidate + (vertex,))) not in nonrepresenting
               for vertex in universe if vertex not in candidate))
    require(set(maxima) == set(direct_maxima),
            (universe, canonical, maxima, direct_maxima, "maximal complements"))
    require(set(round_trip_blockers) == set(representing),
            (universe, canonical, "dual transversal set"))
    require(support(canonical) == support(minimal_blockers),
            (universe, canonical, minimal_blockers, "common support"))

    for candidate in candidates:
        member = candidate in representing
        dual_member = hits_every_edge(candidate, minimal_blockers)
        downward = downward_generated(candidate, maxima)
        require(member == dual_member,
                (universe, canonical, candidate, "dual membership"))
        require(downward == (not member),
                (universe, canonical, candidate, "downward membership"))
        outside = set(candidate).difference(support(canonical))
        if outside:
            reduced = tuple(vertex for vertex in candidate if vertex not in outside)
            require((reduced in representing) == member,
                    (universe, canonical, candidate, reduced, "inert exterior"))

    for blocker in blockers:
        has_smaller_blocker = any(set(other) < set(blocker) for other in blockers)
        require(private_edge_certificate(blocker, canonical) == (not has_smaller_blocker),
                (universe, canonical, blocker, minimal_blockers,
                 "private edge versus global proper-subset audit"))
        require((blocker in minimal_blockers) == (not has_smaller_blocker),
                (universe, canonical, blocker, "deletion versus global minimality"))

    return {
        "canonical": canonical,
        "minimal_blockers": minimal_blockers,
        "maximal_nonmembers": maxima,
        "representing": representing,
        "nonrepresenting": nonrepresenting,
        "candidate_checks": len(candidates),
        "blocker_private_checks": len(blockers),
        "support_size": len(support(canonical)),
    }


def presentation_audit(universe: tuple[int, ...], raw_edges: Family) -> dict:
    canonical = canonical_upward_basis(raw_edges)
    audit = canonical_structure_audit(universe, canonical)
    for candidate in combination_subsets(universe):
        require(generated_by_basis(candidate, raw_edges)
                == generated_by_basis(candidate, canonical),
                (universe, raw_edges, canonical, candidate,
                 "raw presentation normalization"))
    return audit


def exhaustive_small_presentations_audit() -> dict:
    rows = []
    totals = {
        "presentation_count": 0,
        "candidate_membership_checks": 0,
        "involution_checks": 0,
        "common_support_checks": 0,
        "blocker_private_checks": 0,
        "inert_exterior_checks": 0,
    }
    expected_presentations = (2, 4, 16, 256, 65536)
    for size in range(5):
        universe = tuple(range(1, size + 1))
        candidates = combination_subsets(universe)
        presentations = combination_subsets(candidates)
        require(len(presentations) == expected_presentations[size],
                (size, len(presentations), "presentation count"))
        candidate_checks = private_checks = inert_checks = 0
        for raw_edges in presentations:
            audit = presentation_audit(universe, raw_edges)
            candidate_checks += audit["candidate_checks"]
            private_checks += audit["blocker_private_checks"]
            common_support = set(support(audit["canonical"]))
            for candidate in candidates:
                if set(candidate) - common_support:
                    inert_checks += 1
        rows.append({
            "universe_size": size,
            "presentation_count": len(presentations),
            "candidate_membership_checks": candidate_checks,
            "involution_checks": len(presentations),
            "common_support_checks": len(presentations),
            "blocker_private_checks": private_checks,
            "inert_exterior_checks": inert_checks,
        })
        totals["presentation_count"] += len(presentations)
        totals["candidate_membership_checks"] += candidate_checks
        totals["involution_checks"] += len(presentations)
        totals["common_support_checks"] += len(presentations)
        totals["blocker_private_checks"] += private_checks
        totals["inert_exterior_checks"] += inert_checks
    require(totals["presentation_count"] == 65814, totals)
    require(totals["candidate_membership_checks"] == 1050698, totals)
    return {"universe_rows": rows, **totals, "violation_count": 0}


def generator_uniqueness_audit(universe: tuple[int, ...], raw_edges: Family) -> dict:
    """Independent global proper-subfamily audit of both generating sides."""
    candidates = combination_subsets(universe)
    canonical = canonical_upward_basis(raw_edges)
    target_up = frozenset(candidate for candidate in candidates
                          if generated_by_basis(candidate, canonical))
    _, blockers = minimal_transversals_deletion_audit(universe, canonical)
    maxima = tuple(tuple(vertex for vertex in universe if vertex not in blocker)
                   for blocker in blockers)
    target_down = frozenset(candidates) - target_up
    upward_generators = []
    downward_generators = []

    for family in combination_subsets(candidates):
        upward = frozenset(candidate for candidate in candidates
                           if generated_by_basis(candidate, family))
        if upward == target_up:
            upward_generators.append(family)
            require(all(edge in family for edge in canonical),
                    (universe, raw_edges, family, canonical,
                     "every upward generator contains canonical basis"))
        downward = frozenset(candidate for candidate in candidates
                             if downward_generated(candidate, family))
        if downward == target_down:
            downward_generators.append(family)
            require(all(maximum in family for maximum in maxima),
                    (universe, raw_edges, family, maxima,
                     "every downward generator contains canonical maxima"))

    minimal_upward = [family for family in upward_generators
                      if not any(set(other) < set(family)
                                 for other in upward_generators)]
    minimal_downward = [family for family in downward_generators
                        if not any(set(other) < set(family)
                                   for other in downward_generators)]
    require(len(minimal_upward) == 1 and set(minimal_upward[0]) == set(canonical),
            (universe, raw_edges, minimal_upward, canonical,
             "unique minimal upward generator"))
    require(len(minimal_downward) == 1 and set(minimal_downward[0]) == set(maxima),
            (universe, raw_edges, minimal_downward, maxima,
             "unique minimal downward generator"))
    return {
        "universe": list(universe),
        "input": [list(edge) for edge in raw_edges],
        "canonical_basis": [list(edge) for edge in canonical],
        "minimal_blockers": [list(edge) for edge in blockers],
        "canonical_maxima": [list(edge) for edge in maxima],
        "upward_generating_family_count": len(upward_generators),
        "downward_generating_family_count": len(downward_generators),
        "unique_inclusion_minimal_upward_generator": True,
        "unique_inclusion_minimal_downward_generator": True,
    }


def abstract_example_audit() -> dict:
    universe = (1, 2, 3, 4)
    raw_edges = ((1, 2), (2, 3))
    audit = presentation_audit(universe, raw_edges)
    require(audit["canonical"] == raw_edges, audit)
    require(audit["minimal_blockers"] == ((2,), (1, 3)), audit)
    require(audit["maximal_nonmembers"] == ((1, 3, 4), (2, 4)), audit)
    require(len(audit["representing"]) == 6
            and len(audit["nonrepresenting"]) == 10, audit)
    require(support(audit["canonical"]) == (1, 2, 3), audit)
    uniqueness = generator_uniqueness_audit(universe, raw_edges)
    return {
        "canonical_basis": [list(edge) for edge in audit["canonical"]],
        "minimal_blockers": [list(edge) for edge in audit["minimal_blockers"]],
        "round_trip_returns_canonical_basis": True,
        "common_support": list(support(audit["canonical"])),
        "inert_vertices": [4],
        "representing_count": len(audit["representing"]),
        "nonrepresenting_count": len(audit["nonrepresenting"]),
        "generator_uniqueness": uniqueness,
    }


def degenerate_audits() -> dict:
    empty_basis = generator_uniqueness_audit((1, 2), ())
    empty_edge = generator_uniqueness_audit((1, 2), ((),))
    require(empty_basis["canonical_basis"] == []
            and empty_basis["minimal_blockers"] == [[]]
            and empty_basis["canonical_maxima"] == [[1, 2]], empty_basis)
    require(empty_edge["canonical_basis"] == [[]]
            and empty_edge["minimal_blockers"] == []
            and empty_edge["canonical_maxima"] == [], empty_edge)
    return {"empty_upward_basis": empty_basis,
            "empty_edge_basis": empty_edge}


def infinite_boundary_audit() -> dict:
    return {
        "scope": "Exact symbolic consequences on N; finite truncations are not used as proof.",
        "singletons_on_natural_numbers": {
            "upset": "all nonempty subsets",
            "every_member_contains_a_minimal_member": True,
            "minimal_basis": "{{n}: n>=1}",
            "minimal_basis_finite": False,
            "maximal_nonmembers": "{empty set}",
            "all_maximal_nonmembers_cofinite": False,
            "finite_two_sided_certificate": False,
        },
        "single_infinite_edge": {
            "upset": "{N}",
            "every_nonmember_contained_in_a_maximal_nonmember": True,
            "maximal_nonmembers": "{N minus {n}: n>=1}",
            "maximal_nonmembers_finite": False,
            "all_maximal_nonmembers_cofinite": True,
            "finite_two_sided_certificate": False,
        },
        "tail_hypergraph": {
            "upset": "all infinite subsets",
            "every_member_contains_a_minimal_member": False,
            "every_nonmember_contained_in_a_maximal_nonmember": False,
            "minimal_basis_empty_but_upset_nonempty": True,
            "maximal_nonmembers_empty_but_nonmembers_nonempty": True,
        },
        "infinite_raw_presentation_can_still_normalize_finitely": True,
        "arbitrary_infinite_sequence_decidability_claimed": False,
    }


def build_audit() -> dict:
    exhaustive = exhaustive_small_presentations_audit()
    return {
        "exhaustive_small_presentations": exhaustive,
        "abstract_example": abstract_example_audit(),
        "degenerate_cases": degenerate_audits(),
        "infinite_boundaries": infinite_boundary_audit(),
        "arbitrary_ground_set_proof_not_replaced_by_finite_audit": True,
        "no_gaussian_or_ballot_hypothesis_in_abstract_theorems": True,
        "violation_count": 0,
    }


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.finite-dual-certificate.witness.v1",
        "round": 41,
        "claim_ids": ["B01-T123", "B01-T124"],
        "claims": [
            "For an upward family in the power set of an arbitrary ground set, existence of a finite generator consisting of finite sets, finite complete finite minimal bases, finite complete cofinite maximal nonmembers, and a finite two-sided certificate are equivalent. The minimal members and complements of maximal nonmembers give the canonical pair; each is the unique inclusion-minimal generator on its side.",
            "The canonical representing and blocker bases are mutual minimal transversal families, have the same finite support, and satisfy a private-edge deletion criterion. The common support is forced in every upward generating representation and exterior vertices are inert. Singletons on N, the single infinite edge N, and the tail hypergraph separate objectwise minimalization, maximal cover, finiteness, and finite edge hypotheses.",
        ],
        "main_module": "src/typeb/transport/branch01_finite_dual_certificate.py",
        "independent_verifier": "测试/只读分支01第041轮有限对偶证书验证.py",
        "theorem": "文档/分支01/定理/有限上升集的规范对偶基与双侧证书判据.md",
        "previous_round_witness": "见证/运输/branch01-gaussian-nonrepresenting-downset.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Only elementary finite-input normalization and membership predicates are constructions. Exhaustive presentations, subset enumeration, transversal minimization, and generator-uniqueness searches are finite target audits. Infinite examples are symbolic consequences of proofs. No saved target, witness fitting, solver, Gaussian formula, or rank scan is used.",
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
    require(payload["schema"] == "typeb.branch01.finite-dual-certificate.witness.v1",
            "schema")
    require(payload["claim_ids"] == ["B01-T123", "B01-T124"]
            and payload["round"] == 41, "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_audit(), "witness replay")
    return {
        "status": "verified", "round": 41, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "presentation_count": payload["result"]["exhaustive_small_presentations"][
            "presentation_count"],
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
