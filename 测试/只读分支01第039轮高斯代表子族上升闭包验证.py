#!/usr/bin/env python3
"""Independent round-039 replay using only stdlib and Gaussian Pascal recurrence.

Normal construction imports no project module and reads no repository file.
Only --verify reads the unique witness after independently rebuilding it.
The round-037 q=3 positive omission remains corrected, never restored.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-gaussian-representing-upset.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "a451cc94e6ce50023faa5b147b2082513ef18ce1735a76ab2cb337321f86fd08"
AUDIT_Q = (2, 3)
AUDIT_M = tuple(range(1, 9))


class VerificationError(AssertionError):
    pass


def require(condition: bool, detail: object) -> None:
    if not condition:
        raise VerificationError(detail)


def ceil_fraction(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def q_power(q: int, exponent: int) -> Fraction:
    require(type(q) is int and q >= 2 and type(exponent) is int, (q, exponent))
    return Fraction(q ** exponent) if exponent >= 0 else Fraction(1, q ** (-exponent))


def ceil_log_q(value: Fraction, q: int) -> int:
    exponent = 0
    while q_power(q, exponent) < value:
        exponent += 1
    while q_power(q, exponent - 1) >= value:
        exponent -= 1
    return exponent


def product_lower_bound(q: int) -> Fraction:
    finite = Fraction(1)
    for j in range(1, 9):
        finite *= 1 - Fraction(1, q ** j)
    tail = 1 - Fraction(1, (q - 1) * q ** 8)
    require(0 < tail < 1 and 0 < finite < 1, (q, "product bound"))
    return finite * tail


def certified_margin(q: int) -> int:
    gamma = product_lower_bound(q)
    n = ceil_log_q(1 / gamma, q)
    if gamma * q_power(q, n) <= 1:
        n += 1
    require(gamma * q_power(q, n) > 1, (q, n))
    return n


def gaussian(q: int, n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n - 1, k - 1) + q ** k * gaussian(q, n - 1, k)


def ratio(q: int, m: int, d: int, r: int) -> Fraction:
    require(q >= 2 and 1 <= d <= m and r >= m, (q, m, d, r))
    return Fraction(gaussian(q, r, m), gaussian(q, r, m - d))


def models_at(q: int) -> tuple[str, ...]:
    require(q in AUDIT_Q, q)
    common = ("positive", "negative_height")
    if q == 2:
        old = common + ("delayed_attainer", "single_negative", "tied_substitutes",
                        "transient_terminal_tie")
    else:
        old = common + ("single_negative", "tied_substitutes")
    return old + ("infinite_tied_terminal",)


def domain_contains(model: str, d: int) -> bool:
    if model == "single_negative":
        return d == 2
    if model in ("tied_substitutes", "transient_terminal_tie"):
        return d in (1, 2)
    return d >= 1


def coefficient_at(q: int, d: int, model: str) -> Fraction:
    require(q in AUDIT_Q and type(d) is int and d >= 1, (q, d, model))
    if model == "positive":
        return Fraction(1) if d == 1 else q_power(q, d * (d - 1) - certified_margin(q))
    if model == "negative_height":
        return Fraction(1) if d == 1 else q_power(q, -d * d)
    if model == "delayed_attainer":
        require(q == 2, (q, model))
        if d == 1:
            return Fraction(1)
        if d == 2:
            return Fraction(5)
        return q_power(q, d * (d - 1) - 2)
    if model == "single_negative":
        require(d == 2, (q, d, model))
        return q_power(q, -3)
    if model == "tied_substitutes":
        require(d in (1, 2), (q, d, model))
        return Fraction(1) if d == 1 else q_power(q, 2)
    if model == "transient_terminal_tie":
        require(q == 2 and d in (1, 2), (q, d, model))
        return Fraction(1, 5) if d == 1 else Fraction(1)
    require(model == "infinite_tied_terminal", (q, d, model))
    if d == 1:
        return Fraction(1)
    if d == 2:
        return q_power(q, 2)
    return q_power(q, d * (d - 1) - 1)


def final_offset(q: int, d: int, model: str) -> int:
    coefficient = coefficient_at(q, d, model)
    exponent = ceil_log_q(coefficient, q)
    base = ceil_fraction(Fraction(exponent - d * d, d))
    critical_limit = q_power(q, d * (base + d))
    correction = int(coefficient == critical_limit and base + d < 0)
    return base + correction


def direct_fixed_rank(q: int, d: int, coefficient: Fraction, m: int) -> int:
    require(m >= d, (q, d, m))
    r = m
    while ratio(q, m, d, r) < coefficient:
        r += 1
    return r


def exact_onset(q: int, d: int, model: str) -> int:
    coefficient = coefficient_at(q, d, model)
    offset = final_offset(q, d, model)
    m = max(d, -offset)
    while direct_fixed_rank(q, d, coefficient, m) != 2 * m + offset:
        m += 1
        require(m <= 100, (q, d, model, "onset audit bound"))
    return m


def layer_seeds_for_model(model: str) -> tuple[int, ...]:
    """Deliberately replay the old fixed table to audit, not repair, its omission."""
    if model in ("positive", "negative_height"):
        return (1,)
    if model in ("delayed_attainer", "single_negative", "transient_terminal_tie"):
        return (2,)
    require(model == "tied_substitutes", model)
    return (1, 2)


def terminal_type_rule(model: str) -> str:
    if model == "positive":
        return "d=1 or d>=3; the infinite terminal set is recognized by final_offset=S"
    if model == "tied_substitutes":
        return "d in {1,2}"
    return "d=" + str(layer_seeds_for_model(model)[0])


def affine_data(model: str) -> tuple[int, int]:
    if model in ("positive", "negative_height", "tied_substitutes"):
        return -1, 1
    if model == "delayed_attainer":
        return 0, 4
    if model == "single_negative":
        return -3, 3
    require(model == "transient_terminal_tie", model)
    return -2, 2


def old_model_certificate(q: int, model: str) -> dict:
    """Independent reconstruction of the round-037 model-specific certificate."""
    offset, affine_onset = affine_data(model)
    layer_seeds = layer_seeds_for_model(model)
    for d in layer_seeds:
        require(final_offset(q, d, model) == offset, (q, model, d))
    if model == "positive":
        require(all(final_offset(q, d, model) == offset for d in (3, 4, 5)),
                (q, model, "infinite terminal rule"))
    margin = certified_margin(q)
    limit = max(margin, 1 - offset)
    exceptional, offsets = {}, {}
    for d in range(1, limit):
        if domain_contains(model, d):
            current = final_offset(q, d, model)
            offsets[d] = current
            require(current <= offset, (q, model, d, current, offset))
            require(current != offset or d == 1 or model == "positive"
                    or d in layer_seeds, (q, model, d, "terminal certificate"))
            if current < offset:
                exceptional[d] = exact_onset(q, d, model)
    purity = max([affine_onset, 1 - offset, *exceptional.values()])
    expected = 4 if model in ("delayed_attainer", "single_negative",
                              "transient_terminal_tie") else 2
    require(purity == expected, (q, model, purity))
    onsets = {d: exact_onset(q, d, model) for d in layer_seeds}
    onsets.update(exceptional)
    layers = []
    for b in layer_seeds:
        cutoff = max(purity, exact_onset(q, b, model))
        terminal_onsets = {}
        for d in range(1, cutoff + 1):
            if not domain_contains(model, d):
                continue
            current = final_offset(q, d, model)
            offsets[d] = current
            require(current <= offset, (q, model, d))
            if current == offset:
                require(model == "positive" or d in layer_seeds, (q, model, d))
                terminal_onsets[d] = exact_onset(q, d, model)
                onsets[d] = terminal_onsets[d]
        tail = max([purity, *terminal_onsets.values()])
        universe = tuple(d for d in range(1, cutoff + 1) if domain_contains(model, d))
        require(terminal_onsets and b in universe and tail >= cutoff,
                (q, model, b, cutoff, tail))
        layers.append({"earliest_terminal_type": b,
                       "minimal_family_cutoff": cutoff, "layer_tail_start": tail,
                       "universe_types": list(universe),
                       "terminal_onsets_in_universe":
                           {str(d): value for d, value in terminal_onsets.items()}})
    return {
        "q": q, "model": model, "offset": offset, "affine_onset": affine_onset,
        "certified_product_margin": margin, "terminal_type_limit": limit,
        "exceptional_exact_onsets": {str(d): value for d, value in exceptional.items()},
        "terminal_purity_start": purity, "layer_seeds": list(layer_seeds),
        "terminal_type_rule": terminal_type_rule(model),
        "universally_indispensable_types": ([] if model == "tied_substitutes"
                                             else [layer_seeds[0]]),
        "unscanned_positive_layers_are_empty_because_type_1_is_indispensable":
            model == "positive",
        "final_offsets": {str(d): value for d, value in sorted(offsets.items())},
        "exact_onsets": {str(d): value for d, value in sorted(onsets.items())},
        "layers": layers,
        "uses_rational_product_lower_bound_not_exact_infinite_product": True,
        "bounds_are_proof_derived_not_scan_fitted": True,
    }


def terminal_anchor_types(purity_start: int,
                          terminal_onsets: dict[int, int]) -> tuple[int, ...]:
    require(type(purity_start) is int and purity_start >= 1, purity_start)
    for d, onset in terminal_onsets.items():
        require(type(d) is int and 1 <= d <= purity_start
                and type(onset) is int and onset >= d, (d, onset, purity_start))
    return tuple(sorted(terminal_onsets))


def model_certificate(q: int, model: str) -> dict:
    require(model in models_at(q), (q, model))
    if model == "infinite_tied_terminal":
        old = {"offset": -1, "affine_onset": 1, "terminal_purity_start": 2}
    else:
        old = old_model_certificate(q, model)
    purity, offset = old["terminal_purity_start"], old["offset"]
    potential = {}
    for d in range(1, purity + 1):
        if domain_contains(model, d) and final_offset(q, d, model) == offset:
            potential[d] = exact_onset(q, d, model)
    anchors = terminal_anchor_types(purity, potential)
    require(anchors, (q, model, "no terminal anchor"))
    anchor_onsets = {d: potential[d] for d in anchors}
    cutoff = max([purity, *anchor_onsets.values()])
    universe = tuple(d for d in range(1, cutoff + 1) if domain_contains(model, d))
    terminal_onsets = {}
    for d in universe:
        current = final_offset(q, d, model)
        require(current <= offset, (q, model, d, current, offset))
        if current == offset:
            terminal_onsets[d] = exact_onset(q, d, model)
    tail = max([purity, *terminal_onsets.values()])
    require(tail >= cutoff, (q, model, tail, cutoff))
    if model == "infinite_tied_terminal":
        require(anchors == (1, 2) and cutoff == 2 and tail == 2,
                (q, model, anchors, cutoff, tail))
        require(all(final_offset(q, d, model) == -1 for d in range(1, 9)),
                (q, model, "infinite terminal rule"))
    return {
        "q": q, "model": model, "offset": offset,
        "affine_onset": old["affine_onset"], "terminal_purity_start": purity,
        "terminal_anchor_types": list(anchors),
        "terminal_anchor_exact_onsets": {str(d): anchor_onsets[d] for d in anchors},
        "unified_universe_cutoff": cutoff, "unified_universe": list(universe),
        "terminal_onsets_in_universe": {str(d): value
                                         for d, value in terminal_onsets.items()},
        "unified_tail_start": tail,
        "terminal_type_set_is_infinite": model in ("positive", "infinite_tied_terminal"),
        "bounds_are_proof_derived_not_scan_fitted": True,
    }


def certified_rank(certificate: dict, m: int) -> int:
    require(type(m) is int and m >= 1, m)
    model = certificate["model"]
    if model in ("positive", "negative_height", "tied_substitutes",
                 "infinite_tied_terminal"):
        return 2 * m - 1
    if model == "delayed_attainer":
        return 2 * m if m >= 4 else 2 * m - 1
    if model == "single_negative":
        return 2 * m - 3 if m >= 3 else m
    require(model == "transient_terminal_tie", model)
    return 1 if m == 1 else 2 * m - 2


def active_coefficients(q: int, m: int, model: str,
                        selected: tuple[int, ...] | None = None) -> dict[int, Fraction]:
    require(type(m) is int and m >= 1, m)
    if selected is None:
        if model == "single_negative":
            selected = (2,)
        elif model in ("tied_substitutes", "transient_terminal_tie"):
            selected = (1, 2)
        else:
            selected = tuple(range(1, m + 1))
    return {d: coefficient_at(q, d, model) for d in selected
            if domain_contains(model, d) and d <= m}


def direct_family_rank_audit(q: int, m: int, model: str,
                             selected_types: tuple[int, ...] | None = None) -> int:
    coefficients = active_coefficients(q, m, model, selected_types)
    return max([m, *(direct_fixed_rank(q, d, coefficient, m)
                     for d, coefficient in coefficients.items())])


def direct_attainers_audit(q: int, m: int, model: str) -> tuple[int, ...]:
    coefficients = active_coefficients(q, m, model)
    full = direct_family_rank_audit(q, m, model)
    if full == m:
        return ()
    return tuple(d for d, coefficient in sorted(coefficients.items())
                 if direct_fixed_rank(q, d, coefficient, m) == full)


def direct_minimal_transversals_audit(
        universe: tuple[int, ...], terminal_types: tuple[int, ...],
        constraints: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    """Independent all-subsets test; no size-pruning construction is reused."""
    admissible = []
    terminal = set(terminal_types)
    edges = [set(edge) for edge in constraints]
    for mask in range(1, 1 << len(universe)):
        candidate = tuple(universe[i] for i in range(len(universe)) if mask & (1 << i))
        chosen = set(candidate)
        if chosen & terminal and all(chosen & edge for edge in edges):
            admissible.append(candidate)
    return [candidate for candidate in admissible
            if not any(set(other) < set(candidate) for other in admissible)]


def unified_constraints_audit(q: int, model: str,
                              certificate: dict) -> list[tuple[int, ...]]:
    universe = set(certificate["unified_universe"])
    constraints = []
    for m in range(1, certificate["unified_tail_start"]):
        if direct_family_rank_audit(q, m, model) > m:
            edge = tuple(d for d in direct_attainers_audit(q, m, model) if d in universe)
            require(edge, (q, model, m, "empty unified edge"))
            constraints.append(edge)
    return constraints


def all_subsets(universe: tuple[int, ...]) -> list[tuple[int, ...]]:
    return [tuple(universe[i] for i in range(len(universe)) if mask & (1 << i))
            for mask in range(1 << len(universe))]


def generated_by_basis(candidate: tuple[int, ...],
                       basis: tuple[tuple[int, ...], ...] | list[tuple[int, ...]]) -> bool:
    return any(set(family).issubset(candidate) for family in basis)


def terminal_transversal(candidate: tuple[int, ...], terminal_types: tuple[int, ...],
                         constraints: list[tuple[int, ...]]) -> bool:
    terminal_hit = any(d in terminal_types for d in candidate)
    return terminal_hit and all(any(d in edge for d in candidate)
                                for edge in constraints)


def independent_generating_collections_audit(
        universe: tuple[int, ...], edges: tuple[tuple[int, ...], ...]) -> dict:
    """Enumerate collections by cardinality and test one-element deletion."""
    candidates = all_subsets(universe)
    representing = tuple(candidate for candidate in candidates if all(
        any(d in edge for d in candidate) for edge in edges))
    minimal = tuple(candidate for candidate in representing
                    if not any(set(other) < set(candidate)
                               for other in representing))
    generating = []
    for size in range(len(representing) + 1):
        for collection in itertools.combinations(representing, size):
            if all(any(set(family) <= set(candidate) for family in collection)
                   for candidate in representing):
                generating.append(collection)
    inclusion_minimal = []
    for collection in generating:
        deletion_generates = False
        for index in range(len(collection)):
            reduced = collection[:index] + collection[index + 1:]
            if all(any(set(family) <= set(candidate) for family in reduced)
                   for candidate in representing):
                deletion_generates = True
        if not deletion_generates:
            inclusion_minimal.append(collection)
    require(minimal == ((1, 2), (2, 3)), minimal)
    require(len(representing) == 6 and len(generating) == 16,
            (representing, generating))
    require(inclusion_minimal == [minimal], inclusion_minimal)
    return {
        "universe": list(universe),
        "edges": [list(edge) for edge in edges],
        "minimal_basis": [list(family) for family in minimal],
        "representing_subfamily_count": len(representing),
        "generating_collection_count": len(generating),
        "inclusion_minimal_generating_sets": [
            [list(family) for family in collection]
            for collection in inclusion_minimal],
        "minimum_representing_cardinality": 2,
        "irrelevant_exterior_type_in_finite_universe": 4,
    }


def independent_tail_counterexample_audit() -> dict:
    checks = 0
    for candidate in all_subsets(tuple(range(1, 7))):
        n = max(candidate, default=0) + 1
        require(all(d < n for d in candidate), (candidate, n))
        require(not any(d >= n for d in candidate), (candidate, n))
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
    subset_candidate_checks = basis_containment_checks = 0
    direct_rank_order_checks = representing_subset_count = 0
    minimum_cardinality_checks = exterior_extension_checks = 0
    exterior_rank_order_checks = 0
    for q in AUDIT_Q:
        for model in models_at(q):
            certificate = model_certificate(q, model)
            universe = tuple(certificate["unified_universe"])
            terminal_types = tuple(d for d in universe
                                   if final_offset(q, d, model) == certificate["offset"])
            constraints = unified_constraints_audit(q, model, certificate)
            basis = tuple(direct_minimal_transversals_audit(
                universe, terminal_types, constraints))
            require(basis, (q, model, "empty basis"))
            full_ranks = {m: direct_family_rank_audit(q, m, model) for m in AUDIT_M}
            cutoff = certificate["unified_universe_cutoff"]
            exterior = next((d for d in range(cutoff + 1, cutoff + 9)
                             if domain_contains(model, d)), None)
            minimum = min(len(family) for family in basis)
            minimum_families = [family for family in basis if len(family) == minimum]
            candidate_rows = []
            model_representing_count = model_extension_count = 0
            for candidate in all_subsets(universe):
                admissible = terminal_transversal(candidate, terminal_types, constraints)
                generated = generated_by_basis(candidate, basis)
                subset_candidate_checks += 1
                basis_containment_checks += 1
                require(admissible == generated,
                        (q, model, candidate, admissible, generated))
                contained = [family for family in basis
                             if set(family).issubset(candidate)]
                direct_matches = True
                for m in AUDIT_M:
                    actual = direct_family_rank_audit(q, m, model, candidate)
                    direct_matches = direct_matches and actual == full_ranks[m]
                    direct_rank_order_checks += 1
                require(direct_matches == admissible,
                        (q, model, candidate, direct_matches, admissible))
                if admissible:
                    model_representing_count += 1
                    representing_subset_count += 1
                    require(contained, (q, model, candidate))
                    if len(candidate) == minimum:
                        minimum_cardinality_checks += 1
                        require(candidate in minimum_families,
                                (q, model, candidate, minimum_families))
                    if exterior is not None:
                        extended = tuple(sorted(candidate + (exterior,)))
                        require(generated_by_basis(extended, basis), extended)
                        for m in AUDIT_M:
                            actual = direct_family_rank_audit(q, m, model, extended)
                            require(actual == full_ranks[m],
                                    (q, model, extended, m, actual, full_ranks[m]))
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
                require(basis == ((1,), (2,)), (q, model, basis))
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
    abstract = independent_generating_collections_audit(
        (1, 2, 3, 4), ((2,), (1, 3)))
    tail = independent_tail_counterexample_audit()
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


def canonical_bytes(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode()


def canonical_sha256(value: object) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.representing-upset.independent-audit.v1",
            "round": 39, "claim_ids": ["B01-T119", "B01-T120"],
            "result": build_model_audit()}


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.representing-upset.witness.v1",
            "schema")
    require(payload["round"] == 39 and payload["claim_ids"] == ["B01-T119", "B01-T120"],
            "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    result = build_model_audit()
    require(payload["result"] == result, "independent semantic replay")
    return {"status": "verified", "round": 39,
            "witness": str(path.relative_to(ROOT)),
            "result_sha256": canonical_sha256(result),
            "counts": {key: value for key, value in result.items()
                       if isinstance(value, int) and key.endswith("checks")}}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    args = parser.parse_args()
    require(args.verify != args.audit_json, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
