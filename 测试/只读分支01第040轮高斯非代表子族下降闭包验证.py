#!/usr/bin/env python3
"""Independent round-040 replay using only stdlib and Gaussian Pascal recurrence.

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
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/branch01-gaussian-nonrepresenting-downset.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "2e7fe22f68f66502a3c8962bad2300110c8d8925e9f13528ad27b78dd3cd1e22"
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


def blocks_every_edge(candidate: tuple[int, ...],
                      basis: tuple[tuple[int, ...], ...]) -> bool:
    return all(any(d in edge for d in candidate) for edge in basis)


def minimal_blockers_deletion_audit(
        universe: tuple[int, ...], basis: tuple[tuple[int, ...], ...]) -> dict:
    """Independent cardinality combinations and one-element deletion minimality."""
    blockers = []
    for size in range(len(universe) + 1):
        for candidate in itertools.combinations(universe, size):
            if blocks_every_edge(candidate, basis):
                blockers.append(candidate)
    minimal = []
    for blocker in blockers:
        deletion_fails = True
        for index in range(len(blocker)):
            reduced = blocker[:index] + blocker[index + 1:]
            if blocks_every_edge(reduced, basis):
                deletion_fails = False
        if deletion_fails:
            minimal.append(blocker)
    minimal = tuple(sorted(minimal, key=lambda family: (len(family), family)))
    vertex_union = set().union(*(set(edge) for edge in basis)) if basis else set()
    for blocker in minimal:
        require(set(blocker).issubset(vertex_union), (blocker, vertex_union))
    require(not any(set(left) < set(right) for left in minimal for right in minimal),
            minimal)
    return {"candidates": all_subsets(universe), "blockers": tuple(blockers),
            "minimal": minimal, "vertex_union": vertex_union}


def finite_dual_structure_audit(
        universe: tuple[int, ...], basis: tuple[tuple[int, ...], ...]) -> dict:
    blocker_data = minimal_blockers_deletion_audit(universe, basis)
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
            (universe, basis, maximal, inclusion_maximal))
    for candidate in candidates:
        chosen = set(candidate)
        complement = tuple(d for d in universe if d not in chosen)
        complement_blocks = blocks_every_edge(complement, basis)
        dual_certificate = any(not chosen.intersection(blocker) for blocker in minimal)
        covered = any(chosen.issubset(maximum) for maximum in maximal)
        is_representing = candidate in representing
        require(complement_blocks == (not is_representing), candidate)
        require(dual_certificate == (not is_representing), candidate)
        require(covered == (not is_representing), candidate)
    transversal_number = min(map(len, minimal)) if minimal else None
    maximum_cardinality = max(map(len, nonrepresenting)) if nonrepresenting else None
    if maximum_cardinality is not None:
        require(maximum_cardinality == len(universe) - transversal_number,
                (maximum_cardinality, transversal_number))
        largest = tuple(candidate for candidate in nonrepresenting
                        if len(candidate) == maximum_cardinality)
        expected = tuple(maximum for maximum in maximal
                         if len(maximum) == maximum_cardinality)
        require(set(largest) == set(expected), (largest, expected))
    else:
        largest = ()
        require(not maximal and transversal_number is None, (maximal, minimal))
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
            terminal_types = tuple(d for d in universe
                                   if final_offset(q, d, model) == certificate["offset"])
            constraints = unified_constraints_audit(q, model, certificate)
            basis = tuple(direct_minimal_transversals_audit(
                universe, terminal_types, constraints))
            require(basis and all(basis), (q, model, basis))
            blocker_data = minimal_blockers_deletion_audit(universe, basis)
            blockers = blocker_data["minimal"]
            blocker_candidate_checks += len(blocker_data["candidates"])
            maximal = tuple(tuple(d for d in universe if d not in blocker)
                            for blocker in blockers)
            require(len(blockers) <= math.comb(len(universe), len(universe) // 2),
                    (q, model, blockers))
            full_ranks = {m: direct_family_rank_audit(q, m, model) for m in AUDIT_M}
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
                admissible = terminal_transversal(candidate, terminal_types, constraints)
                generated = generated_by_basis(candidate, basis)
                contained = [family for family in basis
                             if set(family).issubset(chosen)]
                complement = tuple(d for d in universe if d not in chosen)
                complement_blocks = blocks_every_edge(complement, basis)
                disjoint_blockers = [blocker for blocker in blockers
                                     if not chosen.intersection(blocker)]
                containing_maxima = [family for family in maximal
                                     if chosen.issubset(family)]
                subset_candidate_checks += 1
                basis_containment_checks += 1
                complement_blocking_checks += 1
                dual_certificate_checks += 1
                maximal_cover_checks += 1
                require(admissible == generated, (q, model, candidate))
                require(complement_blocks == (not admissible), (q, model, candidate))
                require(bool(disjoint_blockers) == (not admissible),
                        (q, model, candidate))
                require(bool(containing_maxima) == (not admissible),
                        (q, model, candidate))
                direct_matches = True
                for m in AUDIT_M:
                    actual = direct_family_rank_audit(q, m, model, candidate)
                    direct_matches = direct_matches and actual == full_ranks[m]
                    direct_rank_order_checks += 1
                require(direct_matches == admissible, (q, model, candidate))
                if admissible:
                    model_representing_count += 1
                    representing_subset_count += 1
                else:
                    model_nonrepresenting_count += 1
                    nonrepresenting_subset_count += 1
                    if len(candidate) == maximum_cardinality:
                        maximum_cardinality_checks += 1
                        require(candidate in maximum_families,
                                (q, model, candidate, maximum_families))
                if exterior is not None:
                    extended = tuple(sorted(candidate + (exterior,)))
                    require(generated_by_basis(extended, basis) == admissible,
                            (q, model, extended))
                    require(bool([b for b in blockers
                                  if not set(extended).intersection(b)])
                            == (not admissible), (q, model, extended))
                    extended_window_matches = True
                    for m in AUDIT_M:
                        actual = direct_family_rank_audit(q, m, model, extended)
                        matches = actual == full_ranks[m]
                        extended_window_matches = extended_window_matches and matches
                        if admissible:
                            require(matches, (q, model, extended, m, actual,
                                              full_ranks[m]))
                        exterior_rank_order_checks += 1
                    require(extended_window_matches == admissible,
                            (q, model, extended, extended_window_matches, admissible))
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
                        (q, model, basis, blockers))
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


def canonical_bytes(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode()


def canonical_sha256(value: object) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.nonrepresenting-downset.independent-audit.v1",
            "round": 40, "claim_ids": ["B01-T121", "B01-T122"],
            "result": build_model_audit()}


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.nonrepresenting-downset.witness.v1",
            "schema")
    require(payload["round"] == 40 and payload["claim_ids"] == ["B01-T121", "B01-T122"],
            "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    result = build_model_audit()
    require(payload["result"] == result, "independent semantic replay")
    return {"status": "verified", "round": 40,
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
