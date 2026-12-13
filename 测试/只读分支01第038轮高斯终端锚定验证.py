#!/usr/bin/env python3
"""Independent round-038 replay using only stdlib and Gaussian Pascal recurrence.

Normal construction imports no project module and reads no repository file.
Only --verify reads the unique witness after independently rebuilding it.
The round-037 omission is reconstructed as an erratum, not copied as a target.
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
WITNESS = ROOT / "见证/运输/branch01-gaussian-terminal-anchor.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "ea88e3084f6f1b0801f7f171e4c4cb563ccf1bcd730c4d5670e6a6b5f1178933"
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


@lru_cache(maxsize=None)
def product_lower_bound(q: int) -> Fraction:
    finite = Fraction(1)
    for j in range(1, 9):
        finite *= 1 - Fraction(1, q ** j)
    tail = 1 - Fraction(1, (q - 1) * q ** 8)
    require(0 < tail < 1 and 0 < finite < 1, (q, "product bound"))
    return finite * tail


@lru_cache(maxsize=None)
def certified_margin(q: int) -> int:
    gamma = product_lower_bound(q)
    n = ceil_log_q(1 / gamma, q)
    if gamma * q_power(q, n) <= 1:
        n += 1
    require(gamma * q_power(q, n) > 1, (q, n))
    return n


@lru_cache(maxsize=None)
def gaussian(q: int, n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(q, n - 1, k - 1) + q ** k * gaussian(q, n - 1, k)


@lru_cache(maxsize=None)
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


@lru_cache(maxsize=None)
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


def direct_private_orders_audit(q: int, model: str, selected: tuple[int, ...],
                                last_order: int) -> dict[int, list[int]]:
    answer = {d: [] for d in selected}
    for m in range(1, last_order + 1):
        edge = set(direct_attainers_audit(q, m, model))
        for d in selected:
            if set(selected) & edge == {d}:
                answer[d].append(m)
    return answer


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


def legacy_classification(q: int, model: str) -> tuple[
        list[tuple[int, ...]], dict[int, list[tuple[int, ...]]]]:
    """Rebuild the actual old layer outputs independently, including omissions."""
    certificate = old_model_certificate(q, model)
    global_minimal: list[tuple[int, ...]] = []
    layer_map: dict[int, list[tuple[int, ...]]] = {}
    for layer in certificate["layers"]:
        b = layer["earliest_terminal_type"]
        universe = tuple(layer["universe_types"])
        terminal_types = tuple(d for d in universe
                               if final_offset(q, d, model) == certificate["offset"])
        terminal_set = set(terminal_types)
        constraints = []
        for m in range(1, layer["layer_tail_start"]):
            if direct_family_rank_audit(q, m, model) > m:
                edge = tuple(d for d in direct_attainers_audit(q, m, model)
                             if d in universe)
                require(edge, (q, model, b, m, "old empty edge"))
                constraints.append(edge)
        all_minimal = direct_minimal_transversals_audit(
            universe, terminal_types, constraints)
        selected = [candidate for candidate in all_minimal
                    if min(set(candidate) & terminal_set) == b]
        require(selected, (q, model, b, "old empty layer"))
        global_minimal.extend(selected)
        layer_map[b] = selected
    return global_minimal, layer_map


def build_model_audit() -> dict:
    certificates, rank_rows, unified_rows, infinite_rows = [], [], [], []
    discrepancy_rows = []
    direct_rank_checks = direct_attainer_checks = terminal_purity_checks = 0
    terminal_anchor_checks = unified_hitting_set_checks = 0
    selected_rank_checks = terminal_tail_checks = 0
    private_order_checks = deletion_failure_checks = antichain_checks = 0
    cross_round_global_checks = cross_round_layer_checks = 0
    cross_round_global_matches = 0

    for q in AUDIT_Q:
        for model in models_at(q):
            certificate = model_certificate(q, model)
            certificates.append(certificate)
            purity = certificate["terminal_purity_start"]
            tail = certificate["unified_tail_start"]
            universe = tuple(certificate["unified_universe"])
            anchors = tuple(certificate["terminal_anchor_types"])
            terminal_types = tuple(
                d for d in universe if final_offset(q, d, model) == certificate["offset"])
            require(set(anchors) <= set(terminal_types),
                    (q, model, anchors, terminal_types))

            for m in AUDIT_M:
                rank = certified_rank(certificate, m)
                direct = direct_family_rank_audit(q, m, model)
                attainers = direct_attainers_audit(q, m, model)
                require(direct == rank, (q, model, m, direct, rank))
                require((rank > m) == bool(attainers),
                        (q, model, m, rank, attainers))
                direct_rank_checks += 1
                direct_attainer_checks += 1
                if m >= purity:
                    expected = tuple(
                        d for d in range(1, m + 1)
                        if domain_contains(model, d)
                        and final_offset(q, d, model) == certificate["offset"]
                        and exact_onset(q, d, model) <= m)
                    require(attainers == expected,
                            (q, model, m, attainers, expected))
                    terminal_purity_checks += 1
                if m >= tail:
                    for c in terminal_types:
                        if exact_onset(q, c, model) <= m:
                            single = direct_family_rank_audit(q, m, model, (c,))
                            require(single == direct,
                                    (q, model, m, c, single, direct, "tail"))
                            terminal_tail_checks += 1
                rank_rows.append({
                    "q": q, "model": model, "m": m,
                    "certified_rank": rank, "direct_rank": direct,
                    "nonbaseline_attainers": list(attainers),
                    "terminal_pure": m >= purity,
                    "inside_unified_tail": m >= tail,
                })

            require(direct_family_rank_audit(q, purity, model) > purity,
                    (q, model, purity, "baseline anchor order"))
            actual_anchor_edge = tuple(
                d for d in direct_attainers_audit(q, purity, model) if d in anchors)
            require(actual_anchor_edge, (q, model, purity, "empty anchor edge"))
            terminal_anchor_checks += 1

            constraints = unified_constraints_audit(q, model, certificate)
            minimal = direct_minimal_transversals_audit(
                universe, terminal_types, constraints)
            require(minimal, (q, model, "empty unified classification"))
            layers: dict[int, list[tuple[int, ...]]] = {}
            for family in minimal:
                chosen = set(family)
                require(chosen <= set(universe) and chosen & set(anchors),
                        (q, model, family, "terminal anchor"))
                require(chosen & set(terminal_types),
                        (q, model, family, "no terminal type"))
                require(all(chosen & set(edge) for edge in constraints),
                        (q, model, family, "hitting failure"))
                unified_hitting_set_checks += len(constraints)
                terminal_anchor_checks += 1
                for m in AUDIT_M:
                    selected_rank = direct_family_rank_audit(q, m, model, family)
                    require(selected_rank == direct_family_rank_audit(q, m, model),
                            (q, model, family, m, "representation"))
                    selected_rank_checks += 1
                private = direct_private_orders_audit(q, model, family, tail)
                for d, orders in private.items():
                    require(orders, (q, model, family, d, "no private order"))
                    first = orders[0]
                    deleted = tuple(x for x in family if x != d)
                    require(direct_family_rank_audit(q, first, model, deleted)
                            < direct_family_rank_audit(q, first, model),
                            (q, model, family, d, first, "deletion"))
                    private_order_checks += 1
                    deletion_failure_checks += 1
                b = min(chosen & set(terminal_types))
                require(b in anchors, (q, model, family, b, "nonanchor layer"))
                layers.setdefault(b, []).append(family)

            for i, left in enumerate(minimal):
                for right in minimal[i + 1:]:
                    require(not set(left) < set(right)
                            and not set(right) < set(left),
                            (q, model, left, right, "antichain"))
                    antichain_checks += 1
            n = len(universe)
            sperner_bound = math.comb(n, n // 2)
            require(len(minimal) <= sperner_bound,
                    (q, model, len(minimal), sperner_bound))

            layer_rows = [{"least_terminal_type": b,
                           "minimal_families": [list(x) for x in families]}
                          for b, families in sorted(layers.items())]
            cross_round_global = None
            if model != "infinite_tied_terminal":
                expected_global, expected_layers = legacy_classification(q, model)
                cross_round_global = minimal == expected_global
                cross_round_global_checks += 1
                if cross_round_global:
                    cross_round_global_matches += 1
                for b in sorted(expected_layers):
                    require(b in layers, (q, model, b, "old layer not recovered"))
                    require(layers[b] == expected_layers[b],
                            (q, model, b, layers[b], expected_layers[b],
                             "layer cross-round"))
                    cross_round_layer_checks += 1
                missing_layers = sorted(set(layers) - set(expected_layers))
                if not cross_round_global or missing_layers:
                    require(q == 3 and model == "positive"
                            and minimal == [(1,), (2,)]
                            and expected_global == [(1,)]
                            and missing_layers == [2],
                            (q, model, minimal, expected_global, missing_layers,
                             "unclassified cross-round discrepancy"))
                    discrepancy_rows.append({
                        "q": 3, "model": "positive",
                        "coefficients": {"1": "1", "2": "3"},
                        "final_offsets": {"1": -1, "2": -1},
                        "exact_onsets": {"1": 1, "2": 2},
                        "round037_global_output": [[1]],
                        "complete_global_output": [[1], [2]],
                        "missing_least_terminal_layer": 2,
                        "round037_common_indispensable_claim": [1],
                        "correct_common_indispensable_types": [],
                        "reason": "At q=3, type 2 is terminal and singleton {2} represents all orders; the fixed layer-seed table omitted b=2.",
                        "general_layering_theorem_affected": False,
                        "round037_witness_overwritten": False,
                    })

            unified_rows.append({
                "q": q, "model": model,
                "terminal_anchors": list(anchors),
                "actual_anchor_edge_at_purity_start": list(actual_anchor_edge),
                "unified_universe": list(universe),
                "unified_tail_start": tail,
                "terminal_types_in_universe": list(terminal_types),
                "finite_constraints": [list(x) for x in constraints],
                "all_inclusion_minimal_representing_subfamilies":
                    [list(x) for x in minimal],
                "recovered_layers": layer_rows,
                "nonempty_layer_count": len(layers),
                "sperner_bound": sperner_bound,
                "antichain_verified": True,
                "matches_round037_global_classification": cross_round_global,
                "matches_round037_layer_classification": cross_round_global,
            })

            if model == "infinite_tied_terminal":
                require(minimal == [(1,), (2,)],
                        (q, model, minimal, "infinite terminal model"))
                offsets = {d: final_offset(q, d, model) for d in range(1, 9)}
                onsets = {d: exact_onset(q, d, model) for d in range(1, 9)}
                require(all(value == -1 for value in offsets.values()),
                        (q, model, offsets))
                require(onsets[1] == 1 and onsets[2] == 2,
                        (q, model, onsets))
                require(direct_attainers_audit(q, 2, model) == (1, 2),
                        (q, model, "second-order tie"))
                infinite_rows.append({
                    "q": q, "model": model,
                    "checked_terminal_offsets": {str(d): value
                                                  for d, value in offsets.items()},
                    "integer_audit_exact_onsets": {str(d): value
                                                    for d, value in onsets.items()},
                    "late_integer_onsets_are_not_a_real_q_theorem": True,
                    "all_minimal_families": [[1], [2]],
                    "terminal_type_set": "all positive integers (proved symbolically)",
                    "common_indispensable_type": None,
                    "finite_window_is_not_the_finitude_proof": True,
                })

    require(len(certificates) == 12 and len(rank_rows) == 96,
            (len(certificates), len(rank_rows)))
    require(len(unified_rows) == 12 and len(infinite_rows) == 2,
            (len(unified_rows), len(infinite_rows)))
    require(cross_round_global_checks == 10 and cross_round_layer_checks == 12,
            (cross_round_global_checks, cross_round_layer_checks))
    require(cross_round_global_matches == 9 and len(discrepancy_rows) == 1,
            (cross_round_global_matches, len(discrepancy_rows)))
    require(private_order_checks == deletion_failure_checks,
            (private_order_checks, deletion_failure_checks))
    return {
        "model_certificates": certificates,
        "direct_rank_checks": direct_rank_checks,
        "direct_attainer_checks": direct_attainer_checks,
        "terminal_purity_checks": terminal_purity_checks,
        "terminal_anchor_checks": terminal_anchor_checks,
        "unified_hitting_set_checks": unified_hitting_set_checks,
        "selected_subfamily_rank_checks": selected_rank_checks,
        "terminal_tail_checks": terminal_tail_checks,
        "private_order_checks": private_order_checks,
        "deletion_failure_checks": deletion_failure_checks,
        "antichain_checks": antichain_checks,
        "cross_round_global_checks": cross_round_global_checks,
        "cross_round_global_matches": cross_round_global_matches,
        "cross_round_layer_checks": cross_round_layer_checks,
        "rank_replays": rank_rows,
        "unified_finite_kernel_replays": unified_rows,
        "infinite_terminal_type_replays": infinite_rows,
        "round037_model_specific_errata": discrepancy_rows,
        "scope": {
            "mathematical_q": "real q > 1",
            "executable_q": "integer q >= 2 with exact rational arithmetic",
            "every_representing_subfamily_contains_a_terminal_anchor": True,
            "every_minimal_subfamily_lies_in_one_explicit_finite_universe": True,
            "minimal_subfamilies_form_a_finite_sperner_antichain": True,
            "single_finite_hypergraph_classifies_all_minimal_subfamilies": True,
            "round037_general_layering_theorem_remains_valid": True,
            "round037_fixed_layer_seed_table_is_complete_for_all_audit_models": False,
            "round037_witness_or_module_overwritten": False,
            "infinite_terminal_types_imply_infinitely_many_minimal_families": False,
            "uniform_decision_algorithm_for_arbitrary_coefficients": False,
            "non_affine_eventual_rank_classified": False,
            "arbitrary_infinite_coefficient_sequence_classified": False,
            "original_problem_solved": False,
        },
        "violations": 0,
    }


def canonical_sha256(value: object) -> str:
    raw = json.dumps(value, ensure_ascii=False, sort_keys=True,
                     separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.terminal-anchor.audit.v1",
            "round": 38, "result": build_model_audit()}


def verify_witness(path: Path = WITNESS) -> dict:
    independent = build_model_audit()
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.terminal-anchor.witness.v1",
            "schema")
    require(payload["round"] == 38 and
            payload["claim_ids"] == ["B01-T117", "B01-T118"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == independent, "independent witness replay")
    return {"status": "verified", "round": 38, "claim_ids": payload["claim_ids"],
            "witness": str(path.relative_to(ROOT)),
            "result_sha256": canonical_sha256(independent),
            "independent_standard_library_replay": True}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--audit-json", action="store_true")
    parser.add_argument("--witness", type=Path, default=WITNESS)
    args = parser.parse_args()
    require(args.verify != args.audit_json, "choose exactly one operation")
    if args.audit_json:
        print(json.dumps(audit_payload(), ensure_ascii=False, indent=2, sort_keys=True))
    else:
        print(json.dumps(verify_witness(args.witness), ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
