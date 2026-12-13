#!/usr/bin/env python3
"""Independent round-037 replay using only stdlib and Gaussian Pascal recurrence.

Normal construction imports no project module and reads no repository file.
Only --verify reads the unique witness after independently rebuilding it.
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
WITNESS = ROOT / "见证/运输/branch01-gaussian-minimal-transversal.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "afb3c38a3ca36fb61b843b5ba696c6ff2e1ae72c2cad0619b82be833828cd00d"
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
        return common + ("delayed_attainer", "single_negative", "tied_substitutes",
                         "transient_terminal_tie")
    return common + ("single_negative", "tied_substitutes")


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
    require(model == "transient_terminal_tie" and q == 2 and d in (1, 2),
            (q, d, model))
    return Fraction(1, 5) if d == 1 else Fraction(1)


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


def model_certificate(q: int, model: str) -> dict:
    offset, affine_onset = affine_data(model)
    layer_seeds = layer_seeds_for_model(model)
    for d in layer_seeds:
        require(final_offset(q, d, model) == offset, (q, model, d))
    if model == "positive":
        require(all(final_offset(q, d, model) == offset for d in (3, 4, 5)),
                (q, model, "infinite terminal rule"))
    margin = certified_margin(q)
    limit = max(margin, 1 - offset)
    exceptional = {}
    offsets = {}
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


def certified_rank(certificate: dict, m: int) -> int:
    model = certificate["model"]
    if model in ("positive", "negative_height", "tied_substitutes"):
        return 2 * m - 1
    if model == "delayed_attainer":
        return 2 * m if m >= 4 else 2 * m - 1
    if model == "single_negative":
        return 2 * m - 3 if m >= 3 else m
    require(model == "transient_terminal_tie", model)
    return 1 if m == 1 else 2 * m - 2


def active_coefficients(q: int, m: int, model: str,
                        selected: tuple[int, ...] | None = None) -> dict[int, Fraction]:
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
                             selected: tuple[int, ...] | None = None) -> int:
    coefficients = active_coefficients(q, m, model, selected)
    return max([m, *(direct_fixed_rank(q, d, coefficient, m)
                     for d, coefficient in coefficients.items())])


def direct_attainers_audit(q: int, m: int, model: str) -> tuple[int, ...]:
    coefficients = active_coefficients(q, m, model)
    full = direct_family_rank_audit(q, m, model)
    if full == m:
        return ()
    return tuple(d for d, coefficient in sorted(coefficients.items())
                 if direct_fixed_rank(q, d, coefficient, m) == full)


def direct_minimal_transversals_audit(universe: tuple[int, ...],
                                      terminal_types: tuple[int, ...],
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


def abstract_counterexample_rank(selected: tuple[int, ...], m: int) -> int:
    values = [m]
    if 1 in selected:
        values.append(1 if m == 1 else 2 * m)
    values.extend(2 * d if d == m else m for d in selected if 2 <= d <= m)
    return max(values)


def build_model_audit() -> dict:
    certificates, rank_rows, layer_rows, global_rows, transient_rows = [], [], [], [], []
    direct_rank_checks = direct_attainer_checks = terminal_purity_checks = 0
    nonmaximal_terminal_attainers = hitting_set_checks = private_order_checks = 0
    deletion_failure_checks = selected_rank_checks = 0
    for q in AUDIT_Q:
        for model in models_at(q):
            certificate = model_certificate(q, model)
            certificates.append(certificate)
            seeds = tuple(certificate["layer_seeds"])
            purity = certificate["terminal_purity_start"]
            affine_terminal = max(certificate["affine_onset"], 1 - certificate["offset"])
            observed = {}
            for m in AUDIT_M:
                rank = certified_rank(certificate, m)
                direct = direct_family_rank_audit(q, m, model)
                attainers = direct_attainers_audit(q, m, model)
                observed[m] = attainers
                require(rank == direct and ((rank > m) == bool(attainers)),
                        (q, model, m, rank, direct, attainers))
                direct_rank_checks += 1
                direct_attainer_checks += 1
                for d in attainers:
                    offset = final_offset(q, d, model)
                    require(offset <= certificate["offset"], (q, model, m, d))
                    if m >= affine_terminal and offset < certificate["offset"]:
                        require(d < certificate["terminal_type_limit"],
                                (q, model, m, d, "exceptional bound"))
                        nonmaximal_terminal_attainers += 1
                if m >= purity:
                    expected = tuple(d for d in range(1, m + 1)
                                     if domain_contains(model, d)
                                     and final_offset(q, d, model) == certificate["offset"]
                                     and exact_onset(q, d, model) <= m)
                    require(attainers == expected, (q, model, m, attainers, expected))
                    terminal_purity_checks += 1
                rank_rows.append({"q": q, "model": model, "m": m,
                                  "certified_rank": rank, "direct_rank": direct,
                                  "nonbaseline_attainers": list(attainers),
                                  "terminal_pure": m >= purity})
            if model == "transient_terminal_tie":
                require(observed[3] == (1, 2) and observed[4] == (2,),
                        (q, model, "transient event"))
                transient_rows.append({
                    "q": q, "coefficients": {"1": "1/5", "2": "1"},
                    "offsets": {"1": -3, "2": -2}, "exact_onsets": {"1": 4, "2": 2},
                    "terminal_attainers_at_3": [1, 2], "terminal_attainers_at_4": [2],
                    "purity_start": purity})

            global_minimal = []
            for layer in certificate["layers"]:
                b = layer["earliest_terminal_type"]
                universe = tuple(layer["universe_types"])
                terminal_types = tuple(d for d in universe
                                       if final_offset(q, d, model) == certificate["offset"])
                terminal_set = set(terminal_types)
                tail = layer["layer_tail_start"]
                constraints = []
                for m in range(1, tail):
                    if direct_family_rank_audit(q, m, model) > m:
                        edge = tuple(d for d in direct_attainers_audit(q, m, model)
                                     if d in universe)
                        require(edge, (q, model, b, m))
                        constraints.append(edge)
                all_minimal = direct_minimal_transversals_audit(
                    universe, terminal_types, constraints)
                selected = [x for x in all_minimal if min(set(x) & terminal_set) == b]
                require(selected, (q, model, b))
                for candidate in all_minimal:
                    hitting_set_checks += len(constraints)
                for family in selected:
                    require(min(set(family) & terminal_set) == b
                            and max(family) <= layer["minimal_family_cutoff"],
                            (q, model, b, family))
                    for m in AUDIT_M:
                        selected_rank = direct_family_rank_audit(q, m, model, family)
                        require(selected_rank == direct_family_rank_audit(q, m, model),
                                (q, model, family, m))
                        selected_rank_checks += 1
                    private = direct_private_orders_audit(q, model, family, tail)
                    for d, orders in private.items():
                        require(orders, (q, model, family, d))
                        deleted = tuple(x for x in family if x != d)
                        require(direct_family_rank_audit(q, orders[0], model, deleted)
                                < direct_family_rank_audit(q, orders[0], model),
                                (q, model, family, d))
                        private_order_checks += 1
                        deletion_failure_checks += 1
                    global_minimal.append(family)
                layer_rows.append({
                    "q": q, "model": model, "earliest_terminal_type": b,
                    "universe": list(universe), "tail_start": tail,
                    "finite_constraints": [list(x) for x in constraints],
                    "all_admissible_minimal_transversals": [list(x) for x in all_minimal],
                    "selected_least_terminal_type_b": [list(x) for x in selected],
                    "minimize_before_filtering_by_b": True})
            require(len(global_minimal) == len(set(global_minimal)), (q, model))
            if model == "tied_substitutes":
                require(set(global_minimal) == {(1,), (2,)}, (q, model, global_minimal))
            else:
                require(global_minimal == [(seeds[0],)], (q, model, global_minimal))
            global_rows.append({"q": q, "model": model,
                                "all_inclusion_minimal_representing_subfamilies":
                                    [list(x) for x in global_minimal]})

    abstract_rows = []
    for m in range(2, 9):
        infinite = tuple(range(2, m + 1))
        represented = abstract_counterexample_rank(infinite, m)
        deleted = abstract_counterexample_rank(tuple(d for d in infinite if d != m), m)
        singleton = abstract_counterexample_rank((1,), m)
        require(represented == singleton == 2 * m and deleted == m,
                (m, represented, singleton, deleted))
        abstract_rows.append({"m": m, "full_attainers": [1, m],
                              "infinite_subfamily_rank": represented,
                              "rank_after_deleting_m": deleted,
                              "singleton_prefix_rank": 2 * m})
    require((len(certificates), len(rank_rows), len(layer_rows), len(global_rows))
            == (10, 80, 12, 10), "counts")
    require(len(transient_rows) == 1 and nonmaximal_terminal_attainers == 1,
            "transient count")
    require(private_order_checks == deletion_failure_checks == 12, "private count")
    return {
        "model_certificates": certificates,
        "direct_rank_checks": direct_rank_checks,
        "direct_attainer_checks": direct_attainer_checks,
        "terminal_purity_checks": terminal_purity_checks,
        "nonmaximal_offset_terminal_attainers_in_audit": nonmaximal_terminal_attainers,
        "finite_hitting_set_checks": hitting_set_checks,
        "selected_subfamily_rank_checks": selected_rank_checks,
        "private_order_checks": private_order_checks,
        "deletion_failure_checks": deletion_failure_checks,
        "rank_replays": rank_rows, "layer_replays": layer_rows,
        "global_minimal_replays": global_rows,
        "transient_terminal_tie_replays": transient_rows,
        "abstract_infinite_minimal_transversal_audit": {
            "domain": "positive integers",
            "infinite_representing_subfamily": "all integers at least 2",
            "checked_orders": list(range(2, 9)), "rows": abstract_rows,
            "global_infinitude_and_minimality_proved_in_theorem": True,
            "finite_window_is_not_a_global_nonexistence_proof": True},
        "scope": {
            "mathematical_q": "real q > 1",
            "executable_q": "integer q >= 2 with exact rational arithmetic",
            "representing_subfamilies_are_attainer_transversals": True,
            "abstract_fixed_prefix_implies_finite_minimal_transversals": False,
            "gaussian_fixed_prefix_implies_every_minimal_subfamily_finite": True,
            "finite_layered_classification_under_fixed_affine_prefix": True,
            "uniform_decision_algorithm_for_arbitrary_coefficients": False,
            "non_affine_eventual_rank_classified": False,
            "arbitrary_infinite_coefficient_sequence_classified": False,
            "original_problem_solved": False},
        "violations": 0,
    }


def canonical_sha256(value: object) -> str:
    raw = json.dumps(value, ensure_ascii=False, sort_keys=True,
                     separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.minimal-transversal.audit.v1",
            "round": 37, "result": build_model_audit()}


def verify_witness(path: Path = WITNESS) -> dict:
    independent = build_model_audit()
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.minimal-transversal.witness.v1",
            "schema")
    require(payload["round"] == 37 and
            payload["claim_ids"] == ["B01-T114", "B01-T115", "B01-T116"], "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == independent, "independent witness replay")
    return {"status": "verified", "round": 37, "claim_ids": payload["claim_ids"],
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
