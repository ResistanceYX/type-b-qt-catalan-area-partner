"""Branch 01 round 038: terminal anchors and a unified finite transversal kernel.

Only proof-derived offset/onset certificates construct the unified bounds.
Original rank scans, attainer scans, subset enumeration, and cross-round checks
are finite target audits.  No saved target, witness fitting, or solver is used.
Mathematical q is real q>1; executable q is an integer >=2.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path

from . import branch01_gaussian_minimal_transversal as previous

VerificationError = previous.VerificationError
require = previous.require
base = previous.base
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-terminal-anchor.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "ea88e3084f6f1b0801f7f171e4c4cb563ccf1bcd730c4d5670e6a6b5f1178933"
AUDIT_Q = (2, 3)
AUDIT_M = tuple(range(1, 9))


def models_at(q: int) -> tuple[str, ...]:
    require(q in AUDIT_Q, q)
    return previous.models_at(q) + ("infinite_tied_terminal",)


def domain_contains(model: str, d: int) -> bool:
    if model == "infinite_tied_terminal":
        return d >= 1
    return previous.domain_contains(model, d)


def coefficient_at(q: int, d: int, model: str) -> Fraction:
    require(type(q) is int and q >= 2 and type(d) is int and d >= 1,
            (q, d, model))
    if model == "infinite_tied_terminal":
        if d == 1:
            return Fraction(1)
        if d == 2:
            return previous.q_power(q, 2)
        return previous.q_power(q, d * (d - 1) - 1)
    require(model in previous.models_at(q), (q, d, model))
    return previous.coefficient_at(q, d, model)


def final_offset(q: int, d: int, model: str) -> int:
    return previous.previous.previous.final_offset(q, d, coefficient_at(q, d, model))


def exact_onset(q: int, d: int, model: str) -> int:
    return previous.previous.previous.exact_onset(q, d, coefficient_at(q, d, model))


def base_certificate(q: int, model: str) -> dict:
    require(model in models_at(q), (q, model))
    if model != "infinite_tied_terminal":
        return previous.model_certificate(q, model)
    return {"q": q, "model": model, "offset": -1, "affine_onset": 1,
            "terminal_purity_start": 2}


def terminal_anchor_types(purity_start: int,
                          terminal_onsets: dict[int, int]) -> tuple[int, ...]:
    """B01-T117: A=S intersect [1,B_1]; onsets are certified separately."""
    require(type(purity_start) is int and purity_start >= 1, purity_start)
    for d, onset in terminal_onsets.items():
        require(type(d) is int and 1 <= d <= purity_start
                and type(onset) is int and onset >= d, (d, onset, purity_start))
    return tuple(sorted(terminal_onsets))


def unified_universe_cutoff(purity_start: int,
                            anchor_onsets: dict[int, int]) -> int:
    """B01-T117 equation (6): K_* is the largest K_a over terminal anchors."""
    require(type(purity_start) is int and purity_start >= 1 and anchor_onsets,
            (purity_start, anchor_onsets))
    return max([purity_start, *anchor_onsets.values()])


def unified_tail_start(purity_start: int,
                       universe_terminal_onsets: dict[int, int]) -> int:
    """B01-T118 equation (9): one onset bound for every terminal type in U_*."""
    require(type(purity_start) is int and purity_start >= 1
            and universe_terminal_onsets, (purity_start, universe_terminal_onsets))
    return max([purity_start, *universe_terminal_onsets.values()])


def model_certificate(q: int, model: str) -> dict:
    old = base_certificate(q, model)
    purity = old["terminal_purity_start"]
    offset = old["offset"]
    potential_anchors = {}
    for d in range(1, purity + 1):
        if domain_contains(model, d) and final_offset(q, d, model) == offset:
            potential_anchors[d] = exact_onset(q, d, model)
    anchors = terminal_anchor_types(purity, potential_anchors)
    require(anchors, (q, model, "no terminal anchor"))
    anchor_onsets = {d: potential_anchors[d] for d in anchors}
    cutoff = unified_universe_cutoff(purity, anchor_onsets)
    universe = tuple(d for d in range(1, cutoff + 1) if domain_contains(model, d))
    terminal_onsets = {}
    for d in universe:
        current = final_offset(q, d, model)
        require(current <= offset, (q, model, d, current, offset))
        if current == offset:
            terminal_onsets[d] = exact_onset(q, d, model)
    tail = unified_tail_start(purity, terminal_onsets)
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
    if certificate["model"] == "infinite_tied_terminal":
        return 2 * m - 1
    return previous.certified_rank(certificate, m)


def active_coefficients(q: int, m: int, model: str,
                        selected_types: tuple[int, ...] | None = None) -> dict[int, Fraction]:
    require(type(m) is int and m >= 1, m)
    if model != "infinite_tied_terminal":
        return previous.active_coefficients(q, m, model, selected_types=selected_types)
    types = tuple(range(1, m + 1)) if selected_types is None else selected_types
    return {d: coefficient_at(q, d, model) for d in types
            if domain_contains(model, d) and d <= m}


def direct_family_rank_audit(q: int, m: int, model: str,
                             selected_types: tuple[int, ...] | None = None) -> int:
    """Finite target audit only: scan original ranks of the selected family."""
    return base.subset_family_rank(active_coefficients(q, m, model, selected_types), q, m)


def direct_attainers_audit(q: int, m: int, model: str) -> tuple[int, ...]:
    """Finite target audit of a nonbaseline attainer hyperedge."""
    coefficients = active_coefficients(q, m, model)
    rank = base.subset_family_rank(coefficients, q, m)
    if rank == m:
        return ()
    return tuple(d for d, coefficient in sorted(coefficients.items())
                 if base.fixed_type_rank(coefficient, q, m, d) == rank)


def direct_private_orders_audit(q: int, model: str, selected: tuple[int, ...],
                                last_order: int) -> dict[int, list[int]]:
    chosen = set(selected)
    answer = {d: [] for d in selected}
    for m in range(1, last_order + 1):
        edge = set(direct_attainers_audit(q, m, model))
        for d in selected:
            if chosen & edge == {d}:
                answer[d].append(m)
    return answer


def direct_minimal_transversals_audit(
        universe: tuple[int, ...], terminal_types: tuple[int, ...],
        constraints: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    """Finite target audit: minimize terminal-containing hitting sets in U_*."""
    import itertools
    terminal = set(terminal_types)
    edges = [set(edge) for edge in constraints]
    minimal: list[tuple[int, ...]] = []
    for size in range(1, len(universe) + 1):
        for candidate in itertools.combinations(universe, size):
            chosen = set(candidate)
            if not chosen & terminal:
                continue
            if any(set(smaller).issubset(chosen) for smaller in minimal):
                continue
            if all(chosen & edge for edge in edges):
                minimal.append(candidate)
    return minimal


def unified_constraints_audit(q: int, model: str,
                              certificate: dict) -> list[tuple[int, ...]]:
    """Finite target audit of H_*; it is not used to construct K_* or T_*."""
    universe = set(certificate["unified_universe"])
    constraints = []
    for m in range(1, certificate["unified_tail_start"]):
        if direct_family_rank_audit(q, m, model) > m:
            edge = tuple(d for d in direct_attainers_audit(q, m, model)
                         if d in universe)
            require(edge, (q, model, m, "empty unified edge"))
            constraints.append(edge)
    return constraints


def build_model_audit() -> dict:
    # This is a cross-round finite target audit, never an input to the bounds.
    previous_result = previous.build_model_audit()
    previous_globals = {(row["q"], row["model"]):
                        [tuple(family) for family in row[
                            "all_inclusion_minimal_representing_subfamilies"]]
                        for row in previous_result["global_minimal_replays"]}
    previous_layers = {(row["q"], row["model"], row["earliest_terminal_type"]): row
                       for row in previous_result["layer_replays"]}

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
                            single = direct_family_rank_audit(
                                q, m, model, selected_types=(c,))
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

            # B01-T117's fixed anchor order is itself a nonbaseline order.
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
                    selected = direct_family_rank_audit(
                        q, m, model, selected_types=family)
                    require(selected == direct_family_rank_audit(q, m, model),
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
                expected_global = previous_globals[(q, model)]
                cross_round_global = minimal == expected_global
                cross_round_global_checks += 1
                if cross_round_global:
                    cross_round_global_matches += 1
                expected_layer_keys = {b for (old_q, old_model, b) in previous_layers
                                       if old_q == q and old_model == model}
                # Every old layer remains valid; a missing old layer is an erratum,
                # not a reason to discard the new complete classification.
                for b in sorted(expected_layer_keys):
                    require(b in layers, (q, model, b, "old layer not recovered"))
                    old = previous_layers[(q, model, b)]
                    old_families = [tuple(x) for x in old[
                        "selected_least_terminal_type_b"]]
                    require(layers[b] == old_families,
                            (q, model, b, layers[b], old_families, "layer cross-round"))
                    cross_round_layer_checks += 1
                missing_layers = sorted(set(layers) - expected_layer_keys)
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
                "matches_round037_layer_classification":
                    cross_round_global,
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


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.terminal-anchor.audit.v1",
            "round": 38, "result": build_model_audit()}


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.gaussian.terminal-anchor.witness.v1",
        "round": 38,
        "claim_ids": ["B01-T117", "B01-T118"],
        "claims": [
            "Every representing subfamily meets the finite terminal anchor set S intersect [1,B_1]. Every inclusion-minimal representing subfamily lies in the explicit unified finite universe U_*, so all such families form a finite Sperner antichain with the corresponding binomial bound; infinite terminal type sets can coexist with finitely many minimal families.",
            "All inclusion-minimal representing subfamilies are exactly the inclusion-minimal terminal-containing transversals of the single finite hypergraph H_* on U_* cut off at T_*. Grouping by the least terminal type recovers the general layers; the audit also preserves and corrects the isolated q=3 positive model-specific omission in the round-037 executable seed table without overwriting its witness.",
        ],
        "main_module": "src/typeb/transport/branch01_gaussian_terminal_anchor.py",
        "independent_verifier": "测试/只读分支01第038轮高斯终端锚定验证.py",
        "theorem": "文档/分支01/定理/高斯终端锚定与统一有限横超核.md",
        "previous_round_witness": "见证/运输/branch01-gaussian-minimal-transversal.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Uses only proof-derived offset, onset, purity, anchor, universe, and tail bounds. Original rank scans, attainer scans, subset enumeration, private-order searches, infinite-model windows, and round-037 comparisons are finite target audits; no saved target or solver fitting.",
        "result": result,
    }


def canonical_sha256(value: object) -> str:
    raw = json.dumps(value, ensure_ascii=False, sort_keys=True,
                     separators=(",", ":")).encode()
    return hashlib.sha256(raw).hexdigest()


def path_label(path: Path) -> str:
    try:
        return str(path.relative_to(ROOT))
    except ValueError:
        return str(path)


def verify_witness(path: Path = WITNESS) -> dict:
    payload = json.loads(path.read_text(encoding="utf-8"))
    require(payload["schema"] == "typeb.branch01.gaussian.terminal-anchor.witness.v1",
            "schema")
    require(payload["claim_ids"] == ["B01-T117", "B01-T118"]
            and payload["round"] == 38, "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "witness replay")
    return {
        "status": "verified", "round": 38, "claim_ids": payload["claim_ids"],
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
