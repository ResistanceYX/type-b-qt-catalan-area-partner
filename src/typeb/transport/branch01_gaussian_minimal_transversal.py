"""Branch 01 round 037: attainer transversals and finite minimal subfamilies.

Bounds are constructed only from proved offset/onset certificates.  Original
rank scans, attainer scans, subset enumeration, and private-order searches are
separately named finite target audits.  No witness fitting or solver is used.
Mathematical q is real q>1; executable q is an integer >=2.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from fractions import Fraction
from pathlib import Path

from . import branch01_gaussian_earliest_attainer as previous
from . import branch01_gaussian_infinite_root_boundary as margin

VerificationError = previous.VerificationError
require = previous.require
base = previous.base
ROOT = Path(__file__).resolve().parents[3]
WITNESS = ROOT / "见证/运输/branch01-gaussian-minimal-transversal.json"
PREVIOUS_ROUND_WITNESS_SHA256 = "afb3c38a3ca36fb61b843b5ba696c6ff2e1ae72c2cad0619b82be833828cd00d"
AUDIT_Q = (2, 3)
AUDIT_M = tuple(range(1, 9))


def q_power(q: int, exponent: int) -> Fraction:
    return base.q_power(q, exponent)


def models_at(q: int) -> tuple[str, ...]:
    require(q in AUDIT_Q, q)
    return previous.models_at(q) + (("transient_terminal_tie",) if q == 2 else ())


def domain_contains(model: str, d: int) -> bool:
    if model == "transient_terminal_tie":
        return d in (1, 2)
    return previous.domain_contains(model, d)


def coefficient_at(q: int, d: int, model: str) -> Fraction:
    require(type(q) is int and q >= 2 and type(d) is int and d >= 1,
            (q, d, model))
    if model == "transient_terminal_tie":
        require(q == 2 and d in (1, 2), (q, d, model))
        return Fraction(1, 5) if d == 1 else Fraction(1)
    require(model in previous.models_at(q), (q, d, model))
    return previous.coefficient_at(q, d, model)


def final_offset(q: int, d: int, model: str) -> int:
    return previous.previous.final_offset(q, d, coefficient_at(q, d, model))


def exact_onset(q: int, d: int, model: str) -> int:
    return previous.previous.exact_onset(q, d, coefficient_at(q, d, model))


def terminal_type_limit(q: int, offset: int) -> int:
    """B01-T115: nonmaximal-offset terminal attainers have d below this bound."""
    require(type(q) is int and q >= 2 and type(offset) is int, (q, offset))
    return max(margin.certified_margin(q), 1 - offset)


def terminal_purity_start(offset: int, affine_onset: int,
                          exceptional_onsets: dict[int, int]) -> int:
    """B01-T115 equation (3); consumes only the finite exceptional prefix."""
    require(type(offset) is int and type(affine_onset) is int
            and affine_onset >= 1, (offset, affine_onset))
    values = [affine_onset, 1 - offset]
    for d, onset in exceptional_onsets.items():
        require(type(d) is int and d >= 1 and type(onset) is int and onset >= d,
                (d, onset))
        values.append(onset)
    return max(values)


def minimal_family_cutoff(purity_start: int, terminal_onset: int) -> int:
    """B01-T115 equation (5): K_b=max(B_1,M_b)."""
    require(type(purity_start) is int and purity_start >= 1, purity_start)
    require(type(terminal_onset) is int and terminal_onset >= 1, terminal_onset)
    return max(purity_start, terminal_onset)


def layer_tail_start(purity_start: int, terminal_onsets: dict[int, int],
                     universe_cutoff: int) -> int:
    """B01-T116 equation (7), including every terminal type in the universe."""
    require(type(universe_cutoff) is int and universe_cutoff >= 1, universe_cutoff)
    values = [purity_start]
    for d, onset in terminal_onsets.items():
        require(type(d) is int and 1 <= d <= universe_cutoff
                and type(onset) is int and onset >= d, (d, onset, universe_cutoff))
        values.append(onset)
    require(len(values) >= 2, "a layer must contain its terminal type b")
    return max(values)


def layer_seeds_for_model(model: str) -> tuple[int, ...]:
    """Nonempty layer seeds; positive's other layers are empty by its sole edge {1}."""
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


def model_certificate(q: int, model: str) -> dict:
    require(model in models_at(q), (q, model))
    if model == "transient_terminal_tie":
        offset, affine_onset = -2, 2
    else:
        old = previous.model_certificate(q, model)
        offset, affine_onset = old["offset"], old["affine_onset"]
    layer_seeds = layer_seeds_for_model(model)
    for d in layer_seeds:
        require(domain_contains(model, d) and final_offset(q, d, model) == offset,
                (q, model, d, "terminal offset"))
    if model == "positive":
        require(all(final_offset(q, d, model) == offset for d in (3, 4, 5)),
                (q, model, "infinite terminal-type rule"))

    certified_margin = margin.certified_margin(q)
    limit = terminal_type_limit(q, offset)
    exceptional_onsets = {}
    early_offsets = {}
    for d in range(1, limit):
        if not domain_contains(model, d):
            continue
        current_offset = final_offset(q, d, model)
        early_offsets[d] = current_offset
        require(current_offset <= offset, (q, model, d, current_offset, offset))
        require(current_offset != offset or d == 1 or model == "positive"
                or d in layer_seeds,
                (q, model, d, "incomplete terminal-type certificate"))
        if current_offset < offset:
            exceptional_onsets[d] = exact_onset(q, d, model)
    purity_start = terminal_purity_start(offset, affine_onset, exceptional_onsets)
    expected_purity = 4 if model in (
        "delayed_attainer", "single_negative", "transient_terminal_tie") else 2
    require(purity_start == expected_purity, (q, model, purity_start))

    layers = []
    all_offsets = dict(early_offsets)
    all_onsets = {d: exact_onset(q, d, model) for d in layer_seeds}
    all_onsets.update(exceptional_onsets)
    for b in layer_seeds:
        b_onset = exact_onset(q, b, model)
        cutoff = minimal_family_cutoff(purity_start, b_onset)
        terminal_onsets = {}
        for d in range(1, cutoff + 1):
            if not domain_contains(model, d):
                continue
            current_offset = final_offset(q, d, model)
            all_offsets[d] = current_offset
            require(current_offset <= offset, (q, model, d, "above full offset"))
            if current_offset == offset:
                require(model == "positive" or d in layer_seeds,
                        (q, model, d, "terminal omission"))
                terminal_onsets[d] = exact_onset(q, d, model)
                all_onsets[d] = terminal_onsets[d]
        tail_start = layer_tail_start(purity_start, terminal_onsets, cutoff)
        universe = tuple(d for d in range(1, cutoff + 1)
                         if domain_contains(model, d))
        require(b in universe and tail_start >= cutoff, (q, model, b, cutoff, tail_start))
        layers.append({
            "earliest_terminal_type": b,
            "minimal_family_cutoff": cutoff,
            "layer_tail_start": tail_start,
            "universe_types": list(universe),
            "terminal_onsets_in_universe": {str(d): value
                                             for d, value in terminal_onsets.items()},
        })
    return {
        "q": q, "model": model, "offset": offset, "affine_onset": affine_onset,
        "certified_product_margin": certified_margin,
        "terminal_type_limit": limit,
        "exceptional_exact_onsets": {str(d): value
                                      for d, value in exceptional_onsets.items()},
        "terminal_purity_start": purity_start,
        "layer_seeds": list(layer_seeds),
        "terminal_type_rule": terminal_type_rule(model),
        "universally_indispensable_types": ([] if model == "tied_substitutes"
                                             else [layer_seeds[0]]),
        "unscanned_positive_layers_are_empty_because_type_1_is_indispensable":
            model == "positive",
        "final_offsets": {str(d): value for d, value in sorted(all_offsets.items())},
        "exact_onsets": {str(d): value for d, value in sorted(all_onsets.items())},
        "layers": layers,
        "uses_rational_product_lower_bound_not_exact_infinite_product": True,
        "bounds_are_proof_derived_not_scan_fitted": True,
    }


def certified_rank(certificate: dict, m: int) -> int:
    require(type(m) is int and m >= 1, m)
    if certificate["model"] == "transient_terminal_tie":
        return 1 if m == 1 else 2 * m - 2
    return previous.certified_rank(certificate, m)


def active_coefficients(q: int, m: int, model: str,
                        selected_types: tuple[int, ...] | None = None) -> dict[int, Fraction]:
    """Finite audit input; at each finite m the active family is finite."""
    require(type(m) is int and m >= 1, m)
    if model != "transient_terminal_tie":
        return previous.active_coefficients(q, m, model, selected_types=selected_types)
    types = (selected_types if selected_types is not None else (1, 2))
    return {d: coefficient_at(q, d, model) for d in types
            if domain_contains(model, d) and d <= m}


def direct_family_rank_audit(q: int, m: int, model: str,
                             selected_types: tuple[int, ...] | None = None) -> int:
    """Finite target audit only: scan original ranks of the selected family."""
    return base.subset_family_rank(active_coefficients(q, m, model, selected_types), q, m)


def direct_attainers_audit(q: int, m: int, model: str) -> tuple[int, ...]:
    """Finite target audit of the nonbaseline attainer hyperedge."""
    coefficients = active_coefficients(q, m, model)
    rank = base.subset_family_rank(coefficients, q, m)
    if rank == m:
        return ()
    return tuple(d for d, coefficient in sorted(coefficients.items())
                 if base.fixed_type_rank(coefficient, q, m, d) == rank)


def direct_minimal_transversals_audit(
        universe: tuple[int, ...], terminal_types: tuple[int, ...],
        constraints: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    """Finite target audit: enumerate inclusion-minimal admissible hitting sets.

    Admissibility requires a terminal type.  Minimization precedes any filtering
    by the least terminal type, exactly as required by B01-T116.
    """
    terminal = set(terminal_types)
    minimal: list[tuple[int, ...]] = []
    for size in range(1, len(universe) + 1):
        for candidate in itertools.combinations(universe, size):
            chosen = set(candidate)
            if not chosen & terminal:
                continue
            if any(set(smaller).issubset(chosen) for smaller in minimal):
                continue
            if all(chosen & set(edge) for edge in constraints):
                minimal.append(candidate)
    return minimal


def direct_private_orders_audit(q: int, model: str, selected: tuple[int, ...],
                                last_order: int) -> dict[int, list[int]]:
    """Finite target audit of private orders through the certified layer tail."""
    chosen = set(selected)
    answer: dict[int, list[int]] = {d: [] for d in selected}
    for m in range(1, last_order + 1):
        attainers = set(direct_attainers_audit(q, m, model))
        for d in selected:
            if chosen & attainers == {d}:
                answer[d].append(m)
    return answer


def abstract_counterexample_rank(selected_types: tuple[int, ...], m: int) -> int:
    """Exact rank of the abstract model in B01-T114, section 2.3."""
    require(type(m) is int and m >= 1, m)
    rank = m
    if 1 in selected_types:
        rank = max(rank, 1 if m == 1 else 2 * m)
    for d in selected_types:
        if d >= 2 and d <= m:
            rank = max(rank, 2 * d if m == d else m)
    return rank


def build_model_audit() -> dict:
    certificates = []
    rank_rows = []
    layer_rows = []
    global_rows = []
    transient_rows = []
    direct_rank_checks = direct_attainer_checks = terminal_purity_checks = 0
    nonmaximal_terminal_attainers = 0
    hitting_set_checks = private_order_checks = deletion_failure_checks = 0
    selected_rank_checks = 0

    for q in AUDIT_Q:
        for model in models_at(q):
            certificate = model_certificate(q, model)
            certificates.append(certificate)
            layer_seeds = tuple(certificate["layer_seeds"])
            purity = certificate["terminal_purity_start"]
            affine_terminal = max(certificate["affine_onset"], 1 - certificate["offset"])
            direct_attainers = {}
            for m in AUDIT_M:
                rank = certified_rank(certificate, m)
                direct = direct_family_rank_audit(q, m, model)
                attainers = direct_attainers_audit(q, m, model)
                direct_attainers[m] = attainers
                require(direct == rank, (q, model, m, direct, rank))
                require((rank > m) == bool(attainers), (q, model, m, rank, attainers))
                direct_rank_checks += 1
                direct_attainer_checks += 1
                for d in attainers:
                    require(final_offset(q, d, model) <= certificate["offset"],
                            (q, model, m, d, "offset above full family"))
                    if m >= affine_terminal and final_offset(q, d, model) < certificate["offset"]:
                        require(d < certificate["terminal_type_limit"],
                                (q, model, m, d, "exceptional type bound"))
                        nonmaximal_terminal_attainers += 1
                if m >= purity:
                    expected = tuple(d for d in range(1, m + 1)
                                     if domain_contains(model, d)
                                     and final_offset(q, d, model) == certificate["offset"]
                                     and exact_onset(q, d, model) <= m)
                    require(attainers == expected, (q, model, m, attainers, expected))
                    terminal_purity_checks += 1
                rank_rows.append({
                    "q": q, "model": model, "m": m,
                    "certified_rank": rank, "direct_rank": direct,
                    "nonbaseline_attainers": list(attainers),
                    "terminal_pure": m >= purity,
                })

            if model == "transient_terminal_tie":
                require(direct_attainers[3] == (1, 2) and direct_attainers[4] == (2,),
                        (q, model, "transient terminal tie"))
                transient_rows.append({
                    "q": q, "coefficients": {"1": "1/5", "2": "1"},
                    "offsets": {"1": -3, "2": -2},
                    "exact_onsets": {"1": 4, "2": 2},
                    "terminal_attainers_at_3": [1, 2],
                    "terminal_attainers_at_4": [2],
                    "purity_start": purity,
                })

            global_minimal = []
            for layer in certificate["layers"]:
                b = layer["earliest_terminal_type"]
                universe = tuple(layer["universe_types"])
                terminal_types = tuple(d for d in universe
                                       if final_offset(q, d, model) == certificate["offset"])
                terminal_set = set(terminal_types)
                tail_start = layer["layer_tail_start"]
                constraints = []
                for m in range(1, tail_start):
                    if direct_family_rank_audit(q, m, model) > m:
                        edge = tuple(d for d in direct_attainers_audit(q, m, model)
                                     if d in universe)
                        require(edge, (q, model, b, m, "empty finite edge"))
                        constraints.append(edge)
                all_minimal = direct_minimal_transversals_audit(
                    universe, terminal_types, constraints)
                selected = [candidate for candidate in all_minimal
                            if min(set(candidate) & terminal_set) == b]
                require(selected, (q, model, b, "empty layer"))
                for candidate in all_minimal:
                    hitting_set_checks += len(constraints)
                for selected_family in selected:
                    require(min(set(selected_family) & terminal_set) == b,
                            (q, model, b, selected_family))
                    require(max(selected_family) <= layer["minimal_family_cutoff"],
                            (q, model, selected_family, "finite bound"))
                    for m in AUDIT_M:
                        selected_rank = direct_family_rank_audit(
                            q, m, model, selected_types=selected_family)
                        require(selected_rank == direct_family_rank_audit(q, m, model),
                                (q, model, selected_family, m, "selected representation"))
                        selected_rank_checks += 1
                    private = direct_private_orders_audit(
                        q, model, selected_family, tail_start)
                    for d, orders in private.items():
                        require(orders, (q, model, selected_family, d, "no private order"))
                        first = orders[0]
                        deleted = tuple(x for x in selected_family if x != d)
                        require(direct_family_rank_audit(q, first, model, deleted)
                                < direct_family_rank_audit(q, first, model),
                                (q, model, selected_family, d, first, "deletion"))
                        private_order_checks += 1
                        deletion_failure_checks += 1
                    global_minimal.append(selected_family)
                layer_rows.append({
                    "q": q, "model": model, "earliest_terminal_type": b,
                    "universe": list(universe), "tail_start": tail_start,
                    "finite_constraints": [list(edge) for edge in constraints],
                    "all_admissible_minimal_transversals": [list(x) for x in all_minimal],
                    "selected_least_terminal_type_b": [list(x) for x in selected],
                    "minimize_before_filtering_by_b": True,
                })

            require(len(global_minimal) == len(set(global_minimal)),
                    (q, model, "duplicate layer ownership"))
            if model == "tied_substitutes":
                require(set(global_minimal) == {(1,), (2,)}, (q, model, global_minimal))
            else:
                require(global_minimal == [(layer_seeds[0],)],
                        (q, model, global_minimal))
            global_rows.append({"q": q, "model": model,
                                "all_inclusion_minimal_representing_subfamilies":
                                    [list(x) for x in global_minimal]})

    abstract_rows = []
    for m in range(2, 9):
        infinite_family = tuple(range(2, m + 1))
        represented = abstract_counterexample_rank(infinite_family, m)
        require(represented == 2 * m, (m, represented))
        failed_by_deleting_latest = abstract_counterexample_rank(
            tuple(d for d in infinite_family if d != m), m)
        require(failed_by_deleting_latest == m, (m, failed_by_deleting_latest))
        require(abstract_counterexample_rank((1,), m) == 2 * m, (m, "fixed prefix"))
        abstract_rows.append({"m": m, "full_attainers": [1, m],
                              "infinite_subfamily_rank": represented,
                              "rank_after_deleting_m": failed_by_deleting_latest,
                              "singleton_prefix_rank": 2 * m})

    require(len(certificates) == 10 and len(rank_rows) == 80,
            (len(certificates), len(rank_rows)))
    require(len(layer_rows) == 12 and len(global_rows) == 10,
            (len(layer_rows), len(global_rows)))
    require(len(transient_rows) == 1 and nonmaximal_terminal_attainers == 1,
            (len(transient_rows), nonmaximal_terminal_attainers))
    require(private_order_checks == 12 and deletion_failure_checks == 12,
            (private_order_checks, deletion_failure_checks))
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
        "rank_replays": rank_rows,
        "layer_replays": layer_rows,
        "global_minimal_replays": global_rows,
        "transient_terminal_tie_replays": transient_rows,
        "abstract_infinite_minimal_transversal_audit": {
            "domain": "positive integers",
            "infinite_representing_subfamily": "all integers at least 2",
            "checked_orders": list(range(2, 9)),
            "rows": abstract_rows,
            "global_infinitude_and_minimality_proved_in_theorem": True,
            "finite_window_is_not_a_global_nonexistence_proof": True,
        },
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
            "original_problem_solved": False,
        },
        "violations": 0,
    }


def audit_payload() -> dict:
    return {"schema": "typeb.branch01.gaussian.minimal-transversal.audit.v1",
            "round": 37, "result": build_model_audit()}


def witness_payload(result: dict) -> dict:
    return {
        "schema": "typeb.branch01.gaussian.minimal-transversal.witness.v1",
        "round": 37,
        "claim_ids": ["B01-T114", "B01-T115", "B01-T116"],
        "claims": [
            "All-order representing subfamilies are exactly transversals of the nonbaseline attainer hypergraph; minimal transversals have private attainment orders. An abstract fixed finite prefix can coexist with an infinite inclusion-minimal representing subfamily.",
            "For Gaussian families with an eventual affine full rank and a fixed finite prefix, nonmaximal-offset terminal attainers lie below max(N_q,1-S). After the explicit finite purity start, attainers are exactly activated maximal-offset types; every inclusion-minimal representing subfamily is finite and bounded by K_b.",
            "All Gaussian inclusion-minimal representing subfamilies are the disjoint union over the least maximal-offset type b of finite hypergraph layers. One minimizes among terminal-containing transversals first, then filters by b; minimization inside a fixed b class alone is insufficient.",
        ],
        "main_module": "src/typeb/transport/branch01_gaussian_minimal_transversal.py",
        "independent_verifier": "测试/只读分支01第037轮高斯极小横超验证.py",
        "theorem": "文档/分支01/定理/高斯达到者横超与有限极小代表族.md",
        "previous_round_witness": "见证/运输/branch01-gaussian-earliest-attainer.json",
        "previous_round_witness_sha256": PREVIOUS_ROUND_WITNESS_SHA256,
        "previous_round_commit": None,
        "no_git_metadata": "NO_GIT_METADATA: local commit not performed",
        "construction_boundary": "Uses only proof-derived offset, onset, purity, and layer bounds. Original rank scans, attainer scans, subset enumeration, private-order searches, and abstract-model windows are finite target audits; no saved target or solver fitting.",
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
    require(payload["schema"] == "typeb.branch01.gaussian.minimal-transversal.witness.v1",
            "schema")
    require(payload["claim_ids"] == ["B01-T114", "B01-T115", "B01-T116"]
            and payload["round"] == 37, "ownership")
    require(payload["previous_round_witness_sha256"]
            == PREVIOUS_ROUND_WITNESS_SHA256, "previous witness")
    require(payload["previous_round_commit"] is None, "no fabricated commit")
    require(payload["result"] == build_model_audit(), "witness replay")
    return {
        "status": "verified", "round": 37, "claim_ids": payload["claim_ids"],
        "witness": path_label(path), "result_sha256": canonical_sha256(payload["result"]),
        "counts": {key: value for key, value in payload["result"].items()
                   if isinstance(value, int) and
                   (key.endswith("checks") or key.endswith("attainers_in_audit"))},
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
