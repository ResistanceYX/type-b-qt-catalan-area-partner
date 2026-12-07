#!/usr/bin/env python3
"""Round 180: close all positive-cycle variants of the literal inverse seam.

The seven-order witness is analyzed under every cycle representative, rotation,
and tied least-positive sort order admitted by the printed sign-prefix rule.  A
general trailing-fixed-point functoriality lemma lifts the exact local trichotomy
to every order n>=7.  No inverse repair, saved target, or solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from pathlib import Path

from typeb.transport import kreweras_dual_area as kd
from typeb.transport import mamede_rank_one_area as rank1
from typeb.transport import mamede_rank_three_area as previous
from typeb.transport import mamede_literal_inverse_obstruction as obstacle

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mamede-cycle-variant-closure.json"
FAMILY_REPLAY_ORDERS = (7, 8, 50)


class VerificationError(ValueError):
    """A cycle variant, root product, literal inverse, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def admissible_rotations(cycle: list[int]) -> list[list[int]]:
    """All representative/rotation choices with a positive-then-negative sign prefix."""
    variants: list[list[int]] = []
    for sign in (1, -1):
        signed = [sign * entry for entry in cycle]
        for offset in range(len(signed)):
            rotated = signed[offset:] + signed[:offset]
            if rotated[0] < 0:
                continue
            prefix = 0
            while prefix < len(rotated) and rotated[prefix] > 0:
                prefix += 1
            if any(entry > 0 for entry in rotated[prefix:]):
                continue
            if rotated not in variants:
                variants.append(rotated)
    return variants


def family_cycle_choices(n: int) -> tuple[tuple[int, ...], list[list[list[int]]]]:
    w = obstacle.embedded_permutation(n)
    cycles = previous.positive_cycles(w)
    choices = [admissible_rotations(cycle) for cycle in cycles]
    nontrivial = [(cycle, option) for cycle, option in zip(cycles, choices) if len(cycle) > 1]
    require([len(cycle) for cycle, _ in nontrivial] == [2, 3, 2], (n, nontrivial))
    require([len(option) for _, option in nontrivial] == [2, 3, 2], (n, choices))
    require(all(len(option) == 1 for cycle, option in zip(cycles, choices)
                if len(cycle) == 1), (n, choices))
    return w, choices


def root_sort_key(n: int, root: previous.Root) -> int:
    vector = rank1.root_vector(n, root)
    return min(index + 1 for index, value in enumerate(vector) if value != 0)


def tied_key_orders(n: int, roots: list[previous.Root]) -> list[tuple[previous.Root, ...]]:
    """Every ascending key order, including every order within a tied key class."""
    if not roots:
        return [()]
    keys = sorted({root_sort_key(n, root) for root in roots})
    groups = [[root for root in roots if root_sort_key(n, root) == key] for key in keys]
    per_group = [list(itertools.permutations(group)) for group in groups]
    answer = []
    for selected in itertools.product(*per_group):
        answer.append(tuple(root for group in selected for root in group))
    return answer


def enumerate_root_sequences(n: int) -> tuple[tuple[int, ...], list[dict], int, int]:
    """Enumerate representatives, rotations and tie orders, then deduplicate root words."""
    w, choices = family_cycle_choices(n)
    rows: dict[tuple[previous.Root, ...], dict] = {}
    cycle_choice_count = 0
    ordered_variant_count = 0
    for selected_cycles in itertools.product(*choices):
        cycle_choice_count += 1
        mixed: list[previous.Root] = []
        positive: list[previous.Root] = []
        for cycle in selected_cycles:
            for root in previous.cycle_roots(cycle):
                (mixed if root[0] in {"sum", "short"} else positive).append(root)
        mixed_orders = tied_key_orders(n, mixed)
        positive_orders = tied_key_orders(n, positive)
        for left, right in itertools.product(mixed_orders, positive_orders):
            ordered_variant_count += 1
            roots = left + right
            require(previous.product_roots(n, previous.canonical_nc_roots(w)) == w,
                    (n, "canonical factorization"))
            rows.setdefault(roots, {"roots": roots, "occurrences": 0})
            rows[roots]["occurrences"] += 1
    require(cycle_choice_count == 12, (n, cycle_choice_count))
    require(ordered_variant_count == 16, (n, ordered_variant_count))
    require(len(rows) == 4 and all(row["occurrences"] == 4 for row in rows.values()),
            (n, rows))
    return w, list(rows.values()), cycle_choice_count, ordered_variant_count


def expected_root_sequences() -> dict[tuple[previous.Root, ...], str]:
    sum_root = ("sum", 7, 6)
    first = ("difference", 5, 1)
    return {
        (sum_root, first, ("difference", 3, 2), ("difference", 4, 3)): "standard_illegal_pair",
        (sum_root, first, ("difference", 4, 2), ("difference", 4, 3)): "rotation_product_reversed",
        (sum_root, first, ("difference", 4, 2), ("difference", 3, 2)): "tied_order_non_antichain",
        (sum_root, first, ("difference", 3, 2), ("difference", 4, 2)): "tied_swap_product_reversed",
    }


def labels(roots) -> list[str]:
    return [rank1.root_label(root) for root in roots]


def safe_antichain(n: int, roots) -> tuple[bool, str | None]:
    try:
        previous.canonical_antichain(n, tuple(roots))
    except previous.VerificationError as exc:
        return False, str(exc.args)
    return True, None


def classify_root_sequence(n: int, roots: tuple[previous.Root, ...], w: tuple[int, ...]) -> dict:
    branch = expected_root_sequences()[roots]
    product = previous.product_roots(n, roots)
    row = {
        "branch": branch,
        "roots": labels(roots),
        "positive_root_sort_keys": [root_sort_key(n, root) for root in roots
                                    if root[0] not in {"sum", "short"}],
        "product": list(product),
        "product_equals_input": product == w,
    }
    if product != w:
        expected = obstacle.embedded_permutation(n)[:1] + (4, 2, 3, 1, -7, -6) \
            + tuple(range(8, n + 1))
        require(product == expected, (n, roots, product, expected))
        row["failure"] = "the sorted reflection product reverses (2,3,4), so it is not a factorization of the input"
        return row

    trace = obstacle.literal_index_data(roots)
    row["literal_trace"] = trace
    if branch == "standard_illegal_pair":
        require(trace["sum_root_pairs_t_l"] == [[4, 3]], (n, trace))
        require(trace["invalid_pairs_t_must_be_less_than_l"] == [[4, 3]], (n, trace))
        row["failure"] = "the literal formula requests the non-root sum pair (4,3)"
        row["invalid_pairs"] = [[4, 3]]
        return row

    require(branch == "tied_order_non_antichain", (n, branch, roots))
    require(trace["T_descending"] == [3], (n, trace))
    require(trace["F_st_ascending"] == [2, 3, 3], (n, trace))
    require(trace["L_st_ascending"] == [4, 5, 6, 7], (n, trace))
    require(trace["sum_root_pairs_t_l"] == [[3, 4]], (n, trace))
    answer = tuple(root for component in previous.root_sequence_components(n, roots)
                   for root in previous.inverse_component(n, component))
    expected_answer = (
        ("sum", 4, 3), ("difference", 5, 1),
        ("difference", 6, 2), ("difference", 7, 2),
    )
    require(answer == expected_answer, (n, answer))
    valid, error = safe_antichain(n, answer)
    require(not valid and error is not None, (n, answer, error))
    require(rank1.root_leq(n, ("difference", 6, 2), ("difference", 7, 2)), (n, answer))
    row["literal_output"] = labels(answer)
    row["literal_output_is_nn_antichain"] = False
    row["comparable_output_pair"] = ["e6-e2", "e7-e2"]
    row["failure"] = "the legal roots e6-e2 and e7-e2 are comparable, so the output leaves NN"
    return row


def family_replay(n: int) -> dict:
    require(type(n) is int and n >= 7, n)
    old = obstacle.embedded_family_replay(n)
    w, variants, cycle_choices, ordered_variants = enumerate_root_sequences(n)
    require(w == obstacle.embedded_permutation(n), (n, w))
    require(kd.is_noncrossing(w) and kd.reflection_length(w) == 4, (n, w))
    require(rank1.transported_area(w) == 33, (n, w))
    rows = []
    for variant in variants:
        row = classify_root_sequence(n, variant["roots"], w)
        row["ordered_occurrences"] = variant["occurrences"]
        rows.append(row)
    rows.sort(key=lambda row: row["branch"])
    require([row["branch"] for row in rows] == [
        "rotation_product_reversed", "standard_illegal_pair",
        "tied_order_non_antichain", "tied_swap_product_reversed",
    ], (n, rows))
    require(sum(row["product_equals_input"] for row in rows) == 2, (n, rows))
    require(not any(row.get("literal_output_is_nn_antichain", False) for row in rows), (n, rows))
    canonical = previous.canonical_nc_roots(w)
    canonical_row = next(row for row in rows if row["roots"] == labels(canonical))
    require(canonical_row["branch"] == "standard_illegal_pair", (n, canonical_row))
    return {
        "order": n,
        "w": list(w),
        "fixed_points_added": list(range(8, n + 1)),
        "cycle_orbits": ["(1,5)", "(2,3,4)", "(6,-7)"],
        "nontrivial_cycle_admissible_choice_counts": [2, 3, 2],
        "cycle_representative_rotation_choices": cycle_choices,
        "ordered_sort_variants_before_deduplication": ordered_variants,
        "distinct_root_sequences": len(rows),
        "product_preserving_root_sequences": 2,
        "successful_inverse_sequences": 0,
        "old_round_179_trace_confirmed": old["literal_trace"],
        "variants": rows,
    }


def metadata() -> dict:
    return {
        "round": 180,
        "date": "2026-12-07",
        "literature": {
            "author": "Ricardo Mamede",
            "formal_version": "A bijection between noncrossing and nonnesting partitions of types A and B, FPSAC 2009, Theorem 3.4",
            "formal_url": "https://dmtcs.episciences.org/2686",
            "extended_version": "A bijection between noncrossing and nonnesting partitions of types A, B and C, 2011, Theorem 4.12",
            "extended_url": "https://cdm.ucalgary.ca/article/view/62092/46719",
            "scope": "The positive-cycle sign-prefix decomposition, representative/rotation choice, least-positive ordering, and literal index formula.",
        },
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "general_fixed_point_functoriality": (
            "For every NC element w in B_m and every n>=m, trailing fixed-point embedding adds only "
            "positive singleton cycles. It adds no transposition or root and leaves every cycle choice, "
            "least-positive key, tied order, reflection product, Gamma trace, and literal output unchanged."
        ),
        "standard_cycle_normal_form": (
            "Under the standard least-positive cycle notation, the positive-cycle representative and its "
            "rotation are unique. Disjoint cycle supports make the mixed sort keys distinct and the "
            "ordinary positive sort keys distinct in that normal form; hence the canonical root word is fixed."
        ),
        "statement": (
            "For every n>=7, no representative, rotation, or tied least-positive sort order admitted by the "
            "printed sign-prefix rule turns the order-seven literal-inverse witness into a correct inverse. "
            "The standard word requests (4,3); one nonstandard word leaves NN with comparable output roots; "
            "the other two sorted words do not multiply back to the input."
        ),
        "local_exact_classification": (
            "At order 7 there are 12 representative/rotation choices and 16 ordered variants before "
            "deduplication, but only four distinct root words. The exact four-row table is a finite local "
            "lemma; the general fixed-point lemma, not numerical extrapolation, supplies every n>=7."
        ),
        "cycle_variant_repair_exists_within_adjudicated_interface": False,
        "inverse_repair_constructed": False,
        "mamede_forward_bijection_refuted": False,
        "round_178_area_theorem_refuted": False,
        "round_179_obstruction_refuted": False,
        "original_problem_solved": False,
    }


def build_analysis() -> dict:
    family = [family_replay(n) for n in FAMILY_REPLAY_ORDERS]
    require(all(row["cycle_representative_rotation_choices"] == 12 for row in family), family)
    require(all(row["ordered_sort_variants_before_deduplication"] == 16 for row in family), family)
    require(all(row["distinct_root_sequences"] == 4 and row["successful_inverse_sequences"] == 0
                for row in family), family)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "fixed_point_family_replays": family,
        "summary": {
            "cycle_variant_closure_proved_for_all_n_at_least": 7,
            "family_formula_replay_orders": list(FAMILY_REPLAY_ORDERS),
            "cycle_representative_rotation_choices_per_order": 12,
            "ordered_sort_variants_per_order": 16,
            "distinct_root_sequences_per_order": 4,
            "product_preserving_root_sequences_per_order": 2,
            "invalid_standard_sequences_per_order": 1,
            "non_nesting_output_sequences_per_order": 1,
            "product_reversing_sequences_per_order": 2,
            "successful_inverse_sequences_per_order": 0,
            "paper_native_cycle_variant_repair_found": False,
            "inverse_repair_constructed": False,
            "area_counterexample": False,
            "mamede_forward_bijection_refuted": False,
            "saved_target_coefficients_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The general fixed-point functoriality lemma lifts the exact order-seven classification to "
                "every n>=7. Replays at orders 7, 8, and 50 check the closed formulas only."
            ),
            "scope": (
                "Only cycle representatives, rotations, sign-prefix forms, and tied least-positive orders "
                "are closed. This is not a proof that no different inverse algorithm can exist."
            ),
            "older_results": (
                "Round 179 remains correct under the standard positive-cycle interface, and the stronger "
                "variant audit does not refute Mamede's forward bijection. Round 178 never used the inverse."
            ),
            "not_a_repair": (
                "The nonstandard tied order producing legal roots is rejected because its output is not an "
                "NN antichain; it is not promoted to a repaired inverse or a new candidate."
            ),
            "original_problem_solved": False,
        },
    }


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        print("optimized mode is refused by the main witness entry point", file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written", "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok", "round": 180, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
