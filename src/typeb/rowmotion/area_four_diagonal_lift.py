#!/usr/bin/env python3
"""Round 116: actual-path diagonal lifts and forced stable layer numbers.

For nu_(n,r)=delta_n-2e1-e2-er, keep all n padded entries (including a
possible final zero).  Adding 2 to every padded entry and appending 1 gives
nu_(n+1,r).  The inverse global strict-partition bijection turns this into an
actual Type-B path lift: the path word gains EE when r=n and NE when r<n.
Three closed word formulas and the fixed four-cell area ideal are proved for
all n>=3, 3<=r<=n; finite records only replay those proofs.

If ell_n:{3,...,n}->{1,...,n-2} is a bijection for every n and is stable on
each fixed-r vertical orbit, then ell_n(r)=r-2.  The induction is forced by
the old targets occupying every old layer.  Both premises are necessary:
constant layers preserve vertical stability but are not bijective, while
ell_n(r)=n-r+1 is bijective but not vertically stable.  These statements do
not prove that actual target assignments have either premise, nor do they
identify an actual second exponent.  The build reads no targets and no solver.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
Cell = tuple[int, int]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四对角提升强制性.json"
DETAILED_MAX_ORDER = 20
FORMULA_MAX_ORDER = 100
FORCING_MAX_ORDER = 80


class VerificationError(ValueError):
    """A diagonal lift, path, layer-forcing, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def validate_row(n: int, r: int) -> None:
    validate_order(n)
    require(type(r) is int and 3 <= r <= n, (n, r))


def padded_target(n: int, r: int) -> Partition:
    """Return delta_n-2e1-e2-er before deleting a possible zero part."""
    validate_row(n, r)
    losses = [0] * n
    losses[0] = 2
    losses[1] = 1
    losses[r - 1] += 1
    padded = tuple(part - loss for part, loss in zip(gsp.staircase(n), losses))
    require(len(padded) == n and sum(padded) == n * n - 4, (n, r, padded))
    require(all(part >= 0 for part in padded), (n, r, padded))
    require((padded[-1] == 0) == (r == n), (n, r, padded))
    require(tuple(part for part in padded if part) == asf.j2_target(n, r),
            (n, r, padded))
    return padded


def vertical_partition(n: int, r: int) -> Partition:
    """Add 2 to every padded entry and append 1, retaining fixed r."""
    padded = padded_target(n, r)
    lifted = tuple(part + 2 for part in padded) + (1,)
    haa.validate_partition(lifted, strict=True)
    require(lifted == asf.j2_target(n + 1, r), (n, r, lifted))
    require(sum(lifted) == (n + 1) ** 2 - 4 and len(lifted) == n + 1,
            (n, r, lifted))
    return lifted


def area_cells(n: int, r: int) -> frozenset[Cell]:
    """The fixed four-cell area ideal I_(n,r), in path-word coordinates."""
    validate_row(n, r)
    cells = frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)})
    require(len(cells) == 4 and cells <= research.root_poset_cells(n), (n, r, cells))
    return cells


def word_formula(n: int, r: int) -> str:
    """Return only the closed word; geometric cross-checks are separate."""
    validate_row(n, r)
    if n == 3 and r == 3:
        return "NNNEEN"
    if r == 3:
        return "N" * 3 + "E" * 2 + "N" + "E" * 2 + "NE" * (n - 4)
    if r == n:
        return "N" * 3 + "E" * 3 + "NE" * (n - 4) + "N" * 2
    return ("N" * 3 + "E" * 3 + "NE" * (r - 4)
            + "N" * 2 + "E" * 2 + "NE" * (n - r - 1))


def closed_word(n: int, r: int) -> str:
    """The arbitrary-order actual path word W_(n,r), checked against its label."""
    word = word_formula(n, r)
    require(len(word) == 2 * n, (n, r, word))
    gsp.validate_word(n, word)
    require(research.path_cells(word) == area_cells(n, r), (n, r, word))
    require(research.area(word) == 4, (n, r, word, research.area(word)))
    require(gsp.root_filter_partition(n, word) == asf.j2_target(n, r),
            (n, r, word, "path label"))
    return word


def path_lift_suffix(n: int, r: int) -> str:
    validate_row(n, r)
    return "EE" if r == n else "NE"


def conditional_layer(r: int) -> int:
    require(type(r) is int and r >= 3, r)
    return r - 2


def conditional_exponent(n: int, r: int) -> int:
    validate_row(n, r)
    value = n * n - 2 * n - 2 * (conditional_layer(r) - 1)
    require(value == asf.j2_exponent(n, r), (n, r, value))
    return value


def conditional_defect(n: int, r: int) -> int:
    validate_row(n, r)
    value = n + r - 5
    require(value == asf.j2_defect(n, r), (n, r, value))
    return value


def diagonal_record(n: int, r: int) -> dict:
    """Cross-check partition, inverse path, area cells, and the next-order lift."""
    target = asf.j2_target(n, r)
    padded = padded_target(n, r)
    lifted = vertical_partition(n, r)
    word = closed_word(n, r)
    inverse = gsp.path_from_partition(n, target)
    require(inverse == word, (n, r, word, inverse))
    suffix = path_lift_suffix(n, r)
    next_word = closed_word(n + 1, r)
    require(word + suffix == next_word, (n, r, word, suffix, next_word))
    next_inverse = gsp.path_from_partition(n + 1, lifted)
    require(next_inverse == next_word, (n, r, next_word, next_inverse))
    exponent = conditional_exponent(n, r)
    next_exponent = conditional_exponent(n + 1, r)
    defect = conditional_defect(n, r)
    require(next_exponent - exponent == 2 * n - 1, (n, r, exponent, next_exponent))
    require(conditional_defect(n + 1, r) - defect == 1, (n, r, defect))
    return {
        "r": r,
        "target": list(target),
        "padded_target": list(padded),
        "vertical_partition": list(lifted),
        "path_word": word,
        "area_cells": [list(cell) for cell in sorted(area_cells(n, r))],
        "area": research.area(word),
        "path_lift_suffix": suffix,
        "next_path_word": next_word,
        "conditional_k": conditional_layer(r),
        "conditional_second_exponent": exponent,
        "conditional_size_defect": defect,
        "conditional_exponent_increment": next_exponent - exponent,
        "inverse_path_and_path_label_checked": True,
    }


def formula_order_certificate(n: int) -> dict:
    """Replay only the cheap partition and word identities beyond the detailed range."""
    validate_order(n)
    targets = []
    words = []
    for r in range(3, n + 1):
        target = asf.j2_target(n, r)
        lifted = vertical_partition(n, r)
        word = word_formula(n, r)
        next_word = word_formula(n + 1, r)
        require(len(word) == 2 * n and len(next_word) == 2 * (n + 1), (n, r))
        require(word + path_lift_suffix(n, r) == next_word, (n, r, "word lift"))
        require(sum(lifted) == (n + 1) ** 2 - 4, (n, r, "size lift"))
        targets.append(target)
        words.append(word)
    require(len(set(targets)) == len(set(words)) == n - 2, (n, "formula collision"))
    return {
        "n": n, "targets_checked": n - 2,
        "partition_lifts_checked": n - 2,
        "word_suffix_identities_checked": n - 2,
        "inverse_paths_recomputed_in_this_order": False,
        "path_geometry_supplied_by_arbitrary_order_proof": True,
        "all_checks_passed": True,
    }


def geometry_certificate() -> tuple[list[dict], list[dict], int]:
    detailed = []
    formula = []
    total = 0
    for n in range(3, FORMULA_MAX_ORDER + 1):
        if n <= DETAILED_MAX_ORDER:
            records = [diagonal_record(n, r) for r in range(3, n + 1)]
            require(len({tuple(row["target"]) for row in records}) == n - 2,
                    (n, "target collision"))
            require(len({row["path_word"] for row in records}) == n - 2,
                    (n, "path collision"))
            detailed.append({"n": n, "target_count": n - 2, "records": records})
        else:
            formula.append(formula_order_certificate(n))
        total += n - 2
    return detailed, formula, total


def canonical_layers(n: int) -> tuple[int, ...]:
    validate_order(n)
    layers = tuple(conditional_layer(r) for r in range(3, n + 1))
    require(layers == tuple(range(1, n - 1)), (n, layers))
    return layers


def alternative_layer(n: int, r: int, kind: str) -> int:
    """Two formal models showing that neither forcing premise alone suffices."""
    validate_row(n, r)
    if kind == "vertical_only_constant":
        return 1
    if kind == "bijection_only_reversal":
        return n - r + 1
    raise VerificationError((kind, "unknown alternative model"))


def forcing_certificate() -> dict:
    steps = []
    for n in range(3, FORCING_MAX_ORDER):
        old_layers = canonical_layers(n)
        new_layers = set(range(1, n))
        remaining = sorted(new_layers - set(old_layers))
        require(remaining == [n - 1], (n, remaining))
        new_row = n + 1
        require(conditional_layer(new_row) == remaining[0], (n, new_row, remaining))
        steps.append({
            "from_order": n, "to_order": n + 1,
            "old_row_range": [3, n], "old_occupied_layer_range": [1, n - 2],
            "new_row": new_row, "new_available_layer_range": [1, n - 1],
            "only_remaining_layer": remaining[0],
            "forced_rule_value": conditional_layer(new_row),
        })
    alternatives = []
    for kind in ("vertical_only_constant", "bijection_only_reversal"):
        stable = True
        bijective = True
        tables = []
        for n in range(3, FORCING_MAX_ORDER + 1):
            values = [alternative_layer(n, r, kind) for r in range(3, n + 1)]
            bijective &= sorted(values) == list(range(1, n - 1))
            if n < FORCING_MAX_ORDER:
                stable &= all(alternative_layer(n + 1, r, kind) == alternative_layer(n, r, kind)
                              for r in range(3, n + 1))
            if n <= 6:
                tables.append({"n": n, "layers_in_row_order": values})
        alternatives.append({
            "kind": kind, "orders_checked": [3, FORCING_MAX_ORDER],
            "vertical_stable": stable, "one_per_layer_bijection": bijective,
            "equals_r_minus_2_for_all_targets": False,
            "sample_tables": tables,
        })
    require(alternatives[0]["vertical_stable"] and
            not alternatives[0]["one_per_layer_bijection"], alternatives[0])
    require(not alternatives[1]["vertical_stable"] and
            alternatives[1]["one_per_layer_bijection"], alternatives[1])
    return {
        "base": {"n": 3, "only_row": 3, "only_layer": 1},
        "induction_steps": steps,
        "canonical_rule": "ell_n(r)=r-2",
        "canonical_bijection_and_vertical_stability_checked_through_order": FORCING_MAX_ORDER,
        "premise_sharpness_models": alternatives,
        "finite_checks_are_not_the_source_of_the_induction": True,
        "actual_target_assignment_satisfies_the_premises_proved": False,
    }


def build_analysis() -> dict:
    detailed, formula, total = geometry_certificate()
    forcing = forcing_certificate()
    detailed_count = sum(order["target_count"] for order in detailed)
    require(total == (FORMULA_MAX_ORDER - 2) * (FORMULA_MAX_ORDER - 1) // 2,
            ("total targets", total))
    require(detailed_count == (DETAILED_MAX_ORDER - 2) * (DETAILED_MAX_ORDER - 1) // 2,
            ("detailed targets", detailed_count))
    return {
        "metadata": {
            "witness_kind": "area-four-diagonal-lift-forcing-round116-v1",
            "round": 116, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "partition_vertical_lift_proved": True,
            "actual_path_closed_forms_proved": True,
            "actual_path_suffix_lift_proved": True,
            "fixed_four_cell_area_ideal_proved": True,
            "layer_rule_forced_under_two_explicit_premises": True,
            "each_forcing_premise_is_necessary_within_the_two_premise_framework": True,
            "actual_targets_vertically_stable_proved": False,
            "actual_one_per_layer_assignment_proved": False,
            "actual_individual_target_exponents_proved": False,
            "stable_three_fan_rule_proved": False,
            "Z_n_equals_one_proved": False,
            "C002_proved": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {
            "detailed_path_orders": [3, DETAILED_MAX_ORDER],
            "formula_replay_orders": [DETAILED_MAX_ORDER + 1, FORMULA_MAX_ORDER],
            "forcing_certificate_orders": [3, FORCING_MAX_ORDER],
            "finite_replay_is_not_general_proof": True,
        },
        "definitions": {
            "target": "nu_(n,r)=delta_n-2e1-e2-er, zero part deleted, 3<=r<=n",
            "padded_target": "keep all n entries, including the final zero exactly when r=n",
            "partition_lift": "V(nu_(n,r))=(padded entries each +2), then append 1 = nu_(n+1,r)",
            "path_base": "W_(3,3)=NNNEEN",
            "path_r3": "W_(n,3)=N^3E^2NE^2(NE)^(n-4), n>=4",
            "path_terminal": "W_(n,n)=N^3E^3(NE)^(n-4)N^2, n>=4",
            "path_interior": "W_(n,r)=N^3E^3(NE)^(r-4)N^2E^2(NE)^(n-r-1), 4<=r<=n-1",
            "path_lift": "W_(n+1,r)=W_(n,r)EE if r=n, and W_(n,r)NE if r<n",
            "area_ideal": "I_(n,r)={(0,1),(0,2),(1,2),(r-1,r)}; area(W_(n,r))=4",
            "conditional_layer": "k=ell_n(r); under both forcing premises k=r-2",
            "conditional_exponent": "s=n^2-2n-2(r-3)",
            "conditional_defect": "d=n+r-5",
        },
        "arbitrary_order_theorems": {
            "padded_partition_lift_is_fixed_r": True,
            "closed_words_have_the_claimed_global_strict_partition_label": True,
            "path_suffix_lifts_hold_from_order_three_without_exception": True,
            "area_ideal_is_independent_of_n_for_fixed_r": True,
            "one_per_layer_plus_vertical_stability_iff_canonical_rule": True,
            "vertical_stability_alone_does_not_force_the_rule": True,
            "one_per_layer_alone_does_not_force_the_rule": True,
            "path_geometry_alone_does_not_prove_actual_layer_stability": True,
            "conditional_exponents_are_not_actual_target_theorems": True,
        },
        "detailed_orders": detailed,
        "formula_replay_orders": formula,
        "forcing_certificate": forcing,
        "summary": {
            "detailed_orders": len(detailed),
            "detailed_target_records": detailed_count,
            "formula_only_orders": len(formula),
            "all_geometry_targets_checked": total,
            "forcing_induction_steps": len(forcing["induction_steps"]),
            "formal_alternative_models": 2,
            "path_lift_base_exception": False,
            "conditional_exponent_increment": "2n-1",
            "conditional_defect_increment": 1,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    parser.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else DEFAULT_WITNESS
    if output.exists() and not args.force:
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    result = build_analysis()
    text = json.dumps(result, ensure_ascii=False, separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
