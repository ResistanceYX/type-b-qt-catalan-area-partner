#!/usr/bin/env python3
"""Standard-library, target-free independent replay of the round-116 witness."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四对角提升强制性.json"
DETAILED_MAX_ORDER = 20
FORMULA_MAX_ORDER = 100
FORCING_MAX_ORDER = 80


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def validate_row(n: int, r: int) -> None:
    validate_order(n)
    require(type(r) is int and 3 <= r <= n, (n, r))


def staircase(n: int) -> tuple[int, ...]:
    return tuple(range(2 * n - 1, 0, -2))


def target(n: int, r: int) -> tuple[int, ...]:
    validate_row(n, r)
    losses = [0] * n
    losses[0], losses[1] = 2, 1
    losses[r - 1] += 1
    result = tuple(a - b for a, b in zip(staircase(n), losses) if a - b > 0)
    require(sum(result) == n * n - 4, (n, r, result))
    require(all(result[i] > result[i + 1] for i in range(len(result) - 1)), result)
    return result


def padded_target(n: int, r: int) -> tuple[int, ...]:
    validate_row(n, r)
    losses = [0] * n
    losses[0], losses[1] = 2, 1
    losses[r - 1] += 1
    result = tuple(a - b for a, b in zip(staircase(n), losses))
    require(len(result) == n and sum(result) == n * n - 4, result)
    require(all(x >= 0 for x in result), result)
    require((result[-1] == 0) == (r == n), (n, r, result))
    require(tuple(x for x in result if x) == target(n, r), (n, r, result))
    return result


def vertical_partition(n: int, r: int) -> tuple[int, ...]:
    result = tuple(x + 2 for x in padded_target(n, r)) + (1,)
    require(result == target(n + 1, r), (n, r, result, target(n + 1, r)))
    require(sum(result) == (n + 1) ** 2 - 4 and len(result) == n + 1, result)
    return result


def word_formula(n: int, r: int) -> str:
    validate_row(n, r)
    if (n, r) == (3, 3):
        return "NNNEEN"
    if r == 3:
        return "NNN" + "EE" + "N" + "EE" + "NE" * (n - 4)
    if r == n:
        return "NNN" + "EEE" + "NE" * (n - 4) + "NN"
    return "NNN" + "EEE" + "NE" * (r - 4) + "NN" + "EE" + "NE" * (n - r - 1)


def path_cells(word: str) -> frozenset[tuple[int, int]]:
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            for i in range(x, capacity):
                cells.add((i, y))
            y += 1
        else:
            x += 1
    return frozenset(cells)


def triangle(n: int) -> frozenset[tuple[int, int]]:
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def expected_cells(n: int, r: int) -> frozenset[tuple[int, int]]:
    result = frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)})
    require(len(result) == 4 and result <= triangle(n), (n, r, result))
    return result


def validate_word(n: int, word: str) -> None:
    require(isinstance(word, str) and len(word) == 2 * n, (n, word))
    x = y = 0
    for step in word:
        require(step in ("N", "E"), (n, word))
        if step == "N":
            require(y < 2 * n, (n, word))
            y += 1
        else:
            require(x < y, (n, word))
            x += 1
    cells = path_cells(word)
    require(len(cells) == 4 and cells <= triangle(n), (n, word, cells))


def partition_from_word(n: int, word: str) -> tuple[int, ...]:
    """Independent root-filter coordinate reconstruction from a path word."""
    validate_word(n, word)
    ideal = path_cells(word)
    root_filter = triangle(n) - ideal
    transformed = frozenset((i, 2 * n - 1 - j) for i, j in root_filter)
    lengths = []
    a = 0
    while any(i == a for i, _ in transformed):
        row = sorted(j for i, j in transformed if i == a)
        require(row == list(range(a, a + len(row))), (n, word, a, row))
        lengths.append(len(row))
        a += 1
    result = tuple(lengths)
    require(all(result[i] > result[i + 1] for i in range(len(result) - 1)), result)
    shifted = frozenset((a, a + c) for a, length in enumerate(result) for c in range(length))
    require(shifted == transformed, (n, word, result))
    require(sum(result) == n * n - len(ideal), (n, word, result))
    return result


def inverse_word(n: int, partition: tuple[int, ...]) -> str:
    """Independent inverse construction through the transformed root filter."""
    shifted = frozenset((a, a + c) for a, length in enumerate(partition)
                        for c in range(length))
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    triangular = triangle(n)
    require(root_filter <= triangular, (n, partition))
    ideal = frozenset(triangular - root_filter)
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in row), (n, y, row, capacity))
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "terminal E run"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y, (n, "E step"))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    validate_word(n, result)
    require(path_cells(result) == ideal and partition_from_word(n, result) == partition,
            (n, partition, result))
    return result


def conditional_layer(r: int) -> int:
    require(type(r) is int and r >= 3, r)
    return r - 2


def conditional_exponent(n: int, r: int) -> int:
    validate_row(n, r)
    return n * n - 2 * n - 2 * (r - 3)


def conditional_defect(n: int, r: int) -> int:
    validate_row(n, r)
    return n + r - 5


def diagonal_record(n: int, r: int) -> dict:
    p = target(n, r)
    padded = padded_target(n, r)
    lifted = vertical_partition(n, r)
    word = word_formula(n, r)
    require(len(word) == 2 * n, (n, r, word))
    require(path_cells(word) == expected_cells(n, r), (n, r, word))
    require(partition_from_word(n, word) == p, (n, r, word))
    require(inverse_word(n, p) == word, (n, r, word))
    suffix = "EE" if r == n else "NE"
    next_word = word_formula(n + 1, r)
    require(word + suffix == next_word, (n, r, word, suffix, next_word))
    require(partition_from_word(n + 1, next_word) == lifted, (n, r, next_word))
    require(inverse_word(n + 1, lifted) == next_word, (n, r, next_word))
    exponent = conditional_exponent(n, r)
    next_exponent = conditional_exponent(n + 1, r)
    defect = conditional_defect(n, r)
    require(next_exponent - exponent == 2 * n - 1, (n, r))
    require(conditional_defect(n + 1, r) - defect == 1, (n, r))
    return {
        "r": r, "target": list(p), "padded_target": list(padded),
        "vertical_partition": list(lifted), "path_word": word,
        "area_cells": [list(cell) for cell in sorted(expected_cells(n, r))],
        "area": len(path_cells(word)), "path_lift_suffix": suffix,
        "next_path_word": next_word, "conditional_k": conditional_layer(r),
        "conditional_second_exponent": exponent, "conditional_size_defect": defect,
        "conditional_exponent_increment": next_exponent - exponent,
        "inverse_path_and_path_label_checked": True,
    }


def formula_order_certificate(n: int) -> dict:
    validate_order(n)
    targets = []
    words = []
    for r in range(3, n + 1):
        p = target(n, r)
        lifted = vertical_partition(n, r)
        word = word_formula(n, r)
        next_word = word_formula(n + 1, r)
        suffix = "EE" if r == n else "NE"
        require(len(word) == 2 * n and len(next_word) == 2 * n + 2, (n, r))
        require(word + suffix == next_word, (n, r))
        require(sum(lifted) == (n + 1) ** 2 - 4, (n, r))
        targets.append(p)
        words.append(word)
    require(len(set(targets)) == len(set(words)) == n - 2, n)
    return {
        "n": n, "targets_checked": n - 2, "partition_lifts_checked": n - 2,
        "word_suffix_identities_checked": n - 2,
        "inverse_paths_recomputed_in_this_order": False,
        "path_geometry_supplied_by_arbitrary_order_proof": True,
        "all_checks_passed": True,
    }


def canonical_layers(n: int) -> tuple[int, ...]:
    validate_order(n)
    result = tuple(r - 2 for r in range(3, n + 1))
    require(result == tuple(range(1, n - 1)), (n, result))
    return result


def alternative_layer(n: int, r: int, kind: str) -> int:
    validate_row(n, r)
    if kind == "vertical_only_constant":
        return 1
    if kind == "bijection_only_reversal":
        return n - r + 1
    raise ReplayError(kind)


def forcing_certificate() -> dict:
    steps = []
    for n in range(3, FORCING_MAX_ORDER):
        occupied = canonical_layers(n)
        remaining = sorted(set(range(1, n)) - set(occupied))
        require(remaining == [n - 1], (n, remaining))
        require(n + 1 - 2 == remaining[0], n)
        steps.append({
            "from_order": n, "to_order": n + 1,
            "old_row_range": [3, n], "old_occupied_layer_range": [1, n - 2],
            "new_row": n + 1, "new_available_layer_range": [1, n - 1],
            "only_remaining_layer": remaining[0], "forced_rule_value": n - 1,
        })
    alternatives = []
    for kind in ("vertical_only_constant", "bijection_only_reversal"):
        stable = True
        bijective = True
        tables = []
        for n in range(3, FORCING_MAX_ORDER + 1):
            values = [alternative_layer(n, r, kind) for r in range(3, n + 1)]
            bijective = bijective and sorted(values) == list(range(1, n - 1))
            if n < FORCING_MAX_ORDER:
                stable = stable and all(
                    alternative_layer(n + 1, r, kind) == alternative_layer(n, r, kind)
                    for r in range(3, n + 1))
            if n <= 6:
                tables.append({"n": n, "layers_in_row_order": values})
        alternatives.append({
            "kind": kind, "orders_checked": [3, FORCING_MAX_ORDER],
            "vertical_stable": stable, "one_per_layer_bijection": bijective,
            "equals_r_minus_2_for_all_targets": False, "sample_tables": tables,
        })
    require(alternatives[0]["vertical_stable"] and
            not alternatives[0]["one_per_layer_bijection"], alternatives[0])
    require(not alternatives[1]["vertical_stable"] and
            alternatives[1]["one_per_layer_bijection"], alternatives[1])
    return {
        "base": {"n": 3, "only_row": 3, "only_layer": 1},
        "induction_steps": steps, "canonical_rule": "ell_n(r)=r-2",
        "canonical_bijection_and_vertical_stability_checked_through_order": FORCING_MAX_ORDER,
        "premise_sharpness_models": alternatives,
        "finite_checks_are_not_the_source_of_the_induction": True,
        "actual_target_assignment_satisfies_the_premises_proved": False,
    }


def build_analysis() -> dict:
    detailed = []
    formula = []
    total = 0
    for n in range(3, FORMULA_MAX_ORDER + 1):
        if n <= DETAILED_MAX_ORDER:
            records = [diagonal_record(n, r) for r in range(3, n + 1)]
            require(len({tuple(row["target"]) for row in records}) == n - 2, n)
            require(len({row["path_word"] for row in records}) == n - 2, n)
            detailed.append({"n": n, "target_count": n - 2, "records": records})
        else:
            formula.append(formula_order_certificate(n))
        total += n - 2
    forcing = forcing_certificate()
    detailed_count = sum(order["target_count"] for order in detailed)
    require(total == (FORMULA_MAX_ORDER - 2) * (FORMULA_MAX_ORDER - 1) // 2, total)
    require(detailed_count == (DETAILED_MAX_ORDER - 2) * (DETAILED_MAX_ORDER - 1) // 2,
            detailed_count)
    return {
        "metadata": {
            "witness_kind": "area-four-diagonal-lift-forcing-round116-v1",
            "round": 116, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "partition_vertical_lift_proved": True,
            "actual_path_closed_forms_proved": True,
            "actual_path_suffix_lift_proved": True,
            "fixed_four_cell_area_ideal_proved": True,
            "layer_rule_forced_under_two_explicit_premises": True,
            "each_forcing_premise_is_necessary_within_the_two_premise_framework": True,
            "actual_targets_vertically_stable_proved": False,
            "actual_one_per_layer_assignment_proved": False,
            "actual_individual_target_exponents_proved": False,
            "stable_three_fan_rule_proved": False, "Z_n_equals_one_proved": False,
            "C002_proved": False, "natural_area_partner_constructed": False,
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
            "path_base": "W_(3,3)=NNNEEN", "path_r3": "W_(n,3)=N^3E^2NE^2(NE)^(n-4), n>=4",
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
        "detailed_orders": detailed, "formula_replay_orders": formula,
        "forcing_certificate": forcing,
        "summary": {
            "detailed_orders": len(detailed), "detailed_target_records": detailed_count,
            "formula_only_orders": len(formula), "all_geometry_targets_checked": total,
            "forcing_induction_steps": len(forcing["induction_steps"]),
            "formal_alternative_models": 2, "path_lift_base_exception": False,
            "conditional_exponent_increment": "2n-1", "conditional_defect_increment": 1,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    path = Path(args.witness)
    raw_bytes = path.read_bytes()
    raw_text = raw_bytes.decode("utf-8")
    raw = json.loads(raw_text)
    rebuilt = build_analysis()
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, separators=(",", ":")) + "\n"
    require(raw == rebuilt, "parsed witness mismatch")
    require(raw_text == rebuilt_text, "witness is not byte-identical to independent replay")
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if args.sha256 is not None:
        require(digest == args.sha256, (digest, args.sha256))
    imported = any(name == "typeb" or name.startswith("typeb.") for name in sys.modules)
    require(not imported, "project module was imported")
    print(json.dumps({
        "status": "ok", "sha256": digest, "bytes": len(raw_bytes),
        "full_witness_reconstructed": True, "byte_identical": True,
        "project_module_imported": False, "target_file_read": False,
        "solver_used": False, "writes_files": False,
        "detailed_target_records": rebuilt["summary"]["detailed_target_records"],
        "all_geometry_targets_checked": rebuilt["summary"]["all_geometry_targets_checked"],
        "original_problem_solved": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
