#!/usr/bin/env python3
"""Standard-library, target-free independent replay of the round-121 witness."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四浅层越区窗口.json"
DIRECT_MAX_ORDER = 12
FORMULA_MAX_ORDER = 100
SUFFIX_MAX_ORDER = 7


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def validate_pair(i: int, j: int) -> None:
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))


def pair_cells(i: int, j: int) -> frozenset[tuple[int, int]]:
    validate_pair(i, j)
    return frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)})


def birth_prefix(i: int) -> str:
    require(type(i) is int and i >= 2, i)
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"


def birth_word(i: int, j: int) -> str:
    validate_pair(i, j)
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        return prefix + "EN"
    return prefix + "EEN" + "EN" * (gap - 1) + "N"


def shallow_pair_word(i: int, j: int, age: int) -> str:
    validate_pair(i, j)
    require(type(age) is int and age >= 0, (i, j, age))
    birth = birth_word(i, j)
    if age == 0:
        return birth
    return birth + "EE" + "NE" * (age - 1)


def joint_exponent(n: int, k: int) -> int:
    require(type(n) is int and n >= 1 and type(k) is int, (n, k))
    return n * n - 2 * n - 2 * (k - 1)


def pair_coordinates(n: int, i: int, j: int) -> dict:
    validate_order(n)
    validate_pair(i, j)
    require(j <= n - 1, (n, i, j))
    age = n - j - 1
    margin = i + j - n + 2
    stable = i + j <= n - 2
    overflow = not stable
    require(age >= 0 and overflow == (0 <= age <= i) and
            overflow == (margin >= 1) and margin == i + 1 - age,
            (n, i, j, age, margin, stable))
    require(stable == (age >= i + 1), (n, i, j))
    return {"n": n, "pair_i": i, "pair_j": j, "age": age,
            "overflow_margin": margin, "stable": stable, "overflow": overflow,
            "birth_order": j + 1, "last_overflow_order": i + j + 1,
            "first_stable_order": i + j + 2,
            "overflow_window_length": i + 1,
            "naive_layer": i + j,
            "naive_exponent": joint_exponent(n, i + j)}


def stable_pair_count(n: int) -> int:
    validate_order(n)
    return max(n - 5, 0) ** 2 // 4


def overflow_pair_count(n: int) -> int:
    validate_order(n)
    return math.comb(n - 2, 2) - stable_pair_count(n)


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def enumerate_paths(n: int) -> list[str]:
    require(type(n) is int and n >= 1, n)
    result = []

    def visit(x: int, y: int, prefix: str) -> None:
        if len(prefix) == 2 * n:
            result.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")

    visit(0, 0, "")
    return result


def validate_word(n: int, word: str) -> None:
    require(type(n) is int and n >= 1 and isinstance(word, str) and
            len(word) == 2 * n, (n, word))
    x = y = 0
    for step in word:
        require(step in ("N", "E"), (n, word))
        if step == "N":
            require(y < 2 * n, (n, word))
            y += 1
        else:
            require(x < y, (n, word))
            x += 1
    require(x <= 2 * n and y == 2 * n - x, (n, word, x, y))
    require(area(word) == len(path_cells(word)), (n, word))


def area_word(word: str) -> tuple[int, ...]:
    n = len(word) // 2
    x = y = 0
    values = []
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            values.append(capacity - x)
            y += 1
        else:
            require(step == "E", (word, step))
            x += 1
    return tuple(values)


def area(word: str) -> int:
    return sum(area_word(word))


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
            require(step == "E" and x < y, (word, step, x, y))
            x += 1
    require(len(word) == 2 * n, (n, word))
    return frozenset(cells)


def root_triangle(n: int) -> frozenset[tuple[int, int]]:
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def transformed_triangle(n: int) -> frozenset[tuple[int, int]]:
    return frozenset((a, b) for a in range(n)
                     for b in range(a, 2 * n - 1 - a))


def strict_partition(partition: tuple[int, ...]) -> None:
    require(all(type(part) is int and part > 0 for part in partition), partition)
    require(all(a > b for a, b in zip(partition, partition[1:])), partition)


def shifted_cells(partition: tuple[int, ...]) -> frozenset[tuple[int, int]]:
    strict_partition(partition)
    return frozenset((a, a + c) for a, length in enumerate(partition)
                     for c in range(length))


def word_from_ideal(n: int, ideal: frozenset[tuple[int, int]]) -> str:
    require(ideal <= root_triangle(n), (n, "ideal outside root triangle"))
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in row), (n, y, row, capacity))
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y,
                    (n, "E step", x, y, previous, new_x))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal,
            (n, result))
    validate_word(n, result)
    return result


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    shifted = shifted_cells(partition)
    require(shifted <= transformed_triangle(n), (n, partition))
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    require(root_filter <= root_triangle(n), (n, partition))
    ideal = root_triangle(n) - root_filter
    result = word_from_ideal(n, ideal)
    require(area(result) == n * n - sum(partition), (n, partition, result))
    return result


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    validate_word(n, word)
    ideal = path_cells(word)
    require(ideal <= root_triangle(n), (n, word))
    transformed = frozenset((i, 2 * n - 1 - j)
                            for i, j in root_triangle(n) - ideal)
    lengths = []
    a = 0
    while any(i == a for i, _ in transformed):
        row = sorted(j for i, j in transformed if i == a)
        require(row == list(range(a, a + len(row))), (n, word, row))
        lengths.append(len(row))
        a += 1
    result = tuple(lengths)
    require(shifted_cells(result) == transformed, (n, word, result))
    require(sum(result) == n * n - area(word), (n, word, result))
    return result


def cross_pair_target(n: int, i: int, j: int) -> tuple[int, ...]:
    validate_order(n)
    require(n >= 4, n)
    order = n - 1
    validate_pair(i, j)
    require(j <= order, (n, i, j))
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    staircase = tuple(range(2 * order - 1, 0, -2))
    tail = tuple(part - loss for part, loss in zip(staircase, losses)
                 if part - loss > 0)
    result = (2 * n - 2,) + tail
    strict_partition(result)
    require(sum(result) == n * n - 4, (n, i, j, result))
    return result


def decode_shallow_pair(word: str) -> dict:
    n = len(word) // 2
    validate_word(n, word)
    require(area(word) == 4, (n, word))
    cells = path_cells(word)
    require(len(cells) == 4 and (0, 2) not in cells, (n, word, cells))
    rows = sorted({y for _, y in cells})
    require(len(rows) == 4 and rows[:2] == [1, 2], (n, word, rows))
    h = rows[1] - 1
    i, j = rows[-2] - h, rows[-1] - h
    require(h == 1 and cells == pair_cells(i, j), (n, word, cells, i, j))
    return {"kind": "shallow_pair", "pair_i": i, "pair_j": j,
            "layer": i + j, "in_stable_range": i + j <= n - 2}


def p2(size: int) -> int:
    require(type(size) is int, size)
    return 0 if size < 0 else size // 2 + 1


def stable_pairs(n: int) -> list[tuple[int, int]]:
    validate_order(n)
    return [(i, j) for i in range(2, n - 1) for j in range(i + 1, n)
            if i + j <= n - 2]


def suffix_certificate(max_order: int = SUFFIX_MAX_ORDER) -> dict:
    require(type(max_order) is int and 1 <= max_order <= SUFFIX_MAX_ORDER, max_order)
    height_two = height_zero = 0
    for n in range(1, max_order + 1):
        for word in enumerate_paths(n):
            height = word.count("N") - word.count("E")
            if height == 2:
                lifted = word + "EE"
                validate_word(n + 1, lifted)
                require(path_cells(lifted) == path_cells(word),
                        (n, word, "EE cells"))
                height_two += 1
            if height == 0:
                lifted = word + "NE"
                validate_word(n + 1, lifted)
                require(path_cells(lifted) == path_cells(word),
                        (n, word, "NE cells"))
                height_zero += 1
    return {"path_orders": [1, max_order],
            "height_two_EE_lifts_checked": height_two,
            "height_zero_NE_lifts_checked": height_zero,
            "area_cells_preserved_in_every_check": True,
            "finite_replay_is_not_the_arbitrary_order_proof": True}


def pair_census(n: int, *, direct: bool = False, include_records: bool = False) -> dict:
    validate_order(n)
    require(n <= FORMULA_MAX_ORDER and not include_records or direct, (n, direct))
    require(not direct or n <= DIRECT_MAX_ORDER, n)
    stable_layers: Counter[int] = Counter()
    overflow_margins: Counter[int] = Counter()
    overflow_ages: Counter[int] = Counter()
    records = []
    total = stable = overflow = 0
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            coordinates = pair_coordinates(n, i, j)
            total += 1
            if coordinates["stable"]:
                stable += 1
                stable_layers[i + j] += 1
            else:
                overflow += 1
                overflow_margins[coordinates["overflow_margin"]] += 1
                overflow_ages[coordinates["age"]] += 1
            if direct or include_records:
                age = coordinates["age"]
                word = shallow_pair_word(i, j, age)
                target = cross_pair_target(n, i, j)
                cells = pair_cells(i, j)
                require(len(word) == 2 * n and area(word) == 4 and
                        path_cells(word) == cells and
                        path_from_partition(n, target) == word and
                        root_filter_partition(n, word) == target,
                        (n, i, j, word, target, cells))
                decoded = decode_shallow_pair(word)
                require(decoded["kind"] == "shallow_pair" and
                        (decoded["pair_i"], decoded["pair_j"]) == (i, j) and
                        decoded["layer"] == i + j and
                        decoded["in_stable_range"] == coordinates["stable"],
                        (n, i, j, decoded))
                if age == 0:
                    require(word == birth_word(i, j) and
                            word.count("N") - word.count("E") == 2,
                            (n, i, j, "birth height"))
                else:
                    previous = shallow_pair_word(i, j, age - 1)
                    suffix = "EE" if age == 1 else "NE"
                    require(word == previous + suffix and
                            path_cells(previous) == cells,
                            (n, i, j, age, "suffix"))
                if include_records:
                    records.append({**coordinates, "path_word": word,
                                    "target": list(target),
                                    "area_cells": [list(cell) for cell in sorted(cells)]})
    require((total, stable, overflow) ==
            (math.comb(n - 2, 2), stable_pair_count(n), overflow_pair_count(n)),
            (n, total, stable, overflow))
    require(stable == len(stable_pairs(n)), (n, stable))
    for k in range(1, n - 1):
        require(stable_layers[k] == p2(k - 5),
                (n, k, stable_layers[k], p2(k - 5)))
    result = {
        "n": n, "total_shallow_pairs": total,
        "stable_pair_count": stable, "overflow_pair_count": overflow,
        "stable_count_closed_form": "floor(max(n-5,0)^2/4)",
        "overflow_count_closed_form": "C(n-2,2)-floor(max(n-5,0)^2/4)",
        "stable_layers": integer_items(stable_layers),
        "overflow_margins": integer_items(overflow_margins),
        "overflow_ages": integer_items(overflow_ages),
        "all_age_margin_window_identities_checked": True,
        "direct_actual_paths_checked": direct,
    }
    if include_records:
        result["records"] = records
    return result


def rigidity_certificate() -> dict:
    representatives = []
    for i, j in ((2, 3), (2, 4), (3, 5), (4, 7)):
        birth = j + 1
        last_overflow = i + j + 1
        first_stable = i + j + 2
        cells = pair_cells(i, j)
        words = []
        for n in (birth, last_overflow, first_stable):
            word = shallow_pair_word(i, j, n - j - 1)
            validate_word(n, word)
            require(path_cells(word) == cells and area(word) == 4,
                    (n, i, j, word))
            coordinates = pair_coordinates(n, i, j)
            words.append({"n": n, "age": coordinates["age"],
                          "overflow_margin": coordinates["overflow_margin"],
                          "stable": coordinates["stable"], "path_word": word})
        require(not words[0]["stable"] and not words[1]["stable"] and
                words[2]["stable"], (i, j, words))
        representatives.append({"i": i, "j": j, "birth_order": birth,
                                "last_overflow_order": last_overflow,
                                "first_stable_order": first_stable,
                                "overflow_window_length": i + 1,
                                "area_cells": [list(cell) for cell in sorted(cells)],
                                "words": words})
    return {
        "representatives": representatives,
        "stable_reading_forces_every_fixed_cell_reading": True,
        "reason": "every fixed pair becomes stable at n=i+j+2 while its four cells remain fixed",
        "uniform_pair_only_rule_must_equal_i_plus_j": True,
        "n_dependent_or_nonlocal_rules_excluded_by_rigidity_alone": False,
        "actual_target_statistic_identified": False,
    }


def census_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "total_shallow_pairs", "stable_pair_count", "overflow_pair_count",
             "stable_layers", "overflow_margins", "overflow_ages")}


def build_analysis() -> dict:
    suffix = suffix_certificate()
    formula = [pair_census(n) for n in range(3, FORMULA_MAX_ORDER + 1)]
    direct = [pair_census(n, direct=True, include_records=True)
              for n in range(3, DIRECT_MAX_ORDER + 1)]
    for formula_row, direct_row in zip(formula, direct):
        require(census_signature(formula_row) == census_signature(direct_row),
                (direct_row["n"], "formula/direct shallow-pair census"))
    formula_positions = sum(row["total_shallow_pairs"] for row in formula)
    direct_positions = sum(row["total_shallow_pairs"] for row in direct)
    direct_stable = sum(row["stable_pair_count"] for row in direct)
    direct_overflow = sum(row["overflow_pair_count"] for row in direct)
    require(formula_positions == math.comb(FORMULA_MAX_ORDER - 1, 3) == 156849,
            formula_positions)
    require((direct_positions, direct_stable, direct_overflow) == (165, 34, 131),
            (direct_positions, direct_stable, direct_overflow))
    birth_paths = sum(1 for row in direct for record in row["records"]
                      if record["age"] == 0)
    suffix_paths = direct_positions - birth_paths
    require((birth_paths, suffix_paths) == (45, 120), (birth_paths, suffix_paths))
    return {
        "metadata": {
            "witness_kind": "area-four-shallow-overflow-window-round121-v1",
            "round": 121, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "closed_shallow_pair_words_proved": True,
            "suffix_area_cell_preservation_proved": True,
            "finite_overflow_window_and_census_proved": True,
            "uniform_fixed_cell_reading_rigidity_proved": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "complete_nonrecursive_distribution_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "formula_orders": [3, FORMULA_MAX_ORDER],
            "direct_actual_path_orders": [3, DIRECT_MAX_ORDER],
            "suffix_lemma_path_orders": [1, SUFFIX_MAX_ORDER],
            "main_build_has_no_saved_target_audit": True,
            "finite_replay_is_not_general_proof": True,
        },
        "definitions": {
            "birth_prefix_i2": "NNENEN",
            "birth_prefix_i_ge_3": "NNENEEN(EN)^(i-3)N",
            "birth_word_adjacent": "A_i EN for j=i+1",
            "birth_word_nonadjacent": "A_i EEN(EN)^(j-i-2)N for j>i+1",
            "word_at_age": "W for age 0; W EE(NE)^(age-1) for age>=1",
            "age": "n-j-1",
            "overflow_window": "0<=age<=i, equivalently j+1<=n<=i+j+1",
            "overflow_margin": "i+j-n+2=i+1-age",
            "stable_range": "age>=i+1, equivalently i+j<=n-2",
            "stable_pair_count": "floor(max(n-5,0)^2/4)",
            "overflow_pair_count": "C(n-2,2)-stable_pair_count",
            "fixed_cell_rigidity": "an n-independent reading equal to i+j on all stable pairs is i+j everywhere",
        },
        "arbitrary_order_theorems": {
            "height_two_EE_and_height_zero_NE_preserve_actual_area_cells": True,
            "closed_birth_and_age_words_are_the_unique_shallow_pair_paths": True,
            "every_pair_has_exactly_i_plus_1_overflow_orders": True,
            "stable_and_overflow_census_closed_forms": True,
            "uniform_fixed_cell_pair_reading_is_forced_to_i_plus_j": True,
            "saved_target_counterexamples_are_not_used_by_theorems_above": True,
            "actual_target_assignment_follows": False,
        },
        "suffix_certificate": suffix,
        "rigidity_certificate": rigidity_certificate(),
        "formula_orders": formula,
        "direct_path_orders": direct,
        "summary": {
            "formula_orders": len(formula),
            "formula_shallow_pair_positions": formula_positions,
            "direct_path_orders": len(direct),
            "direct_shallow_pair_paths": direct_positions,
            "direct_stable_pair_paths": direct_stable,
            "direct_overflow_pair_paths": direct_overflow,
            "direct_birth_paths": birth_paths,
            "direct_suffix_extension_paths": suffix_paths,
            "height_two_EE_lifts_checked": suffix["height_two_EE_lifts_checked"],
            "height_zero_NE_lifts_checked": suffix["height_zero_NE_lifts_checked"],
            "uniform_fixed_cell_reading_rigidity_proved": True,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def replay(path: Path, expected_hash: str | None = None) -> dict:
    raw_text = path.read_text(encoding="utf-8")
    actual_hash = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()
    if expected_hash is not None:
        require(actual_hash == expected_hash, (actual_hash, expected_hash))
    raw = json.loads(raw_text)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field-level independent replay mismatch")
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, sort_keys=True,
                              separators=(",", ":")) + "\n"
    require(raw_text == rebuilt_text, "byte-level independent replay mismatch")
    return {
        "witness": str(path), "sha256": actual_hash,
        "field_identical": True, "byte_identical": True,
        "formula_shallow_pair_positions": rebuilt["summary"]["formula_shallow_pair_positions"],
        "direct_shallow_pair_paths": rebuilt["summary"]["direct_shallow_pair_paths"],
        "direct_overflow_pair_paths": rebuilt["summary"]["direct_overflow_pair_paths"],
        "height_two_EE_lifts_checked": rebuilt["summary"]["height_two_EE_lifts_checked"],
        "height_zero_NE_lifts_checked": rebuilt["summary"]["height_zero_NE_lifts_checked"],
        "uniform_fixed_cell_reading_rigidity_proved": True,
        "project_module_imported": False, "target_file_read": False,
        "solver_used": False, "writes_files": False,
        "actual_target_assignment_identified": False,
        "original_problem_solved": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    try:
        result = replay(Path(args.witness), args.sha256)
    except Exception as exc:
        raise SystemExit(f"replay failed: {exc}") from exc
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
