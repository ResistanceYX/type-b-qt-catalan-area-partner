#!/usr/bin/env python3
"""Standard-library, target-free independent replay of the round-119 witness."""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四局部行几何.json"
DETAILED_MAX_ORDER = 14
FORMULA_MAX_ORDER = 100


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


def validate_pair(n: int, i: int, j: int) -> None:
    validate_order(n)
    require(n >= 4 and type(i) is int and type(j) is int and
            2 <= i < j <= n - 1, (n, i, j))


def staircase(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 1, n)
    return tuple(range(2 * n - 1, 0, -2))


def strict_partition(partition: tuple[int, ...]) -> None:
    require(all(type(part) is int and part > 0 for part in partition), partition)
    require(all(a > b for a, b in zip(partition, partition[1:])), partition)


def target_from_losses(n: int, losses: list[int]) -> tuple[int, ...]:
    full = staircase(n)
    require(len(losses) == n and all(type(x) is int and 0 <= x <= part
                                    for x, part in zip(losses, full)), (n, losses))
    target = tuple(part - loss for part, loss in zip(full, losses) if part - loss > 0)
    strict_partition(target)
    require(sum(target) == n * n - sum(losses), (n, losses, target))
    return target


def area_cells_from_losses(n: int, losses: list[int]) -> frozenset[tuple[int, int]]:
    target_from_losses(n, losses)
    cells = frozenset((a, a + b) for a, loss in enumerate(losses)
                      for b in range(1, loss + 1))
    require(len(cells) == sum(losses) and
            all(0 <= a < b and a + b <= 2 * n - 1 for a, b in cells), (n, losses))
    return cells


def joint_exponent(n: int, k: int) -> int:
    require(type(n) is int and n >= 1 and type(k) is int, (n, k))
    return n * n - 2 * n - 2 * (k - 1)


def conditional_exponent(n: int, k: int) -> int:
    validate_order(n)
    require(type(k) is int and 1 <= k <= n - 2, (n, k))
    return joint_exponent(n, k)


def coordinates_from_cells(n: int, cells: frozenset[tuple[int, int]]) -> dict:
    require(type(n) is int and n >= 1 and isinstance(cells, frozenset), (n, type(cells)))
    require(cells and all(0 <= x < y and x + y <= 2 * n - 1 for x, y in cells),
            (n, cells))
    rows = sorted({y for _, y in cells}, reverse=True)
    eta = sum(y == 2 for _, y in cells)
    deepest = rows[0]
    result = {
        "nonempty_rows_descending": rows,
        "second_row_cell_count": eta,
        "deepest_row": deepest,
        "deepest_exponent": joint_exponent(n, deepest - 2),
        "second_deepest_row": None,
        "joint_layer": None,
        "joint_exponent": None,
    }
    if len(rows) >= 2:
        k = rows[0] + rows[1] - 2 * eta
        result.update({"second_deepest_row": rows[1], "joint_layer": k,
                       "joint_exponent": joint_exponent(n, k)})
    return result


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
    require(len(word) == 2 * n and len(cells) >= 0, (n, word))
    return frozenset(cells)


def coordinates(word: str) -> dict:
    n = len(word) // 2
    cells = path_cells(word)
    require(len(cells) == sum(research_area_word(word)), (n, word))
    return coordinates_from_cells(n, cells)


def research_area_word(word: str) -> tuple[int, ...]:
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


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    strict_partition(partition)
    shifted = frozenset((a, a + c) for a, length in enumerate(partition)
                        for c in range(length))
    triangle = frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                         if i < j and i + j <= 2 * n - 1)
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    require(root_filter <= triangle, (n, partition))
    ideal = triangle - root_filter
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, partition, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(x < y, (n, partition, "E step"))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal, (n, partition, result))
    return result


def partition_from_word(n: int, word: str) -> tuple[int, ...]:
    ideal = path_cells(word)
    triangle = frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                         if i < j and i + j <= 2 * n - 1)
    require(ideal <= triangle, (n, word))
    transformed = frozenset((i, 2 * n - 1 - j) for i, j in triangle - ideal)
    lengths = []
    a = 0
    while any(i == a for i, _ in transformed):
        row = sorted(j for i, j in transformed if i == a)
        require(row == list(range(a, a + len(row))), (n, word, row))
        lengths.append(len(row))
        a += 1
    result = tuple(lengths)
    shifted = frozenset((a, a + c) for a, length in enumerate(result)
                        for c in range(length))
    require(shifted == transformed, (n, word, result))
    return result


def all_pairs(n: int) -> list[tuple[int, int]]:
    validate_order(n)
    if n == 3:
        return []
    return [(i, j) for i in range(2, n - 1) for j in range(i + 1, n)]


def diagonal_losses(n: int, r: int) -> list[int]:
    validate_row(n, r)
    losses = [0] * n
    losses[0], losses[1] = 2, 1
    losses[r - 1] += 1
    return losses


def diagonal_word(n: int, r: int) -> str:
    validate_row(n, r)
    if (n, r) == (3, 3):
        return "NNNEEN"
    if r == 3:
        return "NNN" + "EE" + "N" + "EE" + "NE" * (n - 4)
    if r == n:
        return "NNN" + "EEE" + "NE" * (n - 4) + "NN"
    return "NNN" + "EEE" + "NE" * (r - 4) + "NN" + "EE" + "NE" * (n - r - 1)


def diagonal_record(n: int, r: int, *, detailed: bool = False) -> dict:
    losses = diagonal_losses(n, r)
    target = target_from_losses(n, losses)
    require(sum(target) == n * n - 4, (n, r, target))
    cells = area_cells_from_losses(n, losses)
    require(cells == frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)}), (n, r, cells))
    read = coordinates_from_cells(n, cells)
    expected = joint_exponent(n, r - 2)
    require(read["deepest_row"] == r and read["joint_layer"] == r - 2 and
            read["deepest_exponent"] == read["joint_exponent"] == expected,
            (n, r, read))
    next_read = coordinates_from_cells(n + 1, cells)
    require(next_read["joint_layer"] == r - 2 and
            next_read["joint_exponent"] - expected == 2 * n - 1, (n, r, next_read))
    suffix = "EE" if r == n else "NE"
    record = {
        "n": n, "r": r, "target": list(target), "row_losses": losses,
        "area_cells": [list(cell) for cell in sorted(cells)],
        "deepest_row": r, "second_deepest_row": read["second_deepest_row"],
        "second_row_cell_count": read["second_row_cell_count"],
        "joint_layer": r - 2, "joint_exponent": expected,
        "deepest_exponent": read["deepest_exponent"],
        "fixed_r_next_layer": next_read["joint_layer"],
        "fixed_r_exponent_increment": 2 * n - 1, "path_lift_suffix": suffix,
    }
    if detailed:
        word = diagonal_word(n, r)
        require(path_from_partition(n, target) == word and
                partition_from_word(n, word) == target and
                coordinates(word) == read and len(path_cells(word)) == 4,
                (n, r, word, target))
        require(word + suffix == diagonal_word(n + 1, r), (n, r, word))
        record["path_word"] = word
    return record


def pair_losses(n: int, i: int, j: int) -> list[int]:
    validate_pair(n, i, j)
    losses = [0] * n
    losses[0] = losses[1] = losses[i] = losses[j] = 1
    return losses


def pair_record(n: int, i: int, j: int) -> dict:
    losses = pair_losses(n, i, j)
    target = target_from_losses(n, losses)
    require(sum(target) == n * n - 4, (n, i, j, target))
    cells = area_cells_from_losses(n, losses)
    require(cells == frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)}),
            (n, i, j, cells))
    read = coordinates_from_cells(n, cells)
    expected = joint_exponent(n, i + j)
    require(read["deepest_row"] == j + 1 and read["second_deepest_row"] == i + 1 and
            read["second_row_cell_count"] == 1 and read["joint_layer"] == i + j and
            read["joint_exponent"] == expected, (n, i, j, read))
    discrepancy = read["deepest_exponent"] - expected
    require(discrepancy == 2 * (i + 1), (n, i, j, discrepancy))
    word = path_from_partition(n, target)
    require(path_cells(word) == cells and partition_from_word(n, word) == target and
            len(path_cells(word)) == 4 and coordinates(word) == read,
            (n, i, j, word, target))
    return {
        "n": n, "i": i, "j": j, "target": list(target), "row_losses": losses,
        "area_cells": [list(cell) for cell in sorted(cells)],
        "deepest_row": j + 1, "second_deepest_row": i + 1,
        "second_row_cell_count": 1, "joint_layer": i + j,
        "joint_exponent": expected, "deepest_exponent": read["deepest_exponent"],
        "deepest_only_discrepancy": discrepancy,
        "stable_for_shallow_fan": i + j <= n - 2, "path_word": word,
    }


def deep_losses(n: int) -> list[int]:
    validate_order(n)
    require(n >= 4, n)
    return [1] + [0] * (n - 3) + [2, 1]


def deep_record(n: int, *, detailed: bool = False) -> dict:
    require(type(n) is int and n >= 4, n)
    losses = deep_losses(n)
    target = target_from_losses(n, losses)
    expected_target = (2 * n - 2,) + tuple(range(2 * n - 3, 4, -2)) + (1,)
    require(target == expected_target and sum(target) == n * n - 4, (n, target))
    cells = area_cells_from_losses(n, losses)
    require(cells == frozenset({(0, 1), (n - 2, n - 1), (n - 2, n), (n - 1, n)}),
            (n, cells))
    read = coordinates_from_cells(n, cells)
    k = 2 * n - 1
    require(read["deepest_row"] == n and read["second_deepest_row"] == n - 1 and
            read["second_row_cell_count"] == 0 and read["joint_layer"] == k and
            read["joint_exponent"] == n * n - 6 * n + 4 and k > n - 2, (n, read))
    word = "NN" + "EE" + "NE" * (n - 4) + "NNN" + "E"
    require(len(word) == 2 * n, (n, word))
    record = {
        "n": n, "target": list(target), "row_losses": losses,
        "path_word": word, "area_cells": [list(cell) for cell in sorted(cells)],
        "deepest_row": n, "second_deepest_row": n - 1,
        "second_row_cell_count": 0, "joint_layer": k,
        "joint_exponent": read["joint_exponent"], "stable_layer_maximum": n - 2,
        "out_of_stable_range": True, "tail_deficit": 3,
        "loss_class": "nonrecursive_unit_first_loss",
        "construction": "cross-lift of the order-(n-1) maximally recursive area-three descendant of the order-two j=1 target",
    }
    if detailed:
        require(path_from_partition(n, target) == word and
                partition_from_word(n, word) == target and path_cells(word) == cells and
                len(path_cells(word)) == 4 and coordinates(word) == read,
                (n, target, word))
        require(sum(losses[1:]) == 3 and losses[0] == 1, (n, losses))
        record["direct_nonrecursive_target_membership_checked"] = True
    return record


def polynomial_terms(poly: Counter[int]) -> list[list[int]]:
    return [[exponent, poly[exponent]] for exponent in sorted(poly, reverse=True)]


def canonical_assignment(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(1, n - 1))


def reversed_assignment(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(n - 2, 0, -1))


def persistent_assignment(n: int, *, anchored: bool) -> tuple[int, ...]:
    result = list(canonical_assignment(n))
    if not anchored and n >= 4:
        result[0], result[1] = result[1], result[0]
    if anchored and n >= 5:
        result[1], result[2] = result[2], result[1]
    return tuple(result)


def alternative_assignments(n: int) -> dict[str, tuple[int, ...]]:
    return {
        "canonical": canonical_assignment(n),
        "reversal": reversed_assignment(n),
        "persistent_unanchored_swap": persistent_assignment(n, anchored=False),
        "persistent_anchored_swap": persistent_assignment(n, anchored=True),
    }


def p2(size: int) -> int:
    require(type(size) is int, size)
    return 0 if size < 0 else size // 2 + 1


def order_certificate(n: int, *, detailed: bool = False) -> dict:
    validate_order(n)
    diagonals = [diagonal_record(n, r, detailed=detailed)
                 for r in range(3, n + 1)]
    if detailed:
        pairs = [pair_record(n, i, j) for i, j in all_pairs(n)]
    else:
        pairs = []
        for i, j in all_pairs(n):
            validate_pair(n, i, j)
            read = coordinates_from_cells(n, frozenset(
                {(0, 1), (1, 2), (i, i + 1), (j, j + 1)}))
            require(read["deepest_row"] == j + 1 and
                    read["second_deepest_row"] == i + 1 and
                    read["second_row_cell_count"] == 1 and
                    read["joint_layer"] == i + j and
                    read["deepest_exponent"] - joint_exponent(n, i + j) == 2 * (i + 1),
                    (n, i, j, read))
            pairs.append({"joint_layer": i + j,
                          "stable_for_shallow_fan": i + j <= n - 2})
    deep = deep_record(n, detailed=detailed) if n >= 4 else None
    stable = [row for row in pairs if row["stable_for_shallow_fan"]]
    expected_stable = [(i, j) for i, j in all_pairs(n) if i + j <= n - 2]
    require(len(stable) == len(expected_stable), (n, len(stable)))
    shallow = Counter(row["joint_layer"] for row in diagonals)
    shallow.update(row["joint_layer"] for row in stable)
    layers = []
    for k in range(1, n - 1):
        pair_count = p2(k - 5)
        expected = 1 + pair_count
        require(shallow[k] == expected and set(shallow) == set(range(1, n - 1)),
                (n, k, shallow))
        layers.append({"k": k, "exponent": conditional_exponent(n, k),
                       "j2_diagonal": 1, "stable_cross_pairs": pair_count,
                       "joint_reading_coefficient": shallow[k]})
    mismatches = {}
    for name, assignment in alternative_assignments(n).items():
        count = 0
        for r in range(3, n + 1):
            actual = diagonals[r - 3]["joint_exponent"]
            formal = conditional_exponent(n, assignment[r - 3])
            require(actual - formal == 2 * (assignment[r - 3] - (r - 2)),
                    (n, r, name, actual, formal))
            count += actual != formal
        mismatches[name] = count
    require(mismatches["canonical"] == 0 and
            mismatches["reversal"] == n - 2 - int(n % 2 == 1) and
            mismatches["persistent_unanchored_swap"] >= 0 and
            mismatches["persistent_anchored_swap"] >= 0, (n, mismatches))
    result = {
        "n": n, "diagonal_path_count": n - 2,
        "all_cross_pair_count": len(pairs), "stable_cross_pair_count": len(stable),
        "shallow_path_count": n - 2 + len(stable),
        "shallow_layers": layers,
        "shallow_polynomial": polynomial_terms(Counter({
            row["exponent"]: row["joint_reading_coefficient"] for row in layers})),
        "alternative_assignment_mismatch_counts": mismatches,
        "fixed_r_lifts_checked": n - 2,
        "deepest_row_distinguishes_every_diagonal_r": True,
        "joint_reading_realizes_shallow_fan": True,
        "deep_family_layer": None if deep is None else deep["joint_layer"],
        "deep_family_out_of_stable_range": deep is not None,
    }
    if detailed:
        result.update({"diagonal_records": diagonals, "cross_pair_records": pairs,
                       "deep_family_record": deep})
    return result


def build_analysis() -> dict:
    orders = [order_certificate(n, detailed=n <= DETAILED_MAX_ORDER)
              for n in range(3, FORMULA_MAX_ORDER + 1)]
    diagonal_positions = sum(n - 2 for n in range(3, FORMULA_MAX_ORDER + 1))
    pair_positions = sum(len(all_pairs(n)) for n in range(3, FORMULA_MAX_ORDER + 1))
    stable_positions = sum(sum(i + j <= n - 2 for i, j in all_pairs(n))
                           for n in range(3, FORMULA_MAX_ORDER + 1))
    detailed_diagonals = sum(n - 2 for n in range(3, DETAILED_MAX_ORDER + 1))
    detailed_pairs = sum(len(all_pairs(n)) for n in range(3, DETAILED_MAX_ORDER + 1))
    require((len(orders), diagonal_positions, detailed_diagonals) == (98, 4851, 78),
            (len(orders), diagonal_positions, detailed_diagonals))
    require(pair_positions == 156849 and detailed_pairs == 286,
            (pair_positions, detailed_pairs))
    return {
        "metadata": {
            "witness_kind": "area-four-local-row-geometry-round119-v1",
            "round": 119, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "row_loss_area_ideal_formula_proved": True,
            "diagonal_deepest_row_and_joint_layer_proved": True,
            "fixed_r_lift_readability_proved": True,
            "cross_pair_area_ideal_and_joint_layer_proved": True,
            "shallow_fan_distribution_proved_conditionally_on_layer_framework": True,
            "deep_infinite_obstruction_family_proved": True,
            "complete_nonrecursive_three_fan_realized": False,
            "complete_area_four_statistic_constructed": False,
            "actual_layer_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "stable_three_fan_rule_proved": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "generation": {
            "formula_orders": [3, FORMULA_MAX_ORDER],
            "detailed_path_orders": [3, DETAILED_MAX_ORDER],
            "all_cross_pairs_replayed_in_detailed_orders": True,
            "deep_obstruction_orders": [4, FORMULA_MAX_ORDER],
            "finite_replay_is_not_general_proof": True,
            "main_build_has_no_saved_target_audit": True,
        },
        "definitions": {
            "row_loss": "ell_a=delta_(n,a)-mu_a in padded staircase coordinates",
            "area_ideal_from_losses": "I={(a,a+b):1<=b<=ell_a}",
            "H": "deepest nonempty area row",
            "eta": "number of area cells in row y=2",
            "y1_y2": "two deepest distinct nonempty rows, y1>y2",
            "K": "y1+y2-2*eta",
            "S": "n^2-2n-2*(K-1)",
            "deepest_only_exponent": "n^2-2n-2*(H-3)",
            "diagonal": "H=r, K=r-2, S=n^2-2n-2*(r-3)",
            "cross_pair": "I={(0,1),(1,2),(i,i+1),(j,j+1)}, K=i+j",
            "deepest_only_pair_loss": "S_H-s_pair=2*(i+1)",
            "shallow_fan": "coefficient at layer k is 1+p2(k-5), 1<=k<=n-2",
            "deep_losses": "(1,0,...,0,2,1), with n-3 internal zero entries",
            "deep_path": "N^2E^2(NE)^(n-4)N^3E",
            "deep_area_ideal": "{(0,1),(n-2,n-1),(n-2,n),(n-1,n)}",
            "deep_obstruction": "K=2n-1>n-2 for every n>=4",
            "alternative_assignment_difference": "S-s_ell=2*(ell_n(r)-(r-2))",
        },
        "arbitrary_order_theorems": {
            "row_loss_complement_gives_initial_cells_in_each_area_row": True,
            "diagonal_H_is_r_and_K_is_r_minus_2_without_exception": True,
            "fixed_r_path_lift_preserves_K_and_adds_2n_minus_1_to_S": True,
            "cross_pair_formula_holds_for_every_2_le_i_lt_j_le_n_minus_1": True,
            "joint_reading_unifies_diagonal_and_cross_pair_coordinates": True,
            "stable_shallow_coefficients_are_one_plus_p2": True,
            "deepest_row_alone_loses_the_pair_coordinate_i": True,
            "deep_family_has_K_2n_minus_1_and_is_always_out_of_range": True,
            "geometry_does_not_prove_actual_target_assignment": True,
        },
        "orders": orders,
        "summary": {
            "formula_orders": len(orders),
            "formula_diagonal_positions": diagonal_positions,
            "formula_cross_pair_positions": pair_positions,
            "formula_stable_cross_pair_positions": stable_positions,
            "detailed_orders": DETAILED_MAX_ORDER - 2,
            "detailed_diagonal_records": detailed_diagonals,
            "detailed_cross_pair_records": detailed_pairs,
            "deep_family_records": FORMULA_MAX_ORDER - 3,
            "fixed_r_lift_checks": diagonal_positions,
            "shallow_coefficient_formula": "1+p2(k-5)",
            "deep_obstruction_formula": "K=2n-1>n-2",
            "actual_target_assignment_identified": False,
            "complete_nonrecursive_three_fan_realized": False,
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
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, separators=(",", ":")) + "\n"
    require(raw_text == rebuilt_text, "byte-level independent replay mismatch")
    return {
        "witness": str(path), "sha256": actual_hash,
        "field_identical": True, "byte_identical": True,
        "formula_diagonal_positions": rebuilt["summary"]["formula_diagonal_positions"],
        "formula_cross_pair_positions": rebuilt["summary"]["formula_cross_pair_positions"],
        "deep_family_records": rebuilt["summary"]["deep_family_records"],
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
