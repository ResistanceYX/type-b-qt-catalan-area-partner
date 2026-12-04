#!/usr/bin/env python3
"""Standard-library, target-free independent replay of the round-120 witness."""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四深层秩解码.json"
MAX_LAYER = 60
DIRECT_MAX_ORDER = 12
FORMULA_MAX_ORDER = 100


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def candidate_exponent(n: int, k: int) -> int:
    validate_order(n)
    require(type(k) is int and k >= 1, (n, k))
    return n * n - 2 * n - 2 * (k - 1)


def conditional_exponent(n: int, k: int) -> int:
    validate_order(n)
    require(type(k) is int and 1 <= k <= n - 2, (n, k))
    return candidate_exponent(n, k)


def layer_from_rank(rho: int) -> int:
    require(type(rho) is int and rho >= 1, rho)
    root = math.isqrt(8 * rho + 1)
    root += root * root < 8 * rho + 1
    k = 1 + root // 2
    require(math.comb(k - 1, 2) < rho <= math.comb(k, 2), (rho, k))
    return k


def j1(order: int) -> tuple:
    require(type(order) is int and order >= 2, order)
    return ("j1", order, None, None)


def pair(order: int, i: int, j: int) -> tuple:
    require(type(order) is int and order >= 3 and type(i) is int and
            type(j) is int and 2 <= i < j <= order, (order, i, j))
    return ("pair", order, i, j)


def minimum_layer(base: tuple) -> int:
    return base[1] - 1 if base[0] == "j1" else base[1]


def base_record(base: tuple) -> dict:
    kind, order, i, j = base
    m = minimum_layer(base)
    return {"kind": kind, "base_order": order, "pair_i": i, "pair_j": j,
            "minimum_layer": m, "first_deep_order": m + 2}


def newborn_count(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    return 1 + math.comb(k - 1, 2)


def newborn_bases(k: int) -> list[tuple]:
    require(type(k) is int and k >= 1, k)
    rows = [j1(k + 1)]
    if k >= 3:
        rows.extend(pair(k, i, j) for i in range(2, k)
                    for j in range(i + 1, k + 1))
    require(len(rows) == newborn_count(k), k)
    return rows


def eligible_count(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    return k + math.comb(k, 3)


def cumulative_quota(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    return math.comb(k, 2)


def backlog_count(k: int) -> int:
    require(type(k) is int and k >= 0, k)
    if k == 0:
        return 0
    value = eligible_count(k) - cumulative_quota(k)
    require(value == k * (k * k - 6 * k + 11) // 6 and value >= 1, (k, value))
    return value


def candidate_count(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    return backlog_count(k - 1) + newborn_count(k)


def oldest_first_assignment(max_layer: int) -> list[list[tuple]]:
    require(type(max_layer) is int and 1 <= max_layer <= 250, max_layer)
    backlog = []
    assignment = []
    for k in range(1, max_layer + 1):
        candidates = backlog + newborn_bases(k)
        require(len(candidates) == candidate_count(k), k)
        selected = candidates[:k - 1]
        backlog = candidates[k - 1:]
        require(len(selected) == k - 1 and len(backlog) == backlog_count(k), k)
        assignment.append(selected)
    return assignment


def pair_offset(order: int, i: int, j: int) -> int:
    pair(order, i, j)
    q = (i - 2) * order + j - i - i * (i - 1) // 2
    direct = sum(order - a for a in range(2, i)) + j - i - 1
    require(q == direct and 0 <= q < math.comb(order - 1, 2), (order, i, j, q))
    return q


def base_rank(base: tuple) -> int:
    kind, order, i, j = base
    if kind == "j1":
        j1(order)
        rho = order - 1 + math.comb(order - 2, 3)
    else:
        require(kind == "pair" and i is not None and j is not None, base)
        pair(order, i, j)
        rho = order + 1 + math.comb(order - 1, 3) + pair_offset(order, i, j)
    require(rho >= 1, (base, rho))
    return rho


def base_from_descriptor(descriptor: dict) -> tuple:
    if descriptor["kind"] == "j1":
        return j1(descriptor["birth_order"])
    require(descriptor["kind"] == "pair", descriptor)
    return pair(descriptor["birth_order"], descriptor["pair_i"], descriptor["pair_j"])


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


def area_cells_from_losses(n: int, losses: list[int]) -> frozenset:
    target_from_losses(n, losses)
    cells = frozenset((a, a + b) for a, loss in enumerate(losses)
                      for b in range(1, loss + 1))
    require(len(cells) == sum(losses) and
            all(0 <= a < b and a + b <= 2 * n - 1 for a, b in cells), (n, losses))
    return cells


def diagonal_losses(n: int, r: int) -> list[int]:
    validate_order(n)
    require(type(r) is int and 3 <= r <= n, (n, r))
    losses = [0] * n
    losses[0], losses[1] = 2, 1
    losses[r - 1] += 1
    return losses


def shallow_pair_losses(n: int, i: int, j: int) -> list[int]:
    validate_order(n)
    require(n >= 4 and type(i) is int and type(j) is int and
            2 <= i < j <= n - 1, (n, i, j))
    losses = [0] * n
    losses[0] = losses[1] = losses[i] = losses[j] = 1
    return losses


def cells_from_coordinates(n: int, descriptor: dict) -> frozenset:
    validate_order(n)
    kind = descriptor["kind"]
    if kind == "diagonal":
        r = descriptor["r"]
        require(type(r) is int and 3 <= r <= n, (n, descriptor))
        return frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)})
    h = descriptor["height_h"]
    require(type(h) is int and h >= 1 and descriptor["birth_order"] == n - h,
            (n, descriptor))
    if kind == "shallow_pair":
        i, j = descriptor["pair_i"], descriptor["pair_j"]
        require(h == 1 and n >= 4 and type(i) is int and type(j) is int and
                2 <= i < j <= n - 1, (n, descriptor))
        return frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)})
    if kind == "j1":
        require(descriptor["birth_order"] >= 2 and h >= 1, (n, descriptor))
        return frozenset({(0, 1), (h, h + 1), (h, h + 2), (h + 1, h + 2)})
    require(kind == "pair", (n, descriptor))
    b, i, j = descriptor["birth_order"], descriptor["pair_i"], descriptor["pair_j"]
    require(h >= 2 and b >= 3 and type(i) is int and type(j) is int and
            2 <= i < j <= b, (n, descriptor))
    return frozenset({(0, 1), (h, h + 1),
                      (h + i - 1, h + i), (h + j - 1, h + j)})


def descriptor_losses(n: int, descriptor: dict) -> list[int]:
    validate_order(n)
    kind = descriptor["kind"]
    if kind == "diagonal":
        return diagonal_losses(n, descriptor["r"])
    h, b = descriptor["height_h"], descriptor["birth_order"]
    require(b == n - h, (n, descriptor))
    if kind == "shallow_pair":
        return shallow_pair_losses(n, descriptor["pair_i"], descriptor["pair_j"])
    lifts = h - 1
    require(type(lifts) is int and lifts >= 0, (n, descriptor))
    if kind == "j1":
        require(b >= 2, (n, descriptor))
        base_losses = [2, 1] + [0] * (b - 2)
    else:
        require(kind == "pair" and b >= 3 and lifts >= 1, (n, descriptor))
        i, j = descriptor["pair_i"], descriptor["pair_j"]
        pair(b, i, j)
        base_losses = [0] * b
        base_losses[0] = base_losses[i - 1] = base_losses[j - 1] = 1
    losses = [1] + [0] * lifts + base_losses
    require(len(losses) == n and sum(losses) == 4, (n, descriptor, losses))
    return losses


def validate_descriptor(n: int, descriptor: dict) -> tuple:
    losses = descriptor_losses(n, descriptor)
    target = target_from_losses(n, losses)
    cells = area_cells_from_losses(n, losses)
    expected = cells_from_coordinates(n, descriptor)
    require(cells == expected and len(cells) == 4 and sum(target) == n * n - 4,
            (n, descriptor, cells, expected, target))
    return target, cells


def decode_area_cells(n: int, cells: frozenset) -> dict:
    validate_order(n)
    require(isinstance(cells, frozenset) and len(cells) == 4 and
            all(0 <= x < y and x + y <= 2 * n - 1 for x, y in cells),
            (n, cells))
    if (0, 2) in cells:
        r = max(y for _, y in cells)
        descriptor = {"kind": "diagonal", "r": r}
    else:
        rows = sorted({y for _, y in cells})
        require(rows and rows[0] == 1 and len(rows) in (3, 4), (n, cells, rows))
        h, b = rows[1] - 1, n - (rows[1] - 1)
        if len(rows) == 3:
            descriptor = {"kind": "j1", "height_h": h, "birth_order": b}
            rho = base_rank(j1(b))
        else:
            i, j = rows[-2] - h, rows[-1] - h
            if h == 1:
                descriptor = {"kind": "shallow_pair", "height_h": h,
                              "birth_order": b, "pair_i": i, "pair_j": j}
            else:
                descriptor = {"kind": "pair", "height_h": h, "birth_order": b,
                              "pair_i": i, "pair_j": j}
                rho = base_rank(pair(b, i, j))
        if descriptor["kind"] in ("j1", "pair"):
            descriptor.update({"rank": rho, "layer": layer_from_rank(rho)})
    if descriptor["kind"] == "diagonal":
        k = descriptor["r"] - 2
        descriptor["layer"] = k
    elif descriptor["kind"] == "shallow_pair":
        k = descriptor["pair_i"] + descriptor["pair_j"]
        descriptor["layer"] = k
    else:
        k = descriptor["layer"]
    validate_descriptor(n, descriptor)
    require(cells == cells_from_coordinates(n, descriptor), (n, cells, descriptor))
    descriptor["candidate_exponent"] = candidate_exponent(n, k)
    descriptor["in_stable_range"] = 1 <= k <= n - 2
    return descriptor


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


def path_cells(word: str) -> frozenset:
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


def decode_word(word: str) -> dict:
    n = len(word) // 2
    validate_word(n, word)
    require(sum(area_word(word)) == 4, (n, word))
    return decode_area_cells(n, path_cells(word))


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
    require(len(result) == 2 * n and path_cells(result) == ideal,
            (n, partition, result))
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
    strict_partition(result)
    return result


def nonrecursive_records(n: int) -> list[dict]:
    validate_order(n)
    full = staircase(n)
    records = []

    def visit(row: int, remaining: int, parts: list[int], losses: list[int]) -> None:
        if row == n:
            if remaining:
                return
            partition = tuple(part for part in parts if part)
            if any(partition[i] <= partition[i + 1]
                   for i in range(len(partition) - 1)):
                return
            deficit = sum(losses[1:])
            if deficit == 4:
                return
            require(deficit in (2, 3) and sum(losses) == 4 and
                    sum(partition) == n * n - 4, (n, partition, losses))
            records.append({"partition": list(partition), "row_losses": losses,
                            "tail_deficit": deficit})
            return
        original = full[row]
        for loss in range(min(4, remaining, original) + 1):
            part = original - loss
            if parts:
                previous = parts[-1]
                if previous == 0:
                    if part != 0:
                        continue
                elif previous <= part:
                    continue
            visit(row + 1, remaining - loss, parts + [part], losses + [loss])

    visit(0, 4, [], [])
    records.sort(key=lambda row: tuple(row["partition"]), reverse=True)
    expected = 2 * n - 4 + math.comb(n - 1, 3)
    require(len(records) == expected and
            len({tuple(row["partition"]) for row in records}) == expected,
            (n, len(records), expected))
    return records


def p2(size: int) -> int:
    require(type(size) is int, size)
    return 0 if size < 0 else size // 2 + 1


def fan_value(k: int) -> int:
    require(type(k) is int and k >= 1, k)
    return k + p2(k - 5)


def stable_pairs(n: int) -> list[tuple[int, int]]:
    validate_order(n)
    return [(i, j) for i in range(2, n - 1) for j in range(i + 1, n)
            if i + j <= n - 2]


def area_three_target_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return 0 if n == 1 else n - 1 + math.comb(n, 3)


def polynomial_terms(poly: Counter) -> list[list[int]]:
    return [[exponent, poly[exponent]] for exponent in sorted(poly, reverse=True)
            if poly[exponent]]


def rank_certificate(oldest: list[list[tuple]]) -> dict:
    require(len(oldest) == MAX_LAYER, len(oldest))
    global_order = [base for m in range(1, MAX_LAYER + 1)
                    for base in newborn_bases(m)]
    require(len(global_order) == eligible_count(MAX_LAYER), len(global_order))
    require(len(set(global_order)) == len(global_order), "global base collision")
    locations = {base: k for k, layer in enumerate(oldest, 1) for base in layer}
    for rho, base in enumerate(global_order, 1):
        require(base_rank(base) == rho, (rho, base, base_rank(base)))
        k = layer_from_rank(rho)
        require(k >= minimum_layer(base), (rho, base, k))
        if k <= MAX_LAYER:
            require(locations[base] == k, (rho, base, k, locations.get(base)))
        else:
            require(base not in locations, (rho, base, k))
    selected = [(base, k) for k, layer in enumerate(oldest, 1) for base in layer]
    require(len(selected) == cumulative_quota(MAX_LAYER) == 1770, len(selected))
    require([base_rank(base) for base, _ in selected] == list(range(1, 1771)),
            "selected ranks are not the initial global-order segment")
    require(all(layer_from_rank(base_rank(base)) == k for base, k in selected),
            "rank-to-layer queue mismatch")
    layers = [{"k": k, "rank_start": math.comb(k - 1, 2) + 1,
               "rank_end": math.comb(k, 2), "quota": k - 1,
               "selected_count": len(oldest[k - 1]),
               "eligible_count": eligible_count(k),
               "forced_backlog": backlog_count(k)}
              for k in range(1, MAX_LAYER + 1)]
    examples = [j1(b) for b in range(2, 8)] + [
        pair(3, 2, 3), pair(4, 2, 3), pair(4, 2, 4), pair(4, 3, 4)]
    worked = []
    for base in examples:
        rho = base_rank(base)
        worked.append({**base_record(base), "rank": rho,
                       "layer": layer_from_rank(rho)})
    expected = [(1, 2), (2, 3), (3, 3), (5, 4), (9, 5), (16, 7),
                (4, 4), (6, 4), (7, 5), (8, 5)]
    require([(row["rank"], row["layer"]) for row in worked] == expected, worked)
    return {
        "max_layer": MAX_LAYER,
        "global_order": "cohorts by minimum layer; J_(m+1) first, then pairs by (i,j)",
        "eligible_bases_replayed": len(global_order),
        "assigned_positions_replayed": len(selected),
        "selected_rank_interval": [1, 1770],
        "rank_formulas_checked_against_every_queue_position": True,
        "rank_order_is_exact_global_cohort_order": True,
        "layer_intervals": layers,
        "worked_examples": worked,
        "arbitrary_order_full_coverage": "every finite rank lies in exactly one finite triangular interval",
        "arbitrary_order_eligibility": "a cohort-m base has rho>E_(m-1)>C(m-1,2), hence k>=m",
        "actual_target_assignment_identified": False,
    }


def direct_order_certificate(n: int, *, include_records: bool = True) -> dict:
    validate_order(n)
    require(n <= DIRECT_MAX_ORDER, n)
    source = nonrecursive_records(n)
    candidate = Counter()
    stable = Counter()
    classes = Counter()
    records = []
    for row in source:
        target = tuple(row["partition"])
        cells = area_cells_from_losses(n, row["row_losses"])
        word = path_from_partition(n, target)
        require(path_cells(word) == cells and sum(area_word(word)) == 4 and
                partition_from_word(n, word) == target,
                (n, target, word, cells, path_cells(word)))
        decoded = decode_area_cells(n, cells)
        rebuilt, _ = validate_descriptor(n, decoded)
        require(rebuilt == target and decode_word(word) == decoded,
                (n, target, word, decoded))
        expected_kind = ("diagonal" if row["tail_deficit"] == 2 else
                         "shallow_pair" if decoded["kind"] == "shallow_pair" else
                         decoded["kind"])
        require(decoded["kind"] == expected_kind and
                ((decoded["kind"] == "diagonal") == (row["tail_deficit"] == 2)),
                (n, row, decoded))
        candidate[decoded["candidate_exponent"]] += 1
        classes[decoded["kind"]] += 1
        if decoded["in_stable_range"]:
            stable[decoded["layer"]] += 1
        if include_records:
            records.append({"n": n, **decoded, "target": list(target),
                            "path_word": word, "row_losses": row["row_losses"],
                            "area_cells": [list(cell) for cell in sorted(cells)]})
    layers = []
    for k in range(1, n - 1):
        require(stable[k] == fan_value(k), (n, k, stable[k], fan_value(k)))
        layers.append({"k": k, "conditional_exponent": conditional_exponent(n, k),
                       "decoded_coefficient": stable[k],
                       "conditional_fan_coefficient": fan_value(k)})
    require(sum(stable.values()) == sum(fan_value(k) for k in range(1, n - 1)),
            (n, "stable path census"))
    expected_classes = {"diagonal": n - 2, "shallow_pair": math.comb(n - 2, 2),
                        "j1": n - 2,
                        "pair": sum(math.comb(b - 1, 2) for b in range(3, n - 1))}
    normalized_classes = {key: classes[key] for key in
                          ("diagonal", "shallow_pair", "j1", "pair")}
    require(normalized_classes == expected_classes,
            (n, classes, expected_classes, 1 + area_three_target_count(n - 2)))
    result = {
        "n": n, "nonrecursive_path_count": len(source),
        "class_counts": normalized_classes,
        "deep_path_count": classes["j1"] + classes["pair"],
        "expected_deep_class_capacity": 1 + area_three_target_count(n - 2),
        "candidate_distribution": polynomial_terms(candidate),
        "stable_layers": layers,
        "stable_decoded_path_count": sum(stable.values()),
        "all_actual_paths_and_inverse_partitions_checked": True,
        "all_area_cell_shapes_uniquely_decoded": True,
        "actual_saved_target_exponents_used": False,
    }
    require(result["deep_path_count"] == result["expected_deep_class_capacity"],
            (n, result))
    if include_records:
        result["records"] = records
    return result


def stable_order_certificate(n: int, oldest: list[list[tuple]]) -> dict:
    validate_order(n)
    require(n <= FORMULA_MAX_ORDER and len(oldest) >= n - 2, (n, len(oldest)))
    layers = []
    all_targets = set()
    deep_positions = 0
    for k in range(1, n - 1):
        descriptors = [decode_area_cells(n, frozenset(
            {(0, 1), (0, 2), (1, 2), (k + 1, k + 2)}))]
        pairs = [(i, j) for i, j in stable_pairs(n) if i + j == k]
        descriptors.extend(decode_area_cells(n, frozenset(
            {(0, 1), (1, 2), (i, i + 1), (j, j + 1)})) for i, j in pairs)
        deep = oldest[k - 1]
        descriptors.extend(decode_area_cells(n, area_cells_from_losses(
            n, descriptor_losses(n, {"kind": base[0], "height_h": n - base[1],
                                     "birth_order": base[1],
                                     "pair_i": base[2], "pair_j": base[3]})))
            for base in deep)
        targets = []
        for descriptor in descriptors:
            require(descriptor["layer"] == k and descriptor["in_stable_range"] and
                    descriptor["candidate_exponent"] == conditional_exponent(n, k),
                    (n, k, descriptor))
            target, _ = validate_descriptor(n, descriptor)
            targets.append(target)
        require(len(descriptors) == 1 + len(pairs) + k - 1 == fan_value(k),
                (n, k, len(descriptors), len(pairs)))
        require(len(targets) == len(set(targets)), (n, k, "same-layer target collision"))
        require(not (all_targets & set(targets)), (n, k, "cross-layer target collision"))
        all_targets.update(targets)
        deep_positions += len(deep)
        layers.append({
            "k": k, "conditional_exponent": conditional_exponent(n, k),
            "diagonal_count": 1, "stable_shallow_pair_count": len(pairs),
            "oldest_first_deep_count": len(deep),
            "deep_rank_interval": [math.comb(k - 1, 2) + 1, math.comb(k, 2)],
            "decoded_conditional_coefficient": len(descriptors),
            "conditional_fan_coefficient": fan_value(k),
            "all_component_targets_distinct": True,
        })
    require(deep_positions == math.comb(n - 2, 2), (n, deep_positions))
    return {"n": n, "stable_layers": layers,
            "stable_target_total": len(all_targets),
            "deep_base_orbit_positions": deep_positions,
            "complete_conditional_stable_three_fan_realized": True,
            "actual_target_assignment_proved": False}


def deep_lift_certificate(n: int) -> dict:
    validate_order(n)
    require(n <= DIRECT_MAX_ORDER, n)
    current = {tuple(row["partition"]): row for row in nonrecursive_records(n)}
    following = {tuple(row["partition"]): row for row in nonrecursive_records(n + 1)}
    bases = [j1(b) for b in range(2, n)]
    bases.extend(pair(b, i, j) for b in range(3, n - 1)
                 for i in range(2, b) for j in range(i + 1, b + 1))
    for base in bases:
        kind, b, i, j = base
        descriptor = {"kind": kind, "height_h": n - b, "birth_order": b,
                      "pair_i": i, "pair_j": j}
        next_descriptor = {"kind": kind, "height_h": n + 1 - b, "birth_order": b,
                           "pair_i": i, "pair_j": j}
        target, _ = validate_descriptor(n, descriptor)
        lifted, _ = validate_descriptor(n + 1, next_descriptor)
        require(target in current and lifted in following and
                (2 * n, 2 * n - 1) + target[1:] == lifted,
                (n, base, target, lifted))
        cells = area_cells_from_losses(n, current[target]["row_losses"])
        next_cells = area_cells_from_losses(n + 1, following[lifted]["row_losses"])
        before, after = decode_area_cells(n, cells), decode_area_cells(n + 1, next_cells)
        require(after["kind"] == before["kind"] and
                after["birth_order"] == before["birth_order"] and
                after["height_h"] == before["height_h"] + 1 and
                after["rank"] == before["rank"] and
                after["layer"] == before["layer"] and
                after["candidate_exponent"] - before["candidate_exponent"] == 2 * n - 1,
                (n, base, before, after))
        require(base_from_descriptor(before) == base_from_descriptor(after) == base,
                (n, base, before, after))
        if base[0] == "pair":
            require((after["pair_i"], after["pair_j"]) ==
                    (before["pair_i"], before["pair_j"]), (n, base, before, after))
        word, next_word = path_from_partition(n, target), path_from_partition(n + 1, lifted)
        require(path_cells(word) == cells and path_cells(next_word) == next_cells and
                sum(area_word(word)) == sum(area_word(next_word)) == 4,
                (n, base, word, next_word))
    return {"n": n, "fixed_base_lifts_checked": len(bases),
            "height_h_increment": 1, "base_coordinates_preserved": True,
            "rank_and_layer_preserved": True,
            "candidate_exponent_increment": 2 * n - 1,
            "area_cells_themselves_preserved": False,
            "actual_target_exponent_lift_proved": False}


def build_analysis() -> dict:
    oldest = oldest_first_assignment(MAX_LAYER)
    ranks = rank_certificate(oldest)
    stable_oldest = oldest_first_assignment(FORMULA_MAX_ORDER - 2)
    direct = [direct_order_certificate(n, include_records=True)
              for n in range(3, DIRECT_MAX_ORDER + 1)]
    stable = [stable_order_certificate(n, stable_oldest)
              for n in range(3, FORMULA_MAX_ORDER + 1)]
    lifts = [deep_lift_certificate(n) for n in range(3, DIRECT_MAX_ORDER + 1)]
    for direct_row, stable_row in zip(direct, stable):
        require(direct_row["n"] == stable_row["n"], "direct/formula order mismatch")
        require([row["decoded_coefficient"] for row in direct_row["stable_layers"]] ==
                [row["decoded_conditional_coefficient"]
                 for row in stable_row["stable_layers"]],
                (direct_row["n"], "direct/formula stable-fan mismatch"))
    direct_paths = sum(row["nonrecursive_path_count"] for row in direct)
    direct_stable_paths = sum(row["stable_decoded_path_count"] for row in direct)
    deep_positions = sum(row["deep_base_orbit_positions"] for row in stable)
    lift_positions = sum(row["fixed_base_lifts_checked"] for row in lifts)
    require((direct_paths, direct_stable_paths, deep_positions, lift_positions) ==
            (605, 254, 156849, 385),
            (direct_paths, direct_stable_paths, deep_positions, lift_positions))
    return {
        "metadata": {
            "witness_kind": "area-four-deep-rank-geometry-round120-v1",
            "round": 120, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "oldest_first_rank_and_layer_closed_form_proved": True,
            "deep_area_lattice_unique_base_decode_proved": True,
            "full_coverage_and_eligibility_proved": True,
            "complete_conditional_stable_three_fan_path_realization_proved": True,
            "fixed_base_deep_lift_rank_invariance_proved": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "actual_stable_three_fan_rule_proved": False,
            "complete_nonrecursive_distribution_identified": False,
            "complete_area_four_statistic_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {
            "rank_and_queue_layers": [1, MAX_LAYER],
            "stable_formula_orders": [3, FORMULA_MAX_ORDER],
            "direct_nonrecursive_path_orders": [3, DIRECT_MAX_ORDER],
            "fixed_base_lift_start_orders": [3, DIRECT_MAX_ORDER],
            "main_build_has_no_saved_target_audit": True,
            "finite_replay_is_not_general_proof": True,
        },
        "definitions": {
            "global_rank": "concatenate newborn cohorts; J_(m+1), then P_(m;i,j) by increasing (i,j)",
            "pair_offset_q": "(i-2)b+j-i-i(i-1)/2",
            "J_rank": "b-1+C(b-2,3)",
            "P_rank": "b+1+C(b-1,3)+q",
            "rank_layer": "unique k with C(k-1,2)<rho<=C(k,2)",
            "h": "r+1=n-b",
            "J_cells": "{(0,1),(h,h+1),(h,h+2),(h+1,h+2)}",
            "P_cells": "{(0,1),(h,h+1),(h+i-1,h+i),(h+j-1,h+j)}",
            "shallow_pair_cells": "the P formula with h=1, but layer i+j rather than a deep rank",
            "diagonal_cells": "{(0,1),(0,2),(1,2),(r-1,r)}, layer r-2",
            "candidate_exponent": "n^2-2n-2(k-1)",
            "stable_fan": "1+(k-1)+p2(k-5)=k+p2(k-5), 1<=k<=n-2",
            "deep_lift_reading": "n,r,h increase by one; b,i,j,rho,k stay fixed; cells are not fixed",
        },
        "arbitrary_order_theorems": {
            "oldest_first_selects_global_ranks_Q_previous_plus_1_through_Q_k": True,
            "rank_layer_closed_form_and_full_coverage": True,
            "rank_layer_respects_every_earliest_eligibility_layer": True,
            "deep_J_and_P_area_cell_formulas": True,
            "four_cells_uniquely_decode_diagonal_shallow_pair_and_deep_base_coordinates": True,
            "complete_conditional_stable_three_fan_has_a_target_free_path_reading": True,
            "fixed_base_deep_lift_preserves_rank_and_layer_and_adds_2n_minus_1": True,
            "saved_target_counterexample_is_not_used_by_any_theorem_above": True,
            "actual_target_assignment_follows": False,
        },
        "rank_certificate": ranks,
        "stable_formula_orders": stable,
        "direct_path_orders": direct,
        "fixed_base_lift_orders": lifts,
        "summary": {
            "queue_layers": MAX_LAYER,
            "eligible_base_ranks_replayed": ranks["eligible_bases_replayed"],
            "assigned_rank_positions_replayed": ranks["assigned_positions_replayed"],
            "stable_formula_orders": len(stable),
            "stable_deep_base_orbit_positions": deep_positions,
            "direct_path_orders": len(direct),
            "direct_nonrecursive_paths": direct_paths,
            "direct_stable_paths": direct_stable_paths,
            "fixed_base_path_lifts": lift_positions,
            "conditional_complete_stable_three_fan_realized": True,
            "actual_target_assignment_identified": False,
            "complete_nonrecursive_distribution_identified": False,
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
        "eligible_base_ranks_replayed": rebuilt["summary"]["eligible_base_ranks_replayed"],
        "assigned_rank_positions_replayed": rebuilt["summary"]["assigned_rank_positions_replayed"],
        "direct_nonrecursive_paths": rebuilt["summary"]["direct_nonrecursive_paths"],
        "fixed_base_path_lifts": rebuilt["summary"]["fixed_base_path_lifts"],
        "conditional_complete_stable_three_fan_realized": True,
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
