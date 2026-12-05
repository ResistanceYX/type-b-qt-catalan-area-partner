#!/usr/bin/env python3
"""Standard-library independent replay of the round-153 two-gauge audit.

No project module and no saved-target file is read.  The replay independently
enumerates area-four row losses, actual paths, root-filter partitions and their
inverse, decodes all four path types, reconstructs the oldest-first queue and
the three-cycle, evaluates both cap models, and rebuilds every JSON field.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四前提撤回双规范审计.json"
FORMULA_MAX_ORDER = 60
DIRECT_MAX_ORDER = 12
MAX_LAYER = 60
AGGREGATE_MAX_ORDER = 22
CAPS = (1, 2)


class ReplayError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise ReplayError(message)


def integer_items(values):
    return [[key, values[key]] for key in sorted(values) if values[key]]


def validate_order(n):
    require(type(n) is int and n >= 3, n)


def j1(order):
    require(type(order) is int and order >= 2, order)
    return ("j1", order, None, None)


def pair(order, i, j):
    require(type(order) is int and order >= 3 and type(i) is int and
            type(j) is int and 2 <= i < j <= order, (order, i, j))
    return ("pair", order, i, j)


def minimum_layer(base):
    return base[1] - 1 if base[0] == "j1" else base[1]


def first_deep_order(base):
    return minimum_layer(base) + 2


def base_record(base):
    return {"kind": base[0], "base_order": base[1], "pair_i": base[2],
            "pair_j": base[3], "minimum_layer": minimum_layer(base),
            "first_deep_order": first_deep_order(base)}


def newborn_bases(k):
    rows = [j1(k + 1)]
    if k >= 3:
        rows.extend(pair(k, i, j) for i in range(2, k)
                    for j in range(i + 1, k + 1))
    require(all(minimum_layer(base) == k for base in rows), k)
    return rows


def eligible_bases(k):
    rows = [j1(order) for order in range(2, k + 2)]
    rows.extend(pair(order, i, j) for order in range(3, k + 1)
                for i in range(2, order) for j in range(i + 1, order + 1))
    require(len(rows) == k + math.comb(k, 3), k)
    return rows


def oldest_first_assignment(max_layer):
    backlog, assignment = [], []
    for k in range(1, max_layer + 1):
        candidates = backlog + newborn_bases(k)
        require(len(candidates) == k + math.comb(k, 3) - math.comb(k - 1, 2), k)
        selected = candidates[:k - 1]
        backlog = candidates[k - 1:]
        require(len(selected) == k - 1 and
                len(backlog) == k + math.comb(k, 3) - math.comb(k, 2) and
                all(minimum_layer(base) <= k for base in selected), k)
        assignment.append(selected)
    return assignment


def cycled_assignment(oldest):
    require(len(oldest) >= 4, len(oldest))
    result = [list(layer) for layer in oldest]
    a, b, c = j1(2), j1(3), pair(3, 2, 3)
    require(result[1] == [a] and result[2][:2] == [b, j1(4)] and
            result[3][0] == c, result[1:4])
    result[1] = [b]
    result[2] = [c] + result[2][1:]
    result[3] = [a] + result[3][1:]
    for k, (before, after) in enumerate(zip(oldest, result), 1):
        require(len(after) == len(before) == k - 1 and
                len(set(after)) == len(after) and
                all(minimum_layer(base) <= k for base in after), (k, before, after))
    require({base for layer in result for base in layer} ==
            {base for layer in oldest for base in layer}, "cycle union")
    return result


def assignment_layers(assignment):
    layers = {base: k for k, layer in enumerate(assignment, 1) for base in layer}
    require(len(layers) == sum(map(len, assignment)), "assignment collision")
    return layers


def validate_assignment_pair(oldest, cycled):
    require(len(oldest) == len(cycled) == MAX_LAYER, "assignment lengths")
    old_layers, new_layers = assignment_layers(oldest), assignment_layers(cycled)
    changed = sorted((base, old_layers[base], new_layers[base])
                     for base in old_layers if old_layers[base] != new_layers[base])
    require(changed == [(j1(2), 2, 4), (j1(3), 3, 2), (pair(3, 2, 3), 4, 3)], changed)
    require(set(old_layers) == set(new_layers), "finite-prefix union")
    eligible = eligible_bases(20)
    require(all(base in old_layers and base in new_layers for base in eligible),
            "coverage through twenty")
    return {
        "max_layer": MAX_LAYER,
        "changed_base_count": len(changed),
        "changed_bases": [{"base": base_record(base), "oldest_layer": old,
                           "cycled_layer": new} for base, old, new in changed],
        "cycle": "J2:2->4; J3:3->2; P(3;2,3):4->3",
        "all_layer_quotas_preserved": True,
        "all_eligibility_bounds_preserved": True,
        "same_global_base_union_as_oldest_first": True,
        "full_coverage_inherited_from_oldest_first": True,
        "fixed_base_deep_lift_preserved": True,
        "eligible_bases_through_minimum_layer20_covered": len(eligible),
        "actual_target_assignment_identified": False,
        "alternative_adopted_as_new_baseline": False,
    }


def pair_offset(order, i, j):
    pair(order, i, j)
    value = (i - 2) * order + j - i - i * (i - 1) // 2
    require(value == sum(order - a for a in range(2, i)) + (j - i - 1), (order, i, j))
    return value


def base_rank(base):
    kind, order, i, j = base
    if kind == "j1":
        return order - 1 + math.comb(order - 2, 3)
    return order + 1 + math.comb(order - 1, 3) + pair_offset(order, i, j)


def layer_from_rank(rho):
    root = math.isqrt(8 * rho + 1)
    root += root * root < 8 * rho + 1
    k = 1 + root // 2
    require(math.comb(k - 1, 2) < rho <= math.comb(k, 2), (rho, k))
    return k


def staircase(n):
    return tuple(range(2 * n - 1, 0, -2))


def strict_partition(partition):
    require(all(type(part) is int and part > 0 for part in partition), partition)
    require(all(a > b for a, b in zip(partition, partition[1:])), partition)


def target_from_losses(n, losses):
    require(len(losses) == n and all(type(x) is int and 0 <= x <= part
                                    for x, part in zip(losses, staircase(n))), (n, losses))
    target = tuple(part - loss for part, loss in zip(staircase(n), losses)
                   if part - loss > 0)
    strict_partition(target)
    require(sum(target) == n * n - sum(losses), (n, losses))
    return target


def area_cells_from_losses(n, losses):
    target_from_losses(n, losses)
    cells = frozenset((a, a + b) for a, loss in enumerate(losses)
                      for b in range(1, loss + 1))
    require(len(cells) == sum(losses) and
            all(0 <= a < b and a + b <= 2 * n - 1 for a, b in cells), (n, losses))
    return cells


def diagonal_losses(n, r):
    require(3 <= r <= n, (n, r))
    losses = [0] * n
    losses[0], losses[1] = 2, 1
    losses[r - 1] += 1
    return losses


def shallow_pair_losses(n, i, j):
    require(n >= 4 and 2 <= i < j <= n - 1, (n, i, j))
    losses = [0] * n
    losses[0] = losses[1] = losses[i] = losses[j] = 1
    return losses


def cells_from_coordinates(n, descriptor):
    kind = descriptor["kind"]
    if kind == "diagonal":
        r = descriptor["r"]
        require(3 <= r <= n, (n, descriptor))
        return frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)})
    h = descriptor["height_h"]
    require(type(h) is int and h >= 1 and descriptor["birth_order"] == n - h,
            (n, descriptor))
    if kind == "shallow_pair":
        i, j = descriptor["pair_i"], descriptor["pair_j"]
        require(h == 1 and n >= 4 and 2 <= i < j <= n - 1, (n, descriptor))
        return frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)})
    if kind == "j1":
        require(descriptor["birth_order"] >= 2 and h >= 1, (n, descriptor))
        return frozenset({(0, 1), (h, h + 1), (h, h + 2), (h + 1, h + 2)})
    require(kind == "pair", descriptor)
    b, i, j = descriptor["birth_order"], descriptor["pair_i"], descriptor["pair_j"]
    require(h >= 2 and b >= 3 and 2 <= i < j <= b, (n, descriptor))
    return frozenset({(0, 1), (h, h + 1),
                      (h + i - 1, h + i), (h + j - 1, h + j)})


def descriptor_losses(n, descriptor):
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
        require(b >= 2, b)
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


def validate_descriptor(n, descriptor):
    losses = descriptor_losses(n, descriptor)
    target = target_from_losses(n, losses)
    cells = area_cells_from_losses(n, losses)
    require(cells == cells_from_coordinates(n, descriptor) and len(cells) == 4 and
            sum(target) == n * n - 4, (n, descriptor))
    return target, cells


def joint_exponent(n, k):
    require(type(k) is int and k >= 1, (n, k))
    return n * n - 2 * n - 2 * (k - 1)


def decode_area_cells(n, cells):
    validate_order(n)
    require(isinstance(cells, frozenset) and len(cells) == 4 and
            all(0 <= x < y and x + y <= 2 * n - 1 for x, y in cells), (n, cells))
    if (0, 2) in cells:
        descriptor = {"kind": "diagonal", "r": max(y for _, y in cells)}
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
        descriptor["layer"] = descriptor["r"] - 2
    elif descriptor["kind"] == "shallow_pair":
        descriptor["layer"] = descriptor["pair_i"] + descriptor["pair_j"]
    validate_descriptor(n, descriptor)
    descriptor["candidate_exponent"] = joint_exponent(n, descriptor["layer"])
    descriptor["in_stable_range"] = 1 <= descriptor["layer"] <= n - 2
    return descriptor


def path_cells(word):
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            for left in range(x, capacity):
                cells.add((left, y))
            y += 1
        else:
            require(step == "E" and x < y, (word, step, x, y))
            x += 1
    require(len(word) == 2 * n and x <= y <= 2 * n, (n, word, x, y))
    return frozenset(cells)


def area_word(word):
    n = len(word) // 2
    x = y = 0
    values = []
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            values.append(capacity - x)
            y += 1
        else:
            require(step == "E", (word, step))
            x += 1
    return tuple(values)


def path_from_partition(n, partition):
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


def partition_from_word(n, word):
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


def nonrecursive_records(n):
    validate_order(n)
    full = staircase(n)
    records = []

    def visit(row, remaining, parts, losses):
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
            records.append((partition, losses))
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
    records.sort(key=lambda row: row[0], reverse=True)
    expected = 2 * n - 4 + math.comb(n - 1, 3)
    require(len(records) == expected and len({row[0] for row in records}) == expected,
            (n, len(records), expected))
    return records


def stable_pair_count(n):
    return max(n - 5, 0) ** 2 // 4


def overflow_pair_count(n):
    return math.comb(n - 2, 2) - stable_pair_count(n)


def fan_value(k):
    return k + (0 if k - 5 < 0 else (k - 5) // 2 + 1)


def cap_layer(i, j, age, cap):
    require(cap in CAPS and 2 <= i < j and age >= 0, (i, j, age, cap))
    return min(i + j, j + age + 1 - cap)


def cap_correction(i, j, age, cap):
    return max(0, i - age + cap - 1)


def horizontal_jump_ti(i, j, age, cap):
    return cap_layer(i, j + 1, age, cap) - cap_layer(i, j, age, cap)


def horizontal_jump_tj(i, j, age, cap):
    require(j >= i + 2, (i, j, age))
    return cap_layer(i + 1, j, age, cap) - cap_layer(i, j, age, cap)


def cap_age_change_tj(i, j, age, cap):
    return (horizontal_jump_tj(i, j, age + 1, cap) -
            horizontal_jump_tj(i, j, age, cap))


def cap_formula_certificate():
    states = stable = overflow = ti_edges = 0
    stable_differences = overflow_differences = 0
    for n in range(3, FORMULA_MAX_ORDER + 1):
        for i in range(2, n - 1):
            for j in range(i + 1, n):
                age = n - j - 1
                values = {}
                for cap in CAPS:
                    layer = cap_layer(i, j, age, cap)
                    correction = i + j - layer
                    require(layer == min(i + j, n - cap) >= 1 and
                            correction == cap_correction(i, j, age, cap),
                            (n, i, j, age, cap, layer))
                    require(horizontal_jump_ti(i, j, age, cap) == 1,
                            (n, i, j, age, cap, "Ti"))
                    ti_edges += 1
                    if age > i:
                        require(layer == i + j and correction == 0,
                                (n, i, j, age, cap, "stable"))
                    else:
                        require(layer == n - cap and
                                correction == i - age + 1 + cap - 2,
                                (n, i, j, age, cap, "overflow"))
                    values[cap] = layer
                    states += 1
                difference = values[1] - values[2]
                if age > i:
                    stable += 1
                    require(difference == 0, (n, i, j, age, difference))
                else:
                    overflow += 1
                    require(difference == 1, (n, i, j, age, difference))
                    overflow_differences += difference != 0
    require(states == ti_edges == 2 * 32509 and
            (stable, overflow) == (14238, 18271), (states, stable, overflow))
    last_changes = {str(cap): cap_age_change_tj(2, 4, 2, cap) for cap in CAPS}
    cross_changes = {str(cap): cap_age_change_tj(2, 4, 3, cap) for cap in CAPS}
    require(last_changes == {"1": 1, "2": 0} and
            cross_changes == {"1": 0, "2": 1}, (last_changes, cross_changes))
    return {
        "orders": [3, FORMULA_MAX_ORDER],
        "cap_parameters": list(CAPS),
        "state_checks_including_both_caps": states,
        "stable_states_per_cap": stable,
        "overflow_states_per_cap": overflow,
        "unit_Ti_edges_checked": ti_edges,
        "stable_calibration_and_positive_layers_hold_for_both_caps": True,
        "overflow_layer_formula": "k_c=n-c throughout overflow; k_c=i+j in the stable region",
        "correction_formula": "H_c=D+c-2 throughout overflow; H_c=0 in the stable region",
        "cap1_minus_cap2_layer_differences_on_stable_states": stable_differences,
        "cap1_minus_cap2_layer_differences_on_overflow_states": overflow_differences,
        "last_overflow_Tj_age_change_at_(2,4,2)": last_changes,
        "stable_cross_Tj_age_change_at_(2,4,3)": cross_changes,
        "overflow_contained_Tj_symmetry_selects_cap2_not_cap1": True,
        "new_subsaturation_candidate_constructed": False,
        "actual_target_compatibility_tested": False,
    }


def base_from_descriptor(descriptor):
    if descriptor["kind"] == "j1":
        return j1(descriptor["birth_order"])
    require(descriptor["kind"] == "pair", descriptor)
    return pair(descriptor["birth_order"], descriptor["pair_i"], descriptor["pair_j"])


def model_label(n, descriptor, cap, layers):
    kind = descriptor["kind"]
    result = {"kind": kind}
    if kind == "diagonal":
        layer = descriptor["r"] - 2
        result["r"] = descriptor["r"]
    elif kind == "shallow_pair":
        i, j = descriptor["pair_i"], descriptor["pair_j"]
        age = n - j - 1
        layer = cap_layer(i, j, age, cap)
        result.update({"pair_i": i, "pair_j": j, "age": age, "overflow": age <= i})
    else:
        base = base_from_descriptor(descriptor)
        require(base in layers, (n, descriptor, base))
        layer = layers[base]
        result["base"] = base_record(base)
    require(type(layer) is int and layer >= 1, (n, descriptor, layer))
    result.update({"layer": layer, "candidate_exponent": joint_exponent(n, layer)})
    return result


def baseline_and_overflow(n, cap, layers):
    require(3 <= n <= AGGREGATE_MAX_ORDER, n)
    baseline, overflow = Counter(), Counter()
    for r in range(3, n + 1):
        baseline[r - 2] += 1
    stable_pairs = overflow_pairs = 0
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            age = n - j - 1
            if age > i:
                baseline[i + j] += 1
                stable_pairs += 1
            else:
                layer = cap_layer(i, j, age, cap)
                require(layer == n - cap, (n, i, j, age, cap, layer))
                overflow[layer] += 1
                overflow_pairs += 1
    deep = eligible_bases(n - 2)
    for base in deep:
        require(base in layers, (n, base))
        baseline[layers[base]] += 1
    require(len(deep) == n - 2 + math.comb(n - 2, 3) and
            stable_pairs == stable_pair_count(n) and
            overflow_pairs == overflow_pair_count(n), (n, len(deep)))
    require(sum(baseline.values()) + sum(overflow.values()) ==
            2 * n - 4 + math.comb(n - 1, 3), (n, "capacity"))
    for k in range(1, n - 1):
        require(baseline[k] == fan_value(k), (n, k, baseline[k], fan_value(k)))
    counts = {"diagonal": n - 2, "stable_shallow_pair": stable_pairs,
              "deep": len(deep), "overflow_shallow_pair": overflow_pairs}
    return baseline, overflow, counts


def direct_order_certificate(n, old_layers, new_layers):
    require(3 <= n <= DIRECT_MAX_ORDER, n)
    actual_full = {(cap, name): Counter() for cap in CAPS for name in ("oldest", "cycled")}
    changed_deep_labels = firewall_shallow = 0
    classes = Counter()
    records = []
    source = nonrecursive_records(n)
    for target, losses in source:
        cells = area_cells_from_losses(n, losses)
        word = path_from_partition(n, target)
        require(path_cells(word) == cells and sum(area_word(word)) == 4 and
                partition_from_word(n, word) == target, (n, target, word))
        descriptor = decode_area_cells(n, cells)
        require(descriptor == decode_area_cells(n, path_cells(word)), (n, word))
        classes[descriptor["kind"]] += 1
        if descriptor["kind"] == "shallow_pair":
            rows = sorted({y for _, y in cells})
            require((0, 2) not in cells and len(rows) == 4 and rows[1] == 2 and
                    descriptor["height_h"] == 1, (n, word, "firewall"))
            firewall_shallow += 1
        labels = {}
        for cap in CAPS:
            for name, layers in (("oldest", old_layers), ("cycled", new_layers)):
                label = model_label(n, descriptor, cap, layers)
                actual_full[cap, name][label["layer"]] += 1
                labels[f"cap{cap}_{name}"] = label
        if descriptor["kind"] in ("j1", "pair"):
            base = base_from_descriptor(descriptor)
            if old_layers[base] != new_layers[base]:
                changed_deep_labels += 1
        if n == 4 and descriptor["kind"] in ("j1", "pair", "shallow_pair"):
            records.append({"path_word": word, "target": list(target),
                            "area_cells": [list(cell) for cell in sorted(cells)],
                            "labels": labels})
    expected_classes = {"diagonal": n - 2, "shallow_pair": math.comb(n - 2, 2),
                        "j1": n - 2,
                        "pair": sum(math.comb(b - 1, 2) for b in range(3, n - 1))}
    normalized_classes = {key: classes[key] for key in
                          ("diagonal", "shallow_pair", "j1", "pair")}
    require(normalized_classes == expected_classes, (n, classes, expected_classes))
    for cap in CAPS:
        for name, layers in (("oldest", old_layers), ("cycled", new_layers)):
            baseline, overflow, _ = baseline_and_overflow(n, cap, layers)
            require(actual_full[cap, name] == baseline + overflow,
                    (n, cap, name, "abstract/actual"))
    return {
        "order": n,
        "actual_nonrecursive_paths": len(source),
        "class_counts": normalized_classes,
        "actual_path_cell_partition_inverse_checks": len(source),
        "shallow_type_firewall_paths": firewall_shallow,
        "deep_labels_changed_by_cycle": changed_deep_labels,
        "model_assignments_checked": 4 * len(source),
        "abstract_and_actual_distributions_match_for_all_four_models": True,
        "order4_certificates": records,
    }


def aggregate_certificate(old_layers, new_layers):
    rows = []
    cycle_baseline_differences = set()
    cycle_overflow_differences = set()
    cap_baseline_differences = set()
    cap_overflow_differences = set()
    for n in range(3, AGGREGATE_MAX_ORDER + 1):
        entry = {"order": n, "models": []}
        values = {}
        for cap in CAPS:
            for name, layers in (("oldest", old_layers), ("cycled", new_layers)):
                baseline, overflow, counts = baseline_and_overflow(n, cap, layers)
                values[cap, name] = baseline, overflow
                entry["models"].append({"cap": cap, "deep_assignment": name,
                                        "baseline_layers": integer_items(baseline),
                                        "overflow_layers": integer_items(overflow),
                                        "class_counts": counts})
        for cap in CAPS:
            if values[cap, "oldest"][0] != values[cap, "cycled"][0]:
                cycle_baseline_differences.add(n)
            if values[cap, "oldest"][1] != values[cap, "cycled"][1]:
                cycle_overflow_differences.add(n)
        for name in ("oldest", "cycled"):
            if values[1, name][0] != values[2, name][0]:
                cap_baseline_differences.add(n)
            if values[1, name][1] != values[2, name][1]:
                cap_overflow_differences.add(n)
        rows.append(entry)
    cycle_baseline_differences = sorted(cycle_baseline_differences)
    cycle_overflow_differences = sorted(cycle_overflow_differences)
    cap_baseline_differences = sorted(cap_baseline_differences)
    cap_overflow_differences = sorted(cap_overflow_differences)
    require(cycle_baseline_differences == [3, 4] and
            cycle_overflow_differences == [] and cap_baseline_differences == [] and
            cap_overflow_differences == list(range(4, AGGREGATE_MAX_ORDER + 1)),
            (cycle_baseline_differences, cap_overflow_differences))
    fourth = next(row for row in rows if row["order"] == 4)
    fourth_values = {(m["cap"], m["deep_assignment"]): m for m in fourth["models"]}
    require(fourth_values[1, "oldest"]["baseline_layers"] == [[1, 1], [2, 2], [3, 1]] and
            fourth_values[1, "cycled"]["baseline_layers"] == [[1, 1], [2, 2], [4, 1]] and
            fourth_values[1, "oldest"]["overflow_layers"] == [[3, 1]] and
            fourth_values[2, "oldest"]["overflow_layers"] == [[2, 1]], fourth)
    return {
        "orders": [3, AGGREGATE_MAX_ORDER],
        "orders_checked": len(rows),
        "four_model_evaluations_per_order": 4,
        "baseline_stable_fan_preserved_in_every_model": True,
        "baseline_independent_of_cap_in_every_order": True,
        "overflow_independent_of_deep_assignment_in_every_order": True,
        "cycle_changes_baseline_distribution_orders": cycle_baseline_differences,
        "cycle_changes_overflow_distribution_orders": cycle_overflow_differences,
        "cap_changes_baseline_distribution_orders": cap_baseline_differences,
        "cap_changes_overflow_distribution_orders": cap_overflow_differences,
        "order4_separation": {
            "oldest_baseline_layers": fourth_values[1, "oldest"]["baseline_layers"],
            "cycled_baseline_layers": fourth_values[1, "cycled"]["baseline_layers"],
            "cap1_overflow_layers": fourth_values[1, "oldest"]["overflow_layers"],
            "cap2_overflow_layers": fourth_values[2, "cycled"]["overflow_layers"],
            "baseline_change_is_k3_to_k4": True,
            "overflow_change_is_k2_to_k3": True,
        },
        "rows": rows,
    }


def premise_matrix():
    return [
        {"premise": "actual path words, area ideals, age window and path-partition inverse",
         "source": "theorems 122.2-122.3, 125.1, 126.2-126.3, 127.1-127.4",
         "status": "actual_path_theorem", "withdrawn_in_round153": False},
        {"premise": "diagonal layer k=r-2",
         "source": "conditional theorem 122.4 and nonidentifiability theorems 123.1-123.3",
         "status": "conditional_on_one_per_layer_and_fixed_r_stability",
         "withdrawn_in_round153": False},
        {"premise": "stable shallow-pair calibration k=i+j",
         "source": "theorems 125.3 and 127.5",
         "status": "conditional_geometric_reading_with_fixed_cell_rigidity_if_retained",
         "withdrawn_in_round153": False},
        {"premise": "oldest-first deep rank assignment",
         "source": "theorems 119.1-119.4 and 126.1-126.5",
         "status": "one_full_coverage_choice_not_actual_target_identification",
         "withdrawn_in_round153": False},
        {"premise": "top cap c=2 and envelope H>=D",
         "source": "conditional uniqueness in section 154 and envelope construction in section 155",
         "status": "forced_only_after_stable_calibration_positivity_and_overflow_symmetry",
         "withdrawn_in_round153": False},
        {"premise": "overflow-contained internal and last Tj age symmetry",
         "source": "sections 153-155",
         "status": "additional_symmetry_assumption_cap1_cap2_separator",
         "withdrawn_in_round153": False},
        {"premise": "additive suffix north count",
         "source": "section 157",
         "status": "actual_letter_statistic_but_not_a_unique_or_target_forcing_premise",
         "withdrawn_in_round153": False},
    ]


def build_analysis():
    oldest = oldest_first_assignment(MAX_LAYER)
    cycled = cycled_assignment(oldest)
    cycle = validate_assignment_pair(oldest, cycled)
    old_layers, new_layers = assignment_layers(oldest), assignment_layers(cycled)
    cap = cap_formula_certificate()
    aggregate = aggregate_certificate(old_layers, new_layers)
    direct = [direct_order_certificate(n, old_layers, new_layers)
              for n in range(3, DIRECT_MAX_ORDER + 1)]
    total_paths = sum(row["actual_nonrecursive_paths"] for row in direct)
    total_firewall = sum(row["shallow_type_firewall_paths"] for row in direct)
    changed_deep = sum(row["deep_labels_changed_by_cycle"] for row in direct)
    require((total_paths, total_firewall, changed_deep) == (605, 165, 27),
            (total_paths, total_firewall, changed_deep))
    fourth_records = direct[1]["order4_certificates"]
    require(len(fourth_records) == 3, fourth_records)
    shallow = [row for row in fourth_records
               if row["labels"]["cap1_oldest"]["kind"] == "shallow_pair"]
    require(len(shallow) == 1 and shallow[0]["path_word"] == "NNENENEN", shallow)
    shallow_cert = shallow[0]
    require(shallow_cert["labels"]["cap1_oldest"]["layer"] == 3 and
            shallow_cert["labels"]["cap2_oldest"]["layer"] == 2 and
            shallow_cert["labels"]["cap1_oldest"] == shallow_cert["labels"]["cap1_cycled"] and
            shallow_cert["labels"]["cap2_oldest"] == shallow_cert["labels"]["cap2_cycled"],
            shallow_cert)
    deep_certs = [row for row in fourth_records if row is not shallow_cert]
    require(len(deep_certs) == 2 and all(
        row["labels"]["cap1_oldest"] == row["labels"]["cap2_oldest"] and
        row["labels"]["cap1_cycled"] == row["labels"]["cap2_cycled"] and
        row["labels"]["cap1_oldest"]["layer"] != row["labels"]["cap1_cycled"]["layer"]
        for row in deep_certs), deep_certs)
    direct_summary = [{key: value for key, value in row.items() if key != "order4_certificates"}
                      for row in direct]
    return {
        "metadata": {
            "witness_kind": "area-four-premise-retraction-two-gauge-audit-round153-v1",
            "round": 153, "date": "2026-12-05",
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "new_subsaturation_candidate_constructed": False,
            "fixed_baseline_changed_or_replaced": False,
            "formal_cap_models_are_existing_premise_audit_models_not_new_candidates": True,
            "formal_deep_cycle_is_not_adopted_as_natural_assignment": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "premise_matrix": premise_matrix(),
        "definitions": {
            "shallow_state": "(i,j,a), n=j+a+1; overflow iff 0<=a<=i",
            "cap_pair": "k_c=min(i+j,n-c), c=1,2; both are pre-existing formal cap models",
            "deep_cycle": "J2:2->4, J3:3->2, P(3;2,3):4->3; all other base labels fixed",
            "baseline": "diagonal + stable shallow pairs + every born deep base orbit; shallow overflow excluded",
            "overflow": "shallow pairs with 0<=a<=i only",
            "type_firewall": "shallow pairs have four rows, h=1 and no (0,2); deep relabeling cannot alter their decoded type",
            "two_gauge_split": "M(c,kappa)=B(kappa) disjoint-union O(c); B is cap-free and O is assignment-free",
        },
        "arbitrary_order_theorems": {
            "both_caps_are_stable_positive_and_unit_Ti": True,
            "cap_gauge_has_support_exactly_on_shallow_overflow": True,
            "deep_cycle_preserves_eligibility_quotas_full_coverage_and_fixed_base_lift": True,
            "deep_cycle_changes_aggregate_baseline_at_orders3_and4": True,
            "deep_cycle_has_no_effect_on_shallow_overflow": True,
            "two_gauges_cannot_simulate_each_other": True,
            "fixed_pair_only_rules_remain_rigid_if_stable_calibration_is_retained": True,
            "future_local_repair_requires_order_age_or_other_nonlocal_path_information": True,
        },
        "cap_certificate": cap,
        "deep_cycle_certificate": cycle,
        "aggregate_certificate": aggregate,
        "direct_orders": direct_summary,
        "minimum_certificates": {
            "order4_shallow_cap_separation": shallow_cert,
            "order4_deep_cycle_separation": deep_certs,
            "last_overflow_symmetry_separates_caps_at_state": [2, 4, 2],
            "stable_cross_symmetry_separates_caps_at_state": [2, 4, 3],
        },
        "branch_criterion": {
            "name": "target-free arbitrary-order discriminant gate",
            "subsaturation_resume_condition": "a path-sensitive arbitrary-order premise distinguishes cap-level freedoms without reading saved targets",
            "baseline_resume_condition": "a path-sensitive arbitrary-order premise selects among full-coverage deep assignments and tracks their aggregate effect",
            "leave_local_framework_condition": "no such discriminant is certified in the current premise package",
            "current_discriminant_certified": False,
            "round154_branch": "leave_local_layer_correction_framework",
            "reason": "premise withdrawal leaves two independent gauges; choosing either would be an additional assumption, not a forced repair",
            "local_route_may_resume_after_a_new_discriminant": True,
            "not_an_impossibility_theorem_for_future_path_geometry": True,
        },
        "summary": {
            "formula_shallow_states_per_cap": cap["stable_states_per_cap"] + cap["overflow_states_per_cap"],
            "formula_overflow_states_per_cap": cap["overflow_states_per_cap"],
            "cap_overflow_differing_states": cap["cap1_minus_cap2_layer_differences_on_overflow_states"],
            "cap_stable_differing_states": cap["cap1_minus_cap2_layer_differences_on_stable_states"],
            "deep_assignment_layers_checked": MAX_LAYER,
            "deep_cycle_changed_bases": cycle["changed_base_count"],
            "aggregate_orders": aggregate["orders_checked"],
            "aggregate_model_evaluations": 4 * aggregate["orders_checked"],
            "cycle_baseline_difference_orders": aggregate["cycle_changes_baseline_distribution_orders"],
            "direct_orders": len(direct),
            "direct_actual_paths": total_paths,
            "direct_shallow_type_firewall_paths": total_firewall,
            "direct_deep_path_labels_changed": changed_deep,
            "direct_four_model_assignments": 4 * total_paths,
            "target_file_read": False,
            "round154_branch": "leave_local_layer_correction_framework",
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_formulas_are_proved_not_inferred_from_finite_replay": True,
            "finite_replay_is_not_an_actual_target_theorem": True,
            "no_saved_residual_or_saved_target_was_read": True,
            "cap1_is_not_endorsed_and_cap2_is_not_replaced": True,
            "deep_cycle_is_not_endorsed_and_oldest_first_is_not_replaced": True,
            "no_target_free_naturalness_discriminant_has_been_constructed": True,
            "future_local_success_is_not_excluded": True,
            "no_actual_individual_exponent_or_complete_target_decomposition_claimed": True,
            "original_problem_solved": False,
        },
    }


def serialized(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def replay(path=DEFAULT_WITNESS, expected_hash=None):
    path = Path(path)
    raw_bytes = path.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if expected_hash is not None:
        require(digest == expected_hash, ("sha256 mismatch", digest, expected_hash))
    raw = json.loads(raw_bytes)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field mismatch between witness and independent reconstruction")
    require(serialized(rebuilt) == raw_bytes, "byte mismatch in canonical serialization")
    return rebuilt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    result = replay(args.witness, args.sha256)
    print(json.dumps({
        "sha256": hashlib.sha256(Path(args.witness).read_bytes()).hexdigest(),
        "field_and_byte_reconstruction": "passed",
        "direct_actual_paths": result["summary"]["direct_actual_paths"],
        "deep_cycle_changed_bases": result["summary"]["deep_cycle_changed_bases"],
        "cycle_baseline_difference_orders": result["summary"]["cycle_baseline_difference_orders"],
        "project_module_imported": False,
        "target_file_read": False,
        "round154_branch": result["summary"]["round154_branch"],
        "original_problem_solved": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
