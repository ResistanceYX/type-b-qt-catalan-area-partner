#!/usr/bin/env python3
"""Standard-library independent replay of both round-142 witnesses.

No project module or saved-target file is read. Actual path words, area cells,
root-filter partitions, anchor splitting, signature generation, current-state
census and all finite counts are independently reconstructed. Saved residuals
and their source string are explicit literal audit inputs, not re-provenanced.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区锚点cohort分裂.json"
DEFAULT_AUDIT = ROOT / "见证" / "行运动" / "面积四越区锚点cohort分裂有限审计.json"
FORMULA_MAX_AGE = 12
FORMULA_MAX_Z = 10
DIRECT_MAX_AGE = 8
DIRECT_MAX_Z = 6
SYNTHETIC_MAX_AGE = 10
SYNTHETIC_MAX_Z = 9
CENSUS_MAX_ORDER = 8
AUDIT_MAX_ORDER = 9

def overflow_coordinates(n: int) -> list[tuple[int, int, int, int, int]]:
    records = []
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            age = n - j - 1
            if not 0 <= age <= i:
                continue
            r = anchor(age)
            x, z = i - r, j - r - 1
            require(0 <= x <= z and n == birth_order(age) + z and
                    z == cohort_length(n, age) - 1, (n, i, j, age, x, z))
            records.append((i, j, age, x, z))
    require(len(records) == sum(cohort_length(n, age) for age in active_ages(n)),
            (n, len(records)))
    return records

def birth_prefix(i: int) -> str:
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"

def birth_word(i: int, j: int) -> str:
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        return prefix + "EN"
    return prefix + "EEN" + "EN" * (gap - 1) + "N"

def shallow_pair_word(i: int, j: int, age: int) -> str:
    birth = birth_word(i, j)
    return birth if age == 0 else birth + "EE" + "NE" * (age - 1)

def path_cells(word: str) -> set[tuple[int, int]]:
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
        require(0 <= x <= y <= 2 * n, (word, step, x, y))
    return cells

def root_poset_cells(n: int) -> set[tuple[int, int]]:
    return {(i, j) for i in range(2 * n) for j in range(2 * n)
            if i < j and i + j <= 2 * n - 1}

def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    ideal = path_cells(word)
    triangular = root_poset_cells(n)
    require(ideal <= triangular, (n, word, "ideal outside root triangle"))
    transformed = {(i, 2 * n - 1 - j) for i, j in triangular - ideal}
    lengths = []
    a = 0
    while any(left == a for left, _ in transformed):
        row = sorted(right for left, right in transformed if left == a)
        require(row == list(range(a, a + len(row))), (n, word, "noncontiguous row"))
        lengths.append(len(row))
        a += 1
    partition = tuple(lengths)
    shifted = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    require(shifted == transformed and sum(partition) == n * n - len(ideal),
            (n, word, partition))
    return partition

def word_from_ideal(n: int, ideal: set[tuple[int, int]]) -> str:
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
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
    require(len(result) == 2 * n and path_cells(result) == ideal, (n, result))
    return result

def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    shifted = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    root_filter = {(a, 2 * n - 1 - b) for a, b in shifted}
    triangular = root_poset_cells(n)
    require(root_filter <= triangular, (n, partition))
    word = word_from_ideal(n, triangular - root_filter)
    require(root_filter_partition(n, word) == partition, (n, partition, word))
    return word

def expected_pair_partition(n: int, i: int, j: int) -> tuple[int, ...]:
    order = n - 1
    staircase = tuple(range(2 * order - 1, 0, -2))
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    tail = tuple(part - loss for part, loss in zip(staircase, losses) if part - loss > 0)
    target = (2 * n - 2,) + tail
    require(all(target[k] > target[k + 1] for k in range(len(target) - 1)) and
            sum(target) == n * n - 4, (n, i, j, target))
    return target

def validate_direct_word(n: int, i: int, j: int, age: int) -> None:
    word = shallow_pair_word(i, j, age)
    require(len(word) == 2 * n and set(word) <= {"N", "E"}, (n, i, j, age, word))
    cells = path_cells(word)
    require(cells == {(0, 1), (1, 2), (i, i + 1), (j, j + 1)} and len(cells) == 4,
            (n, i, j, age, word, cells))
    partition = root_filter_partition(n, word)
    require(partition == expected_pair_partition(n, i, j) and
            path_from_partition(n, partition) == word, (n, i, j, age, partition))

def overflow_records(n: int, *, direct: bool = False) -> list[dict]:
    records = []
    for i, j, age, x, z in overflow_coordinates(n):
        row = {"pair_i": i, "pair_j": j, "age": age, "naive_layer": i + j}
        if direct:
            validate_direct_word(n, i, j, age)
            row["path_word"] = shallow_pair_word(i, j, age)
        records.append(row)
    return records

class ReplayError(ValueError):
    """A separable-cohort, residual-audit or witness check failed."""

def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)

def anchor(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return max(2, age)

def birth_order(age: int) -> int:
    return age + anchor(age) + 2

def active_ages(n: int) -> tuple[int, ...]:
    require(type(n) is int and n >= 4, n)
    return tuple(age for age in range(n + 1) if birth_order(age) <= n)

def newborn_age(n: int) -> int | None:
    require(type(n) is int and n >= 4, n)
    return next((age for age in active_ages(n) if birth_order(age) == n), None)

def cohort_length(n: int, age: int) -> int:
    require(type(n) is int and n >= 4 and type(age) is int and age >= 0, (n, age))
    return max(0, n - birth_order(age) + 1)

def base_layer_sum(age: int, z: int) -> int:
    require(type(z) is int and z >= 0, z)
    return (z + 1) * (4 * anchor(age) + 2 + 3 * z) // 2

def validate_xz(x: int, z: int) -> None:
    require(type(x) is int and type(z) is int and 0 <= x <= z, (x, z))

def validate_age_z(age: int, z: int) -> None:
    require(type(age) is int and age >= 0 and type(z) is int and z >= 0, (age, z))

def validate_residual(residual: Counter[int]) -> None:
    require(type(residual) is Counter and residual, residual)
    require(all(type(key) is int and type(value) is int and value > 0
                for key, value in residual.items()), residual)

def counter_leq(left: Counter[int], right: Counter[int]) -> bool:
    return all(right[key] >= value for key, value in left.items())

def counter_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]

def signature_values(age: int, z: int, u: list[int] | tuple[int, ...],
                     w: int, curvatures: list[int] | tuple[int, ...]) -> None:
    validate_age_z(age, z)
    require(type(u) in (list, tuple) and len(u) >= z + 1, (z, u))
    require(type(w) is int and type(curvatures) in (list, tuple) and
            len(curvatures) >= max(0, z - 1), (z, w, curvatures))
    require(all(type(value) is int for value in u[:z + 1]), u)
    require(all(type(value) is int for value in curvatures[:max(0, z - 1)]), curvatures)

def signature_layer(age: int, x: int, z: int,
                    u: list[int] | tuple[int, ...], w: int,
                    curvatures: list[int] | tuple[int, ...]) -> int:
    """u_z+w*x+sum_{h=1}^{x-1}(x-h)c_h, independent of r after signing u."""
    validate_xz(x, z)
    signature_values(age, z, u, w, curvatures)
    return u[z] + w * x + sum((x - h) * curvatures[h - 1] for h in range(1, x))

def canonical_tables(age: int, z: int, u: list[int] | tuple[int, ...],
                     w: int, curvatures: list[int] | tuple[int, ...]) -> dict:
    """The A(0)=0 gauge of the complete inverse signature construction."""
    signature_values(age, z, u, w, curvatures)
    A = [0]
    if z >= 1:
        A.append(1 - w)
    for x in range(1, z):
        A.append(2 * A[x] - A[x - 1] - curvatures[x - 1])
    base = 2 * anchor(age) + 1
    B = [base + row - u[row] for row in range(z + 1)]
    return {"A": A, "B": B}

def separable_H(x: int, z: int, A: list[int] | tuple[int, ...],
                B: list[int] | tuple[int, ...]) -> int:
    validate_xz(x, z)
    require(type(A) in (list, tuple) and type(B) in (list, tuple) and
            len(A) >= z + 1 and len(B) >= z + 1, (x, z, A, B))
    require(type(A[x]) is int and type(B[z]) is int, (x, z, A[x], B[z]))
    return A[x] + B[z]

def layer_from_AB(age: int, x: int, z: int,
                  A: list[int] | tuple[int, ...],
                  B: list[int] | tuple[int, ...]) -> int:
    validate_age_z(age, z)
    return 2 * anchor(age) + 1 + x + z - separable_H(x, z, A, B)

def signature_row(age: int, z: int, u: list[int] | tuple[int, ...],
                  w: int, curvatures: list[int] | tuple[int, ...]) -> dict:
    signature_values(age, z, u, w, curvatures)
    tables = canonical_tables(age, z, u, w, curvatures)
    A, B = tables["A"], tables["B"]
    layers = [signature_layer(age, x, z, u, w, curvatures) for x in range(z + 1)]
    require(layers == [layer_from_AB(age, x, z, A, B) for x in range(z + 1)],
            (age, z, layers, tables))
    observed_curvature = [layers[x + 1] - 2 * layers[x] + layers[x - 1]
                          for x in range(1, z)]
    require(observed_curvature == list(curvatures[:max(0, z - 1)]),
            (age, z, observed_curvature, curvatures))
    expected_sum = ((z + 1) * u[z] + w * z * (z + 1) // 2 +
                    sum(curvatures[h - 1] * (z - h) * (z - h + 1) // 2
                        for h in range(1, z)))
    require(sum(layers) == expected_sum, (age, z, layers, expected_sum))
    result = {
        "layers": layers, "u": u[z], "w": w if z else None,
        "curvatures": observed_curvature, "A": A, "B": B,
        "tail": layers[-1], "layer_sum": sum(layers),
        "mixed_defect": 0,
    }
    if z:
        previous = signature_row(age, z - 1, u, w, curvatures)
        prefix_increment = u[z] - u[z - 1]
        result["prefix_increment"] = prefix_increment
        require(layers[:-1] == [value + prefix_increment for value in previous["layers"]],
                (age, z, layers, previous["layers"], prefix_increment))
        require(previous["curvatures"] == observed_curvature[:-1],
                (age, z, "curvature freezing"))
        if z >= 2:
            require(observed_curvature[-1] == curvatures[z - 2],
                    (age, z, "new tail curvature"))
    return result

def row_key(state: dict[int, tuple[int, ...]]) -> tuple:
    return tuple(sorted(state.items()))

def candidate_rows(old: tuple[int, ...] | None, residual: Counter[int]) -> list[tuple[int, ...]]:
    """Complete finite support enumeration; no bound on A, B or the shift."""
    validate_residual(residual)
    if old is not None:
        require(type(old) is tuple and old and
                all(type(value) is int for value in old), old)
    support = sorted(residual)
    if old is None:
        return [(value,) for value in support]
    result = []
    for first in support:
        shift = first - old[0]
        prefix = tuple(value + shift for value in old)
        if not counter_leq(Counter(prefix), residual):
            continue
        for tail in support:
            row = prefix + (tail,)
            if counter_leq(Counter(row), residual):
                result.append(row)
    return result

def combine_exact(ages: tuple[int, ...], candidates: dict[int, list[tuple[int, ...]]],
                  residual: Counter[int]) -> list[dict[int, tuple[int, ...]]]:
    """Recursive capacity merge, exactly equivalent to the full Cartesian product."""
    require(set(candidates) == set(ages), (ages, candidates.keys()))
    result = []

    def visit(position: int, remaining: Counter[int],
              chosen: dict[int, tuple[int, ...]]) -> None:
        if position == len(ages):
            if not +remaining:
                result.append(chosen.copy())
            return
        age = ages[position]
        for row in candidates[age]:
            count = Counter(row)
            if counter_leq(count, remaining):
                chosen[age] = row
                visit(position + 1, remaining - count, chosen)
                del chosen[age]

    visit(0, residual, {})
    return result

def reachable_census(residuals: dict[int, Counter[int]], max_order: int = CENSUS_MAX_ORDER) -> tuple[list[dict], dict[int, list[dict]]]:
    """Count reachable current row tables, not complete historical rule tables."""
    require(type(max_order) is int and 4 <= max_order <= 8, max_order)
    initial = candidate_rows(None, residuals[4])
    states = [{0: row} for row in initial]
    states_by_order = {4: states}
    records = [{"order": 4, "previous_reachable_current_row_states": 0,
                "raw_exact_transitions": len(states),
                "reachable_current_row_states": len(states),
                "candidate_rows_generated": len(initial),
                "distinct_candidate_rows_by_age": {"0": len(initial)}}]
    for n in range(5, max_order + 1):
        residual = residuals[n]
        ages = active_ages(n)
        raw_states = []
        candidate_total = 0
        distinct_candidates = {age: set() for age in ages}
        for previous in states_by_order[n - 1]:
            candidates = {}
            for age in ages:
                old = previous.get(age)
                rows = candidate_rows(old, residual)
                candidates[age] = rows
                candidate_total += len(rows)
                distinct_candidates[age].update(rows)
            raw_states.extend(combine_exact(ages, candidates, residual))
        unique = {row_key(state): state for state in raw_states}
        states = [unique[key] for key in sorted(unique)]
        states_by_order[n] = states
        records.append({
            "order": n, "previous_reachable_current_row_states": len(states_by_order[n - 1]),
            "raw_exact_transitions": len(raw_states),
            "reachable_current_row_states": len(states),
            "candidate_rows_generated": candidate_total,
            "distinct_candidate_rows_by_age": {str(age): len(distinct_candidates[age])
                                               for age in ages},
        })
    expected = {4: 1, 5: 3, 6: 48, 7: 1382, 8: 84025}
    for row in records:
        require(row["reachable_current_row_states"] == expected[row["order"]], row)
    return records, states_by_order

def history_signatures(history: dict[int, dict[int, tuple[int, ...]]]) -> dict:
    """Recover the complete gauge-invariant signature and canonical A,B table."""
    max_order = max(history)
    records = {}
    for age in sorted(history[max_order]):
        first_order = birth_order(age)
        max_z = max_order - first_order
        require(max_z >= 0 and all(first_order + z in history for z in range(max_z + 1)),
                (age, first_order, max_z))
        rows = [history[first_order + z][age] for z in range(max_z + 1)]
        require(all(len(row) == z + 1 for z, row in enumerate(rows)), (age, rows))
        u = [row[0] for row in rows]
        w = rows[1][1] - rows[1][0] if max_z >= 1 else 0
        curvatures = []
        for x in range(1, max_z):
            values = [row[x + 1] - 2 * row[x] + row[x - 1]
                      for row in rows[x + 1:]]
            require(values and len(set(values)) == 1, (age, x, values))
            curvatures.append(values[0])
        canonical = signature_row(age, max_z, u, w, curvatures)
        for z, row in enumerate(rows):
            require(signature_row(age, z, u, w, curvatures)["layers"] == list(row),
                    (age, z, row))
        records[str(age)] = {"birth_order": first_order, "max_z": max_z,
                             "u": u, "w": w, "newborn_curvatures": curvatures,
                             "A": canonical["A"], "B": canonical["B"]}
    return records

def serialized(value: dict) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")

def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def validate_anchor_age_z(age: int, z: int) -> None:
    require(type(age) is int and age >= 3 and type(z) is int and z >= 0,
            (age, z))


def anchor_split(age: int, z: int) -> dict:
    validate_anchor_age_z(age, z)
    old_order = 2 * age + 1 + z
    new_order = old_order + 1
    old_age = age - 1
    j = age + z + 1
    require(birth_order(age) + z == new_order and
            birth_order(old_age) + z + 1 == old_order,
            (age, z, old_order, new_order))
    records = []
    for s in range(z + 2):
        i = age - 1 + s
        require(old_order - j - 1 == old_age and
                new_order - j - 1 == age and
                0 <= old_age <= i, (age, z, s, i, j))
        new_stable = i + j <= new_order - 2
        require(new_stable == (s == 0), (age, z, s, i, j))
        if s == 0:
            require(i + j == new_order - 2 == 2 * age + z,
                    (age, z, "stable boundary"))
            new_x = None
        else:
            new_x = s - 1
            require(0 <= new_x <= z and i == age + new_x and
                    j == age + z + 1, (age, z, s, new_x))
        records.append({
            "s": s, "pair_i": i, "pair_j": j,
            "old_order": old_order, "old_age": old_age,
            "old_x": s, "old_z": z + 1,
            "new_order": new_order, "new_age": age,
            "new_x": new_x, "new_z": z if s else None,
            "new_stable": s == 0, "new_overflow": s > 0,
            "word_suffix": "NE",
        })
    require([row["new_x"] for row in records[1:]] == list(range(z + 1)),
            (age, z, "new cohort"))
    return {
        "age": age, "z": z, "old_order": old_order,
        "new_order": new_order, "old_age": old_age,
        "old_row_length": z + 2, "new_row_length": z + 1,
        "stable_calibrated_layer": 2 * age + z,
        "records": records,
    }


def calibrated_row(old_layers: list[int] | tuple[int, ...],
                   age: int, z: int) -> list[int]:
    validate_anchor_age_z(age, z)
    require(type(old_layers) in (list, tuple) and len(old_layers) == z + 2 and
            all(type(value) is int for value in old_layers), (age, z, old_layers))
    jump = 2 * age + z - old_layers[0]
    layers = [value + jump for value in old_layers[1:]]
    require(layers == [2 * age + z + old_layers[x + 1] - old_layers[0]
                       for x in range(z + 1)], (age, z, old_layers, layers))
    return layers


def generated_signature(age: int, z: int, old_w: int,
                        old_curvatures: list[int] | tuple[int, ...]) -> dict:
    validate_anchor_age_z(age, z)
    require(type(old_w) is int and type(old_curvatures) in (list, tuple) and
            len(old_curvatures) >= max(1, z) and
            all(type(value) is int for value in old_curvatures[:max(1, z)]),
            (age, z, old_w, old_curvatures))
    u = [2 * age + row + old_w for row in range(z + 1)]
    w = old_w + old_curvatures[0]
    curvatures = list(old_curvatures[1:z])
    row = signature_row(age, z, u, w, curvatures)
    require(row["B"] == [1 - old_w] * (z + 1), (age, z, row["B"], old_w))
    if z == 0:
        require(row["layers"] == [2 * age + old_w], (age, z, row))
    else:
        require(row["w"] == w and row["curvatures"] == curvatures,
                (age, z, row, w, curvatures))
    return row


def formula_anchor_certificate() -> dict:
    splits = paths = stable = overflow = positions = 0
    for age in range(3, FORMULA_MAX_AGE + 1):
        for z in range(FORMULA_MAX_Z + 1):
            split = anchor_split(age, z)
            splits += 1
            paths += len(split["records"])
            stable += sum(row["new_stable"] for row in split["records"])
            overflow += sum(row["new_overflow"] for row in split["records"])
            positions += split["new_row_length"]
    require((splits, paths, stable, overflow, positions) ==
            (110, 770, 110, 660, 660),
            (splits, paths, stable, overflow, positions))
    return {
        "ages": [3, FORMULA_MAX_AGE], "z_values": [0, FORMULA_MAX_Z],
        "anchor_splits_checked": splits, "old_paths_checked": paths,
        "stable_destinations_checked": stable,
        "new_overflow_positions_checked": overflow,
        "new_cohort_positions_checked": positions,
        "every_split_has_one_stable_and_z_plus_1_overflow_destinations": True,
        "cohort_birth_is_path_reclassification": True,
        "numerical_jump_forced_by_geometry": False,
        "saved_target_read": False,
    }


def direct_anchor_certificate() -> dict:
    splits = paths = stable = overflow = word_pairs = 0
    example = None
    for age in range(3, DIRECT_MAX_AGE + 1):
        for z in range(DIRECT_MAX_Z + 1):
            split = anchor_split(age, z)
            splits += 1
            for record in split["records"]:
                i, j = record["pair_i"], record["pair_j"]
                old_order, new_order = record["old_order"], record["new_order"]
                old_word = shallow_pair_word(i, j, age - 1)
                new_word = shallow_pair_word(i, j, age)
                require(new_word == old_word + "NE", (record, old_word, new_word))
                validate_direct_word(old_order, i, j, age - 1)
                validate_direct_word(new_order, i, j, age)
                require(path_cells(old_word) == path_cells(new_word) ==
                        {(0, 1), (1, 2), (i, i + 1), (j, j + 1)},
                        (record, "area cells"))
                word_pairs += 2
                paths += 1
                stable += record["new_stable"]
                overflow += record["new_overflow"]
                if age == 3 and z == 1:
                    if example is None:
                        example = {"stable_end": [], "overflow_members": []}
                    item = {"pair": [i, j], "old_word": old_word,
                            "new_word": new_word,
                            "new_stable": record["new_stable"],
                            "new_x": record["new_x"]}
                    example["stable_end" if record["new_stable"] else
                            "overflow_members"].append(item)
    require((splits, paths, stable, overflow, word_pairs) ==
            (42, 210, 42, 168, 420),
            (splits, paths, stable, overflow, word_pairs))
    require(example is not None and len(example["stable_end"]) == 1 and
            len(example["overflow_members"]) == 2, example)
    return {
        "ages": [3, DIRECT_MAX_AGE], "z_values": [0, DIRECT_MAX_Z],
        "anchor_splits_checked": splits, "actual_old_paths_checked": paths,
        "actual_old_and_new_words_checked": word_pairs,
        "stable_destinations_checked": stable,
        "overflow_destinations_checked": overflow,
        "every_new_word_is_old_word_plus_NE": True,
        "area_cells_and_root_filter_partition_inverse_checked": True,
        "age3_z1_example": example,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def synthetic_signature_certificate() -> dict:
    rows = positions = births = inverse_evaluations = 0
    for age in range(3, SYNTHETIC_MAX_AGE + 1):
        old_age = age - 1
        old_w = 2 * age - 5
        old_c = [(-1 if h % 2 else 1) * (age + 2 * h)
                 for h in range(1, 13)]
        for z in range(SYNTHETIC_MAX_Z + 1):
            old_z = z + 1
            old_u = [3 * old_age + q * q - q for q in range(old_z + 1)]
            old = signature_row(old_age, old_z, old_u, old_w, old_c)
            direct = calibrated_row(old["layers"], age, z)
            new = generated_signature(age, z, old_w, old_c)
            require(new["layers"] == direct, (age, z, new["layers"], direct))
            require(new["B"] == [1 - old_w] * (z + 1), (age, z, new["B"]))
            for x, layer in enumerate(direct):
                require(layer_from_AB(age, x, z, new["A"], new["B"]) == layer,
                        (age, z, x, layer, new))
                inverse_evaluations += 1
            births += z == 0
            rows += 1
            positions += z + 1
    require((rows, positions, births, inverse_evaluations) ==
            (80, 440, 8, 440), (rows, positions, births, inverse_evaluations))
    return {
        "ages": [3, SYNTHETIC_MAX_AGE], "z_values": [0, SYNTHETIC_MAX_Z],
        "generated_rows_checked": rows, "generated_positions_checked": positions,
        "birth_rows_checked": births,
        "canonical_AB_inverse_evaluations": inverse_evaluations,
        "direct_old_tail_formula_equals_signature_reconstruction": True,
        "new_B_is_constant_one_minus_old_w": True,
        "all_inputs_are_target_free_synthetic_signatures": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    formula = formula_anchor_certificate()
    direct = direct_anchor_certificate()
    synthetic = synthetic_signature_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-anchor-cohort-split-round142-v1",
            "round": 142, "date": "2026-12-05",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "arbitrary_order_anchor_path_split_proved": True,
            "stable_i_plus_j_calibration_is_an_explicit_assumption": True,
            "common_age_jump_is_an_explicit_naturalness_assumption": True,
            "path_geometry_alone_forces_common_age_jump": False,
            "conditional_signature_generation_proved": True,
            "finite_saved_target_audit_in_main_witness": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorem": {
            "domain": "a>=3, z>=0, N=2a+2+z, P_s=(a-1+s,a+z+1), 0<=s<=z+1",
            "old_coordinates": "order N-1, age a-1, row z+1, horizontal coordinate s",
            "actual_path_transition": "every P_s appends NE and preserves its four area cells",
            "split": "P_0 becomes stable at N; P_(x+1), 0<=x<=z, is exactly new age a, row z, coordinate x",
            "stable_boundary": "P_0 has i+j=N-2=2a+z",
            "cohort_birth_meaning": "a coordinate reclassification of old paths, not creation of paths",
            "geometry_does_not_assign_numerical_layer_jumps": True,
            "extra_assumptions": ["stable layer calibration k=i+j",
                                  "one common layer jump J_(a,z) on the whole old splitting row"],
            "conditional_common_jump": "J_(a,z)=2a+z-K_0",
            "conditional_new_row": "L_x=2a+z+K_(x+1)-K_0",
            "conditional_signature": "u_z^a=2a+z+w_(a-1); w_a=w_(a-1)+c_1^(a-1); c_h^a=c_(h+1)^(a-1)",
            "conditional_B": "B^a(z)=1-w_(a-1), constant in z",
            "conditional_birth_layer": "nu_a=2a+w_(a-1)",
            "next_two_point_row": "(2a+1+w_(a-1),2a+1+2w_(a-1)+c_1^(a-1))",
            "actual_target_rule_identified": False,
        },
        "formula_anchor_certificate": formula,
        "direct_anchor_certificate": direct,
        "synthetic_signature_certificate": synthetic,
        "summary": {
            "formula_anchor_splits": formula["anchor_splits_checked"],
            "formula_old_paths": formula["old_paths_checked"],
            "direct_actual_old_paths": direct["actual_old_paths_checked"],
            "direct_old_and_new_words": direct["actual_old_and_new_words_checked"],
            "synthetic_generated_rows": synthetic["generated_rows_checked"],
            "synthetic_generated_positions": synthetic["generated_positions_checked"],
            "path_geometry_alone_forces_common_age_jump": False,
            "saved_target_read": False, "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_geometry_is_only_coordinate_split_and_NE_transport": True,
            "signature_formulas_require_both_explicit_calibration_assumptions": True,
            "finite_replay_ranges_are_not_theorem_bounds": True,
            "saved_residual_counts_are_not_in_main_witness": True,
            "no_natural_statistic_or_complete_target_decomposition_claimed": True,
        },
    }


ANCHOR_HISTORY = {
    4: {0: (3,)},
    5: {0: (4, 5), 1: (4,)},
    6: {0: (5, 6, 7), 1: (5, 5), 2: (6,)},
    7: {0: (6, 7, 8, 8), 1: (7, 7, 7), 2: (8, 9)},
    8: {0: (7, 8, 9, 9, 10), 1: (9, 9, 9, 10),
        2: (10, 11, 11), 3: (7,)},
    9: {0: (11, 12, 13, 13, 14, 8), 1: (11, 11, 11, 12, 10),
        2: (11, 12, 12, 11), 3: (8, 8)},
}
ROUND141_PARENT = {
    0: (9, 9, 9, 8, 9), 1: (10, 10, 9, 11),
    2: (10, 11, 7), 3: (7,),
}


def saved_residuals() -> tuple[str, dict[int, Counter[int]]]:
    # Literal audit inputs only; no saved-target file is read.
    source = 'adjacent committed source_data records: published/cyclic n<=4, reported direct-computation n=5,6, conditional SL2-string completions n=7,8,9'
    residuals = {
        4: Counter({3: 1}),
        5: Counter({4: 2, 5: 1}),
        6: Counter({5: 3, 6: 2, 7: 1}),
        7: Counter({6: 1, 7: 4, 8: 3, 9: 1}),
        8: Counter({7: 2, 8: 1, 9: 5, 10: 3, 11: 2}),
        9: Counter({8: 3, 10: 1, 11: 6, 12: 4, 13: 2, 14: 1}),
    }
    return source, residuals


def predicted_age3_rows(parent: dict[int, tuple[int, ...]]) -> tuple[int, tuple[int, int]]:
    require(type(parent) is dict and set(parent) == {0, 1, 2, 3}, parent)
    old = parent[2]
    require(type(old) is tuple and len(old) == 3 and
            type(parent[3]) is tuple and len(parent[3]) == 1, parent)
    w = old[1] - old[0]
    curvature = old[2] - 2 * old[1] + old[0]
    birth = 6 + w
    row = (7 + w, 7 + 2 * w + curvature)
    require(row == (7 + w, 7 + old[2] - old[0]), (parent, row))
    return birth, row


def global_anchor_audit(states_by_order: dict[int, list[dict]],
                        residual: Counter[int]) -> dict:
    parents = states_by_order[8]
    require(len(parents) == 84025, len(parents))
    birth_census: Counter[int] = Counter()
    compatible = predicted_in_support = 0
    cartesian = direct = recursive = 0
    parent_histogram: Counter[int] = Counter()
    age3_census: Counter[tuple[int, int]] = Counter()
    unique_states = {}
    for parent in parents:
        birth, predicted = predicted_age3_rows(parent)
        if parent[3][0] != birth:
            continue
        compatible += 1
        birth_census[birth] += 1
        if not counter_leq(Counter(predicted), residual):
            continue
        predicted_in_support += 1
        candidates = {age: candidate_rows(parent[age], residual)
                      for age in (0, 1, 2)}
        candidates[3] = [predicted]
        solutions = combine_exact((0, 1, 2, 3), candidates, residual)
        local_cartesian = local_direct = 0
        for rows in itertools.product(*(candidates[age] for age in (0, 1, 2, 3))):
            local_cartesian += 1
            joined = Counter(itertools.chain.from_iterable(rows))
            local_direct += joined == residual
        require(local_direct == len(solutions),
                (parent, predicted, local_cartesian, local_direct, len(solutions)))
        cartesian += local_cartesian
        direct += local_direct
        recursive += len(solutions)
        if solutions:
            parent_histogram[len(solutions)] += 1
        for state in solutions:
            age3_census[state[3]] += 1
            unique_states[row_key(state)] = state
    require((compatible, predicted_in_support) == (8055, 1464),
            (compatible, predicted_in_support))
    require(birth_census == Counter({7: 6540, 8: 1356, 9: 159}), birth_census)
    require(cartesian == 1497412, cartesian)
    require(direct == recursive == len(unique_states) == 3507,
            (direct, recursive, len(unique_states)))
    require(parent_histogram == Counter({3: 171, 6: 269, 9: 76, 12: 58}),
            parent_histogram)
    require(sum(count * parents_for_count
                for count, parents_for_count in parent_histogram.items()) == 3507,
            parent_histogram)
    require(age3_census == Counter({(8, 8): 3144, (8, 10): 327, (10, 8): 36}),
            age3_census)
    return {
        "scope": "all exact order-nine transitions from deduplicated reachable order-eight current states satisfying the explicit anchor assumptions",
        "order8_reachable_current_states": len(parents),
        "anchor_birth_compatible_current_states": compatible,
        "birth_layer_census": counter_items(birth_census),
        "predicted_age3_row_contained_in_residual_parents": predicted_in_support,
        "parents_with_at_least_one_exact_completion": sum(parent_histogram.values()),
        "parents_by_exact_completion_count": [[count, parent_histogram[count]]
                                               for count in sorted(parent_histogram)],
        "cartesian_candidates_checked": cartesian,
        "direct_full_cartesian_exact_completions": direct,
        "recursive_capacity_exact_completions": recursive,
        "unique_order9_current_states": len(unique_states),
        "age3_row_census": [
            {"layers": list(row), "first_step_difference": row[1] - row[0],
             "exact_completion_count": age3_census[row]}
            for row in sorted(age3_census)
        ],
        "recursive_and_direct_counts_agree": True,
        "current_states_not_historical_rule_tables": True,
        "whole_order9_general_separable_class_exhausted": False,
        "saved_target_read": True,
    }


def explicit_history_certificate(residuals: dict[int, Counter[int]],
                                 states_by_order: dict[int, list[dict]]) -> dict:
    rows = []
    path_records = []
    census_keys = {n: {row_key(state) for state in states_by_order[n]}
                   for n in range(4, 9)}
    for n in range(4, AUDIT_MAX_ORDER + 1):
        state = ANCHOR_HISTORY[n]
        require(set(state) == set(active_ages(n)), (n, state.keys()))
        require(all(len(state[age]) == cohort_length(n, age) for age in state),
                (n, state))
        if n <= 8:
            require(row_key(state) in census_keys[n],
                    (n, "anchor history absent from exhaustive census"))
        joined = Counter(itertools.chain.from_iterable(state.values()))
        require(joined == residuals[n], (n, joined, residuals[n]))
        if n > 4:
            previous = ANCHOR_HISTORY[n - 1]
            for age in previous:
                new = state[age]
                old = previous[age]
                shift = new[0] - old[0]
                require(len(new) == len(old) + 1 and
                        new[:-1] == tuple(value + shift for value in old),
                        (n, age, old, new, shift))
        for record in overflow_records(n, direct=True):
            i, j, age = record["pair_i"], record["pair_j"], record["age"]
            r = anchor(age)
            x, z = i - r, j - r - 1
            layer = state[age][x]
            word = record["path_word"]
            target = expected_pair_partition(n, i, j)
            require(root_filter_partition(n, word) == target and
                    path_from_partition(n, target) == word,
                    (n, i, j, word, target))
            path_records.append({
                "order": n, "pair_i": i, "pair_j": j, "age": age,
                "x": x, "z": z, "layer": layer, "path_word": word,
                "target": list(target),
            })
        rows.append({"order": n,
                     "layers": {str(age): list(state[age]) for age in sorted(state)},
                     "residual_counter": counter_items(joined)})
    require(len(path_records) == 49, len(path_records))
    require(Counter(record["layer"] for record in path_records) ==
            Counter(itertools.chain.from_iterable(
                residuals[n].elements() for n in range(4, 10))),
            "anchor explicit path records")
    birth = calibrated_row(ANCHOR_HISTORY[7][2], 3, 0)
    next_row = calibrated_row(ANCHOR_HISTORY[8][2], 3, 1)
    require(birth == list(ANCHOR_HISTORY[8][3]) == [7] and
            next_row == list(ANCHOR_HISTORY[9][3]) == [8, 8],
            (birth, next_row))
    parent_birth, parent_prediction = predicted_age3_rows(ANCHOR_HISTORY[8])
    require(parent_birth == 7 and parent_prediction == (8, 8),
            (parent_birth, parent_prediction))
    signatures = history_signatures(ANCHOR_HISTORY)
    for record in path_records:
        signature = signatures[str(record["age"])]
        require(layer_from_AB(record["age"], record["x"], record["z"],
                              signature["A"], signature["B"]) == record["layer"],
                record)
    require(signatures["3"]["u"] == [7, 8] and signatures["3"]["w"] == 0 and
            signatures["3"]["A"] == [0, 1] and signatures["3"]["B"] == [0, 0],
            signatures["3"])
    return {
        "orders": [4, AUDIT_MAX_ORDER], "rows": rows,
        "canonical_signatures": signatures,
        "actual_path_records": path_records,
        "total_actual_overflow_paths_represented": len(path_records),
        "every_old_cohort_prefix_is_a_uniform_translation": True,
        "age3_anchor_birth_and_first_step_generation_checked": True,
        "age3_birth_row": birth, "age3_next_row": next_row,
        "every_mixed_defect_is_zero_by_A_plus_B_form": True,
        "area_cells_and_partition_inverse_checked_for_all_49_paths": True,
        "orders7_through9_are_conditional_saved_targets": True,
        "history_is_one_completion_not_the_identified_actual_rule": True,
    }


def round141_fixed_parent_contrast(residual: Counter[int]) -> dict:
    parent = ROUND141_PARENT
    birth, predicted = predicted_age3_rows(parent)
    require(parent[3][0] == birth == 7 and predicted == (8, 4),
            (parent, birth, predicted))
    candidates = {age: candidate_rows(parent[age], residual)
                  for age in (0, 1, 2, 3)}
    completions = combine_exact((0, 1, 2, 3), candidates, residual)
    cartesian = 0
    for _ in itertools.product(*(candidates[age] for age in (0, 1, 2, 3))):
        cartesian += 1
    require(len(completions) == 90 and cartesian == 51000,
            (len(completions), cartesian))
    retained = [state for state in completions if state[3] == predicted]
    require(not retained and 4 not in residual, (retained, residual))
    require(completions[0][3] == (13, 14) and completions[1][3] == (14, 13),
            completions[:2])
    return {
        "scope": "only the fixed round-141 order-eight parent and its ninety old completions",
        "parent_age2_layers": list(parent[2]),
        "calibrated_birth_layer": birth,
        "existing_birth_layer_matches_calibration": True,
        "forced_order9_age3_row": list(predicted),
        "round141_cartesian_candidates": cartesian,
        "round141_exact_completions": len(completions),
        "old_completions_retained_by_new_anchor_subclass": len(retained),
        "forced_second_value_4_absent_from_order9_residual_support": True,
        "old_first_two_age3_rows": [list(completions[0][3]), list(completions[1][3])],
        "general_separable_class_falsified": False,
        "actual_target_excluded": False,
        "whole_order9_general_separable_class_exhausted": False,
    }


def build_saved_target_audit() -> dict:
    source, residuals = saved_residuals()
    census, states_by_order = reachable_census(residuals)
    global_audit = global_anchor_audit(states_by_order, residuals[9])
    explicit = explicit_history_certificate(residuals, states_by_order)
    contrast = round141_fixed_parent_contrast(residuals[9])
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-anchor-cohort-split-finite-audit-round142-v1",
            "round": 142, "date": "2026-12-05",
            "target_file_read": True, "used_in_main_construction": False,
            "solver_used": False, "binary_assignment_variables_used": False,
            "saved_target_orders_available": [1, 9],
            "saved_residual_orders_available": [4, 9],
            "orders7_through9_conditional_saved_targets_used": True,
            "global_reachable_current_row_state_census_orders": [4, 8],
            "order8_reachable_current_states": 84025,
            "order9_anchor_subclass_from_reachable_parents_exhausted": True,
            "whole_order9_general_separable_class_exhausted": False,
            "whole_order9_current_state_census_performed": False,
            "stable_i_plus_j_calibration_is_an_explicit_assumption": True,
            "common_age_jump_is_an_explicit_naturalness_assumption": True,
            "path_geometry_alone_forces_common_age_jump": False,
            "exact_completion_count_is_not_historical_rule_table_count": True,
            "order10_saved_residual_available": False,
            "arbitrary_order_actual_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "saved_target_source": source,
        "saved_residual_layers": {str(n): counter_items(residuals[n])
                                  for n in sorted(residuals)},
        "global_current_row_state_census": {
            "rows": census,
            "meaning": "distinct current-order layer tables reachable by some stable history; not historical rule counts",
            "no_order9_global_census_claimed": True,
        },
        "global_anchor_order9_audit": global_audit,
        "explicit_anchor_completion": explicit,
        "round141_fixed_parent_contrast": contrast,
        "conclusion": {
            "common_jump_compresses_but_does_not_uniquely_identify_first_step_difference": True,
            "exact_age3_first_step_differences": [-2, 0, 2],
            "anchor_subclass_has_3507_exact_transitions_or_current_states_in_the_stated_scope": True,
            "3507_is_not_a_count_of_actual_candidate_rules": True,
            "round141_old_90_completions_do_not_satisfy_the_new_subclass_at_that_parent": True,
            "general_separable_class_excluded": False,
            "actual_target_rule_identified": False,
            "original_problem_solved": False,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--audit-witness", default=str(DEFAULT_AUDIT))
    parser.add_argument("--sha256")
    parser.add_argument("--audit-sha256")
    args = parser.parse_args()
    try:
        main_bytes = Path(args.witness).read_bytes()
        audit_bytes = Path(args.audit_witness).read_bytes()
        main_raw = json.loads(main_bytes)
        audit_raw = json.loads(audit_bytes)
        main_rebuilt = build_analysis()
        audit_rebuilt = build_saved_target_audit()
        require(main_raw == main_rebuilt, "main witness field mismatch")
        require(audit_raw == audit_rebuilt, "audit witness field mismatch")
        require(main_bytes == serialized(main_rebuilt), "main witness byte mismatch")
        require(audit_bytes == serialized(audit_rebuilt), "audit witness byte mismatch")
        if args.sha256:
            require(digest(main_bytes) == args.sha256, "main witness SHA-256 mismatch")
        if args.audit_sha256:
            require(digest(audit_bytes) == args.audit_sha256,
                    "audit witness SHA-256 mismatch")
        output = {
            "field_identical": True, "byte_identical": True,
            "audit_field_identical": True, "audit_byte_identical": True,
            "main_sha256": digest(main_bytes), "audit_sha256": digest(audit_bytes),
            "formula_anchor_splits": 110,
            "formula_old_paths": 770,
            "direct_actual_old_paths": 210,
            "direct_old_and_new_words": 420,
            "synthetic_generated_rows": 80,
            "synthetic_generated_positions": 440,
            "order8_reachable_current_states": 84025,
            "anchor_birth_compatible_current_states": 8055,
            "cartesian_candidates_checked": 1497412,
            "anchor_exact_transitions_or_current_states": 3507,
            "parents_with_solutions": 574,
            "explicit_actual_overflow_paths": 49,
            "round141_old_completions_retained": 0,
            "whole_order9_general_separable_class_exhausted": False,
            "path_geometry_alone_forces_common_age_jump": False,
            "project_module_imported": any(name == "typeb" or name.startswith("typeb.")
                                           for name in sys.modules),
            "target_file_read": False,
            "original_problem_solved": False,
        }
        require(not output["project_module_imported"], "project module contamination")
        print(json.dumps(output, ensure_ascii=False, indent=2))
    except Exception as exc:
        print(f"replay failed: {exc}", file=sys.stderr)
        raise SystemExit(1) from exc


if __name__ == "__main__":
    main()
