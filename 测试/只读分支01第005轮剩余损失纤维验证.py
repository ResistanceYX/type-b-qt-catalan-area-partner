#!/usr/bin/env python3
"""Independent standard-library replay for Branch 01 Round 005.

No project module or repository file is imported or read.  The root filter is
rebuilt through central closure and self-conjugate Type-A diagrams, rather
than through the main module's root-poset coordinates.  Residual candidates,
all ten gap-six skeletons, contact readings, old H/gap-five/double-H key
fibers, and the sharp period-three subfamily law are reconstructed locally.
Normal and optimized runs emit identical canonical bytes.  Finite unrestricted
periodic checks are evidence only, not an arbitrary-rank uniqueness theorem.
"""
import collections
import functools
import hashlib
import itertools
import json
import math
import sys
from types import SimpleNamespace


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def independent_area(word: str) -> int:
    n = len(word) // 2
    x = y = result = 0
    for step in word:
        if step == "N":
            result += min(y, 2 * n - y) - x
            y += 1
        else:
            x += 1
    return result


def central_closure(prefix: str) -> str:
    height = 0
    for step in prefix:
        height += 1 if step == "N" else -1
        require(height >= 0, prefix)
    return prefix + "".join("E" if step == "N" else "N"
                            for step in reversed(prefix))


def area_vector_type_a(word: str) -> list[int]:
    east = north = 0
    result = []
    for step in word:
        if step == "N":
            result.append(north - east)
            north += 1
        else:
            east += 1
    return result


def conjugate_partition(partition) -> tuple[int, ...]:
    partition = tuple(partition)
    require(all(type(value) is int and value > 0 for value in partition) and
            all(partition[index] >= partition[index + 1]
                for index in range(len(partition) - 1)), partition)
    return tuple(sum(row > column for row in partition)
                 for column in range(partition[0] if partition else 0))


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    vector = area_vector_type_a(central_closure(word))
    m = len(vector)
    rows = []
    for row in range(m):
        index = m - 1 - row
        require(0 <= vector[index] <= index, (word, vector, index))
        rows.append(index - vector[index])
    while rows and rows[-1] == 0:
        rows.pop()
    gamma = tuple(rows)
    require(conjugate_partition(gamma) == gamma, (word, gamma))
    partition = tuple(row - index for index, row in enumerate(gamma) if row > index)
    require(all(partition[index] > partition[index + 1]
                for index in range(len(partition) - 1)), (word, partition))
    require(independent_area(word) == n * n - sum(partition), (word, partition))
    return partition


def path_from_partition(n: int, partition) -> str:
    partition = tuple(partition)
    require(all(type(value) is int and value > 0 for value in partition) and
            all(partition[index] > partition[index + 1]
                for index in range(len(partition) - 1)), partition)
    shifted = frozenset((row, row + offset) for row, part in enumerate(partition)
                        for offset in range(part))
    triangle = frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                         if i < j and i + j <= 2 * n - 1)
    transformed = frozenset((i, 2 * n - 1 - j) for i, j in shifted)
    require(transformed <= triangle, (n, partition))
    ideal = triangle - transformed
    word = []
    x = y = previous_x = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        entries = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in entries), (n, y, entries))
        new_x = min(entries) if entries else capacity
        if new_x < previous_x:
            while len(word) < 2 * n:
                require(x < y, (n, partition, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous_x < new_x:
            require(x < y, (n, partition, "E"))
            word.append("E")
            x += 1
            previous_x += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(root_filter_partition(n, result) == partition and
            independent_area(result) == n * n - sum(partition), (n, partition, result))
    return result


def maximal_runs(rows) -> list[tuple[int, int]]:
    result = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result


def corner_word(n: int, support) -> str:
    support = tuple(support)
    require(support and list(support) == sorted(set(support)) and
            all(0 <= row < n for row in support), (n, support))
    pieces = []
    position = 0
    for number, (start, length) in enumerate(maximal_runs(support)):
        gap = start - position if number == 0 else start - position - 1
        require(gap >= 0, (n, support, gap))
        pieces.append("NE" * gap)
        terminal = start + length == n
        pieces.append("NN" + "EN" * (length - 1) + ("" if terminal else "EE"))
        position = start + length
    pieces.append("NE" * max(0, n - 1 - position))
    result = "".join(pieces)
    require(len(result) == 2 * n and independent_area(result) == len(support),
            (n, support, result))
    return result


def replace_en_with_ne(word: str, heavy_row: int) -> str:
    position = 2 * heavy_row + 2
    require(word[position:position + 2] == "EN", (word, heavy_row, position))
    return word[:position] + "NE" + word[position + 2:]


def external_rank_bound(rank: int, external_size: int) -> int:
    require(type(rank) is int and rank >= 0 and 1 <= external_size <= 4,
            (rank, external_size))
    return {1: 2 * rank + 1, 2: rank + 6, 3: 9, 4: 3}[external_size]


def legacy_h_member(n: int, heavy: int, ordinary) -> dict:
    ordinary = tuple(ordinary)
    require(list(ordinary) == sorted(set(ordinary)) and
            all(0 <= row < n - 1 for row in ordinary) and
            0 <= heavy <= n - 2 and not {heavy, heavy + 1} & set(ordinary),
            (n, heavy, ordinary))
    losses = {row: 1 for row in ordinary}
    losses.update({heavy: 2, heavy + 1: 1})
    beta = tuple(losses.get(row, 0) for row in range(n))
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (n, heavy, ordinary, beta))
    word = replace_en_with_ne(corner_word(n, tuple(sorted(losses))), heavy)
    zero = (set(ordinary) | {row + 1 for row in ordinary} |
            {heavy} | ({heavy + 2} if heavy + 2 < n else set()))
    signature = signature_from_zero_even(n, zero, ordinary)
    require(descent_signature(word) == signature and independent_area(word) == len(ordinary) + 3,
            (n, heavy, ordinary, word, signature))
    return {"heavy_start": heavy, "ordinary_rows": list(ordinary), "word": word,
            "area": len(ordinary) + 3, "zero_rows": sorted(zero),
            "even_descents": [2 * row + 2 for row in ordinary],
            "signature": list(signature), "strict_partition": list(partition),
            "loss_vector": list(beta), "strict_inverse_checked": False}


def legacy_complete_h_fiber(n: int, heavy: int, ordinary, check_inverse=False) -> dict:
    first = legacy_h_member(n, heavy, ordinary)
    target = set(first["zero_rows"])
    members = []
    for candidate in range(n - 1):
        if {candidate, candidate + 1} & set(ordinary):
            continue
        member = legacy_h_member(n, candidate, ordinary)
        if set(member["zero_rows"]) == target:
            members.append(member)
    require(any(member["heavy_start"] == heavy for member in members), (n, heavy, ordinary))
    return {"order": n, "area": len(ordinary) + 3, "ordinary_rows": list(ordinary),
            "class_kind": "independent_set_equation", "heavy_starts": [m["heavy_start"] for m in members],
            "complete_actual_fiber_size": len(members), "signature": first["signature"],
            "members": members, "complete_actual_fiber": True}


def legacy_gap5_parameters(n: int, heavy: int, even_rows):
    rows = tuple(even_rows)
    require(list(rows) == sorted(set(rows)) and all(0 <= row < n - 1 for row in rows) and
            0 <= heavy <= n - 3 and not {heavy, heavy + 2} & set(rows),
            (n, heavy, rows))
    split = 3 if heavy + 1 in rows else 2
    ordinary = set(rows)
    if split == 3:
        ordinary.remove(heavy + 1)
    return rows, split, tuple(sorted(ordinary))


def legacy_gap5_member(n: int, heavy: int, even_rows) -> dict:
    rows, split, ordinary = legacy_gap5_parameters(n, heavy, even_rows)
    losses = {row: 1 for row in ordinary}
    losses.update({heavy: split, heavy + 1: 2, heavy + 2: 1})
    beta = tuple(losses.get(row, 0) for row in range(n))
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (n, heavy, rows, beta))
    word = corner_word(n, tuple(sorted(losses)))
    word = replace_en_with_ne(word, heavy)
    word = replace_en_with_ne(word, heavy + 1)
    if heavy + 1 in rows:
        position = 2 * heavy + 3
        require(word[position:position + 2] == "EN", (n, heavy, rows, word))
        word = word[:position] + "NE" + word[position + 2:]
    zero = set(rows) | {row + 1 for row in rows} | {heavy}
    if heavy + 3 < n:
        zero.add(heavy + 3)
    signature = signature_from_zero_even(n, zero, rows)
    require(descent_signature(word) == signature and independent_area(word) == len(rows) + 5 and
            losses_from_word(word) == beta, (n, heavy, rows, word))
    return {"order": n, "heavy_start": heavy, "even_rows": list(rows), "split_c": split,
            "ordinary_rows": list(ordinary), "word": word, "area": len(rows) + 5,
            "zero_rows": sorted(zero), "signature": list(signature), "loss_vector": list(beta),
            "strict_partition": list(partition), "strict_inverse_checked": False}


def legacy_complete_gap5_fiber(n: int, heavy: int, even_rows, check_inverse=False) -> dict:
    first = legacy_gap5_member(n, heavy, even_rows)
    target = set(first["zero_rows"])
    members = []
    for candidate in range(n - 2):
        if {candidate, candidate + 2} & set(even_rows):
            continue
        member = legacy_gap5_member(n, candidate, even_rows)
        if set(member["zero_rows"]) == target:
            members.append(member)
    require(any(member["heavy_start"] == heavy for member in members), (n, heavy, even_rows))
    return {"order": n, "area": first["area"], "signature": first["signature"],
            "even_rows": list(even_rows), "ordinary_closure": sorted(set(even_rows) |
                {row + 1 for row in even_rows}), "zero_rows": first["zero_rows"],
            "class_kind": "independent_set_equation", "complete_actual_fiber_size": len(members),
            "sharp_size_bound": max(2, len(even_rows)), "heavy_starts": [m["heavy_start"] for m in members],
            "split_c_values": [m["split_c"] for m in members], "internal_charge_rows": [],
            "members": members}


def legacy_separated_parameters(n: int, heavy_starts, even_rows):
    heavy = tuple(heavy_starts)
    rows = tuple(even_rows)
    require(len(heavy) == 2 and list(heavy) == sorted(set(heavy)) and heavy[1] - heavy[0] >= 3 and
            all(0 <= row <= n - 2 for row in heavy) and
            list(rows) == sorted(set(rows)) and all(0 <= row < n - 1 for row in rows) and
            not set(rows) & {row for h in heavy for row in (h, h + 1)} and
            any(row not in rows for row in range(heavy[0] + 2, heavy[1])),
            (n, heavy, rows))
    return heavy, rows


def legacy_double_h_record(n: int, heavy_starts, even_rows) -> dict:
    heavy, rows = legacy_separated_parameters(n, heavy_starts, even_rows)
    zero = set(rows) | {row + 1 for row in rows}
    for h in heavy:
        zero.add(h)
        if h + 2 < n:
            zero.add(h + 2)
    signature = signature_from_zero_even(n, zero, rows)
    return {"order": n, "core_count": 2, "heavy_starts": list(heavy), "even_rows": list(rows),
            "ordinary_closure": sorted(set(rows) | {row + 1 for row in rows}),
            "core_tokens": [sorted({h} | ({h + 2} if h + 2 < n else set())) for h in heavy],
            "zero_rows": sorted(zero), "area": len(rows) + 6, "even_descent_count": len(rows),
            "gap": 6, "signature": list(signature)}


def legacy_complete_double_h_fiber(n: int, heavy_starts, even_rows,
                                   check_inverse=False, include_words=True) -> dict:
    first = legacy_double_h_record(n, heavy_starts, even_rows)
    target = set(first["zero_rows"])
    members = []
    for pair in itertools.combinations(range(n - 1), 2):
        try:
            record = legacy_double_h_record(n, pair, even_rows)
        except VerificationError:
            continue
        if set(record["zero_rows"]) == target:
            members.append(record)
    require(any(member["heavy_starts"] == list(heavy_starts) for member in members),
            (n, heavy_starts, even_rows))
    result = dict(first)
    result.update({"rank": len(even_rows), "complete_double_h_subfamily_fiber_size": len(members),
                   "heavy_start_pairs": [m["heavy_starts"] for m in members], "members": members})
    return result


def legacy_gap4_member(n: int, kind: str, parameters: dict, check_inverse=False) -> dict:
    require(kind == "A_terminal_31" and set(parameters) == {"prefix_rows"},
            (n, kind, parameters))
    prefix = tuple(parameters["prefix_rows"])
    require(list(prefix) == sorted(set(prefix)) and all(0 <= row < n - 2 for row in prefix),
            (n, prefix))
    losses = {row: 1 for row in prefix}
    losses.update({n - 2: 3, n - 1: 1})
    beta = tuple(losses.get(row, 0) for row in range(n))
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (n, kind, parameters, beta))
    word = path_from_partition(n, partition)
    require(losses_from_word(word) == beta and independent_area(word) == sum(beta),
            (n, kind, parameters, word))
    return {"kind": kind, "parameters": {"prefix_rows": list(prefix)}, "word": word,
            "area": sum(beta), "gap": 4, "signature": list(descent_signature(word)),
            "loss_vector": list(beta), "strict_inverse_checked": bool(check_inverse)}


# Local replacements for the earlier-round interfaces used by the replay below.
previous = SimpleNamespace(
    VerificationError=VerificationError, require=require, canonical_bytes=canonical_bytes,
    root_filter_partition=root_filter_partition, path_from_partition=path_from_partition,
    external_rank_bound=external_rank_bound, complete_double_h_fiber=legacy_complete_double_h_fiber,
    base=SimpleNamespace(corner_word=corner_word, replace_en_with_ne=replace_en_with_ne),
    cores=SimpleNamespace(gap4_member=legacy_gap4_member))
previous.previous = SimpleNamespace(
    complete_gap5_fiber=legacy_complete_gap5_fiber,
    previous=SimpleNamespace(complete_h_fiber=legacy_complete_h_fiber))

BRANCH = "01"
ROUND = 5
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = "eee958eed7ef3f7eaac50a209b41e2283861bed5"
PREVIOUS_ROUND_COMMIT = "3005ffcc6758fcf348cc203add56bcc7ed504a24"
FULL_CENSUS_ORDERS = tuple(range(1, 11))
LEGACY_ROOT_CROSSCHECK_MAX_ORDER = 8
CONTACT_READING_ORDERS = tuple(range(4, 13))
CONTACT_FULL_INVERSE_ORDERS = tuple(range(4, 12))
CONTACT_STRICT_MAX_ORDER = 8
CONTACT_SHARP_RANKS = (3, 4, 5, 6, 7, 8, 10, 25, 100, 1000)
FINITE_PERIODIC_UNRESTRICTED_RANKS = (3, 6, 7, 8)
CONTACT_LABELS = frozenset({
    "N(2,1,2,1)", "T(2,1,2,1)", "N(2,1)+N(2,1)", "N(2,1)+T(2,1)"})
GAP6_LABELS = frozenset({
    "T(3,3,1)", "T(2,3,1)", "T(3,2,1,1)", "T(2,2,1,1)",
    "N(2,1,2,1)", "T(2,1,2,1)", "N(3,2,1)+tau", "N(2,2,1)+tau",
    "N(2,1)+N(2,1)", "N(2,1)+T(2,1)"})


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def ballot_words(n: int):
    validate_order(n)

    def visit(x: int, y: int, prefix: str):
        if len(prefix) == 2 * n:
            yield prefix
            return
        yield from visit(x, y + 1, prefix + "N")
        if x < y:
            yield from visit(x + 1, y, prefix + "E")

    yield from visit(0, 0, "")


def descent_signature(word: str) -> tuple[int, ...]:
    require(type(word) is str and len(word) % 2 == 0 and
            set(word) <= {"N", "E"}, word)
    return tuple(index + 1 for index in range(len(word) - 1)
                 if word[index:index + 2] == "NE")


def even_rows_from_signature(n: int, signature) -> tuple[int, ...]:
    validate_order(n)
    signature = tuple(signature)
    require(list(signature) == sorted(set(signature)) and
            all(type(position) is int and 1 <= position <= 2 * n - 1
                for position in signature), (n, signature))
    rows = tuple(position // 2 - 1 for position in signature if position % 2 == 0)
    require(all(0 <= row <= n - 2 for row in rows), (n, signature, rows))
    return rows


def zero_rows_from_signature(n: int, signature) -> set[int]:
    signature = tuple(signature)
    even_rows_from_signature(n, signature)
    return {row for row in range(n) if 2 * row + 1 not in signature}


def signature_from_zero_even(n: int, zero: set[int], even_rows) -> tuple[int, ...]:
    validate_order(n)
    rows = tuple(even_rows)
    require(list(rows) == sorted(set(rows)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in rows), rows)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    even = {2 * row + 2 for row in rows}
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(even | odd))


def validate_beta(n: int, beta) -> tuple[int, ...]:
    validate_order(n)
    beta = tuple(beta)
    require(len(beta) == n and
            all(type(value) is int and value >= 0 for value in beta), (n, beta))
    return beta


def fitted_partition_from_beta(n: int, beta):
    """Return the fitted strict partition, or None for an illegal loss vector."""
    beta = validate_beta(n, beta)
    partition = [2 * n - 1 - 2 * row - beta[row] for row in range(n)]
    while partition and partition[-1] == 0:
        partition.pop()
    if any(value <= 0 for value in partition):
        return None
    if any(partition[row] <= partition[row + 1]
           for row in range(len(partition) - 1)):
        return None
    return tuple(partition)


def word_from_losses(n: int, beta) -> str:
    """Linear threshold inverse; no quadratic root-poset object is constructed."""
    beta = validate_beta(n, beta)
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (n, beta, "nonfitted loss vector"))
    word = []
    x = y = previous_x = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        new_x = next((row for row in range(min(capacity, n))
                      if row + beta[row] >= y), capacity)
        if new_x < previous_x:
            while len(word) < 2 * n:
                require(x < y, (n, beta, "invalid terminal E run"))
                word.append("E")
                x += 1
            break
        while previous_x < new_x:
            require(x < y, (n, beta, "invalid E step"))
            word.append("E")
            x += 1
            previous_x += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n, (n, beta, result))
    return result


def losses_from_word(word: str) -> tuple[int, ...]:
    """Recover beta by a difference array over ideal-cell column intervals."""
    n = len(word) // 2
    validate_order(n)
    require(set(word) <= {"N", "E"}, word)
    difference = [0] * (n + 1)
    x = y = 0
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            require(0 <= x <= capacity <= n, (word, x, y, capacity))
            difference[x] += 1
            difference[capacity] -= 1
            y += 1
        else:
            x += 1
    beta = []
    value = 0
    for row in range(n):
        value += difference[row]
        beta.append(value)
    require(all(loss >= 0 for loss in beta), (word, beta))
    return tuple(beta)


def area_from_losses(beta) -> int:
    require(all(type(value) is int and value >= 0 for value in beta), beta)
    return sum(beta)


def positive_loss_runs(beta) -> list[tuple[int, tuple[int, ...], bool]]:
    beta = tuple(beta)
    require(beta and all(type(value) is int and value >= 0 for value in beta), beta)
    rows = [row for row, value in enumerate(beta) if value]
    result = []
    start = 0
    while start < len(rows):
        stop = start + 1
        while stop < len(rows) and rows[stop] == rows[stop - 1] + 1:
            stop += 1
        first, last = rows[start], rows[stop - 1] + 1
        result.append((first, beta[first:last], last == len(beta)))
        start = stop
    return result


def reduce_run(run, terminal: bool) -> tuple[int, ...]:
    run = tuple(run)
    require(run and all(type(value) is int and value > 0 for value in run) and
            type(terminal) is bool, (run, terminal))
    if all(value == 1 for value in run):
        return (1,)
    heavy = [row for row, value in enumerate(run) if value >= 2]
    first, last = heavy[0], heavy[-1]
    out = [run[first]]
    previous_heavy = first
    for row in heavy[1:]:
        if row > previous_heavy + 1:
            out.append(1)
        out.append(run[row])
        previous_heavy = row
    trailing = len(run) - last - 1
    require(trailing >= 1, (run, terminal))
    out.extend([1] * (min(trailing, 2) if terminal else 1))
    return tuple(out)


def validate_canonical_core(core, terminal: bool) -> tuple[int, ...]:
    core = tuple(core)
    require(core and all(type(value) is int and value > 0 for value in core) and
            type(terminal) is bool, (core, terminal))
    if core == (1,):
        return core
    heavy = [row for row, value in enumerate(core) if value >= 2]
    require(heavy and heavy[0] == 0, (core, "leading ordinary row"))
    for left, right in zip(heavy, heavy[1:]):
        require(right in (left + 1, left + 2) and
                (right == left + 1 or core[left + 1] == 1),
                (core, "uncompressed internal block"))
    trailing = len(core) - heavy[-1] - 1
    require(trailing >= 1 and all(value == 1 for value in core[heavy[-1] + 1:]) and
            ((not terminal and trailing == 1) or (terminal and trailing in (1, 2))) and
            reduce_run(core, terminal) == core, (core, terminal))
    return core


@functools.lru_cache(None)
def atomic_core_record(core, terminal: bool) -> dict:
    core = validate_canonical_core(core, terminal)
    n = len(core) + int(not terminal)
    require(n >= 2, (core, terminal))
    beta = core + ((0,) if not terminal else ())
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (core, terminal))
    word = word_from_losses(n, beta)
    signature = descent_signature(word)
    area = sum(core)
    even = sum(position % 2 == 0 for position in signature)
    return {"losses": list(core), "terminal": terminal, "order": n, "word": word,
            "strict_partition": list(partition), "area": area,
            "even_descents": even, "gap": area - even,
            "heavy_count": sum(value >= 2 for value in core),
            "extra_loss": sum(value - 1 for value in core)}


def skeleton_label(signature) -> str:
    cores_part, tau = signature
    pieces = [("T" if terminal else "N") + "(" + ",".join(map(str, core)) + ")"
              for core, terminal in cores_part]
    return "+".join(pieces) + ("+tau" if tau else "")


def fast_skeleton(word: str) -> dict:
    """Canonical skeleton from losses, with no legacy root-filter call."""
    n = len(word) // 2
    beta = losses_from_word(word)
    signature = descent_signature(word)
    even = sum(position % 2 == 0 for position in signature)
    area = sum(beta)
    gap = area - even
    records = []
    free = tau = 0
    for start, run, terminal in positive_loss_runs(beta):
        core = reduce_run(run, terminal)
        free += len(run) - len(core)
        if core == (1,):
            if terminal:
                tau = 1
            else:
                free += 1
            continue
        record = atomic_core_record(core, terminal)
        require(record["gap"] >= 3, (word, start, run, record))
        records.append(record)
    core_area = sum(record["area"] for record in records) + tau
    core_gap = sum(record["gap"] for record in records) + tau
    require(area == core_area + free and gap == core_gap and
            len(records) <= gap // 3 and
            all(not record["terminal"] or record is records[-1] for record in records) and
            (not tau or all(not record["terminal"] for record in records)),
            (word, beta, area, gap, records, free, tau))
    signature_value = (tuple((tuple(record["losses"]), record["terminal"])
                             for record in records), tau)
    return {"nonordinary_cores": records, "ordinary_terminal_tau": tau,
            "free_ordinary_rows": free, "core_area": core_area, "core_gap": core_gap,
            "actual_area": area, "actual_gap": gap, "loss_vector": list(beta),
            "label": skeleton_label(signature_value)}


def histogram_rows(counter) -> list[list[int]]:
    return [[int(key), int(counter[key])] for key in sorted(counter)]


@functools.lru_cache(None)
def positive_compositions(total: int, count: int) -> tuple[tuple[int, ...], ...]:
    require(type(total) is int and type(count) is int and total >= 0 and count >= 0,
            (total, count))
    if count == 0:
        return ((),) if total == 0 else ()
    if total < count:
        return ()
    result = []
    for cuts in itertools.combinations(range(1, total), count - 1):
        points = (0,) + cuts + (total,)
        result.append(tuple(points[index + 1] - points[index] for index in range(count)))
    return tuple(result)


@functools.lru_cache(None)
def residual_vectors(n: int, gap: int) -> tuple[tuple[int, ...], ...]:
    validate_order(n)
    require(type(gap) is int and gap >= 0, gap)
    if gap == 0:
        return ((0,) * n,)
    result = []
    for count in range(1, min(n, gap) + 1):
        for support in itertools.combinations(range(n), count):
            for composition in positive_compositions(gap, count):
                gamma = [0] * n
                for row, value in zip(support, composition):
                    gamma[row] = value
                result.append(tuple(gamma))
    require(len(result) == math.comb(n + gap - 1, gap), (n, gap, len(result)))
    return tuple(result)


def residual_beta(n: int, even_rows, gamma) -> tuple[int, ...]:
    rows = even_rows_from_signature(n, [2 * row + 2 for row in even_rows])
    gamma = validate_beta(n, gamma)
    row_set = set(rows)
    return tuple(int(row in row_set) + gamma[row] for row in range(n))


def residual_member(n: int, gap: int, even_rows, gamma,
                    check_legacy_root: bool = False) -> dict:
    beta = residual_beta(n, even_rows, gamma)
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (n, gap, even_rows, gamma))
    word = word_from_losses(n, beta)
    signature = descent_signature(word)
    area = len(even_rows) + gap
    require(sum(beta) == area and losses_from_word(word) == beta and
            even_rows_from_signature(n, signature) == tuple(even_rows),
            (n, gap, even_rows, gamma, word, beta, signature))
    if check_legacy_root:
        require(previous.root_filter_partition(n, word) == partition and
                previous.path_from_partition(n, partition) == word,
                (n, gap, even_rows, gamma, word, partition))
    return {"order": n, "gap": gap, "even_rows": list(even_rows),
            "residual_losses": list(gamma), "loss_vector": list(beta),
            "strict_partition": list(partition), "word": word, "area": area,
            "signature": list(signature), "legacy_root_checked": check_legacy_root}


def residual_groups_for_rows(n: int, gap: int, even_rows,
                             check_legacy_root: bool = False):
    """Group every realized word with these even rows by its complete actual key."""
    rows = even_rows_from_signature(n, [2 * row + 2 for row in even_rows])
    fitted_count = 0
    groups = {}
    for gamma in residual_vectors(n, gap):
        beta = residual_beta(n, rows, gamma)
        partition = fitted_partition_from_beta(n, beta)
        if partition is None:
            continue
        fitted_count += 1
        word = word_from_losses(n, beta)
        signature = descent_signature(word)
        if even_rows_from_signature(n, signature) != rows:
            continue
        member = residual_member(n, gap, rows, gamma, check_legacy_root)
        key = (len(rows) + gap, signature)
        groups.setdefault(key, []).append(member)
    return {"fitted_candidate_count": fitted_count, "groups": groups}


def fixed_gap_fiber_from_key(n: int, gap: int, area: int, signature,
                             check_legacy_root: bool = False,
                             include_skeletons: bool = False) -> dict:
    """Exact unrestricted actual fiber for one fixed gap and one complete key."""
    validate_order(n)
    require(type(gap) is int and gap >= 0 and type(area) is int and area >= 0,
            (n, gap, area))
    rows = even_rows_from_signature(n, signature)
    require(area == len(rows) + gap, (n, gap, area, signature, rows))
    members = []
    fitted_count = 0
    for gamma in residual_vectors(n, gap):
        beta = residual_beta(n, rows, gamma)
        if fitted_partition_from_beta(n, beta) is None:
            continue
        fitted_count += 1
        word = word_from_losses(n, beta)
        if descent_signature(word) != tuple(signature):
            continue
        member = residual_member(n, gap, rows, gamma, check_legacy_root)
        if include_skeletons:
            skeleton = fast_skeleton(word)
            require(skeleton["actual_gap"] == gap, (n, gap, word, skeleton))
            member["skeleton"] = skeleton["label"]
        members.append(member)
    require(len({member["word"] for member in members}) == len(members) and
            len({tuple(member["residual_losses"]) for member in members}) == len(members),
            (n, gap, area, signature, "duplicate residual inverse member"))
    return {"order": n, "gap": gap, "area": area, "signature": list(signature),
            "even_rows": list(rows), "rank": len(rows),
            "residual_candidate_count": len(residual_vectors(n, gap)),
            "fitted_candidate_count": fitted_count,
            "complete_actual_fixed_gap_fiber_size": len(members),
            "members": members}


def canonical_core_table(max_gap: int = 6) -> list[dict]:
    """Exhaust the rigorous fixed-gap bounds by structured canonical shapes."""
    require(type(max_gap) is int and max_gap >= 3, max_gap)
    found = []
    for heavy_count in range(1, max_gap - 1):
        for steps in itertools.product((1, 2), repeat=heavy_count - 1):
            positions = [0]
            for step in steps:
                positions.append(positions[-1] + step)
            for terminal in (False, True):
                for tail in ((1, 2) if terminal else (1,)):
                    length = positions[-1] + 1 + tail
                    if length > 2 * max_gap - 3:
                        continue
                    for values in itertools.product(range(2, max_gap), repeat=heavy_count):
                        core = [1] * length
                        for position, value in zip(positions, values):
                            core[position] = value
                        core = tuple(core)
                        core_order = len(core) + int(not terminal)
                        if fitted_partition_from_beta(
                                core_order, core + ((0,) if not terminal else ())) is None:
                            continue
                        record = atomic_core_record(core, terminal)
                        if record["gap"] <= max_gap:
                            found.append(record)
    found.sort(key=lambda record: (record["gap"], record["losses"], record["terminal"]))
    require(len({(tuple(record["losses"]), record["terminal"])
                 for record in found}) == len(found), "duplicate canonical core")
    return found


def gap_six_skeleton_classification() -> dict:
    table = canonical_core_table(6)
    by_gap = {gap: [record for record in table if record["gap"] == gap]
              for gap in range(3, 7)}
    expected_atomic = {
        3: {((2, 1), False), ((2, 1), True)},
        4: {((3, 1), True), ((2, 1, 1), True)},
        5: {((2, 2, 1), False), ((2, 2, 1), True),
            ((3, 2, 1), False), ((3, 2, 1), True)},
        6: {((2, 3, 1), True), ((3, 3, 1), True),
            ((2, 2, 1, 1), True), ((3, 2, 1, 1), True),
            ((2, 1, 2, 1), False), ((2, 1, 2, 1), True)},
    }
    for gap, expected in expected_atomic.items():
        actual = {(tuple(record["losses"]), record["terminal"]) for record in by_gap[gap]}
        require(actual == expected, (gap, actual, expected))
    labels = set()
    for record in by_gap[6]:
        labels.add(skeleton_label((((tuple(record["losses"]), record["terminal"]),), 0)))
    for record in by_gap[5]:
        if not record["terminal"]:
            labels.add(skeleton_label((((tuple(record["losses"]), False),), 1)))
    labels.update({"N(2,1)+N(2,1)", "N(2,1)+T(2,1)"})
    require(labels == GAP6_LABELS, (labels, GAP6_LABELS))
    return {"atomic_cores_through_gap_six": table,
            "gap_six_global_skeleton_labels": sorted(labels),
            "gap_six_global_skeleton_count": len(labels),
            "classification_rules": [
                "one gap-six nonordinary core and tau=0",
                "one nonterminal gap-five core and tau=1",
                "two gap-three H cores; only the second may be terminal",
            ],
            "finite_shape_search_is_inside_proved_bounds": True,
            "bounds": "heavy values <= 5, core length <= 9, heavy count <= 4; steps between heavy rows are one or two and terminal tails have one or two ones"}


def ordinary_closure(n: int, even_rows) -> set[int]:
    rows = tuple(even_rows)
    even_rows_from_signature(n, [2 * row + 2 for row in rows])
    return set(rows) | {row + 1 for row in rows if row + 1 < n}


def h_token(n: int, heavy: int) -> set[int]:
    require(type(heavy) is int and 0 <= heavy <= n - 2, (n, heavy))
    return {heavy} | ({heavy + 2} if heavy + 2 < n else set())


def contact_parameters(n: int, heavy_starts, even_rows):
    """Two H heavy blocks, allowed either to touch in one run or to separate."""
    validate_order(n, 4)
    heavy = tuple(heavy_starts)
    rows = even_rows_from_signature(n, [2 * row + 2 for row in even_rows])
    require(len(heavy) == 2 and list(heavy) == sorted(set(heavy)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in heavy) and
            heavy[1] - heavy[0] >= 2, (n, heavy, "not two legal H heavy blocks"))
    forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
    require(not set(rows) & forbidden, (n, heavy, rows, "core-adjacent even row"))
    return heavy, rows


def contact_losses(n: int, heavy_starts, even_rows) -> dict[int, int]:
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    losses = {row: 1 for row in rows}
    for heavy_row in heavy:
        losses.update({heavy_row: 2, heavy_row + 1: 1})
    beta = tuple(losses.get(row, 0) for row in range(n))
    require(fitted_partition_from_beta(n, beta) is not None, (n, heavy, rows, beta))
    return losses


def contact_record(n: int, heavy_starts, even_rows) -> dict:
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    closure = ordinary_closure(n, rows)
    tokens = [h_token(n, heavy_row) for heavy_row in heavy]
    zero = closure | tokens[0] | tokens[1]
    signature = signature_from_zero_even(n, zero, rows)
    return {"order": n, "heavy_starts": list(heavy), "even_rows": list(rows),
            "ordinary_closure": sorted(closure),
            "core_tokens": [sorted(token) for token in tokens],
            "zero_rows": sorted(zero), "area": len(rows) + 6,
            "even_descent_count": len(rows), "gap": 6,
            "signature": list(signature)}


def contact_word_by_edits(n: int, heavy_starts, even_rows) -> str:
    losses = contact_losses(n, heavy_starts, even_rows)
    word = previous.base.corner_word(n, tuple(sorted(losses)))
    for heavy_row in heavy_starts:
        word = previous.base.replace_en_with_ne(word, heavy_row)
    return word


def contact_member(n: int, heavy_starts, even_rows,
                   check_legacy_root: bool = False,
                   check_skeleton: bool = True) -> dict:
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    expected = contact_record(n, heavy, rows)
    losses = contact_losses(n, heavy, rows)
    beta = tuple(losses.get(row, 0) for row in range(n))
    partition = fitted_partition_from_beta(n, beta)
    word = word_from_losses(n, beta)
    signature = descent_signature(word)
    require(sum(beta) == expected["area"] and signature == tuple(expected["signature"]) and
            losses_from_word(word) == beta and
            word == contact_word_by_edits(n, heavy, rows),
            (n, heavy, rows, word, signature, expected))
    if check_skeleton:
        skeleton = fast_skeleton(word)
        require(skeleton["actual_gap"] == 6 and skeleton["label"] in CONTACT_LABELS,
                (n, heavy, rows, word, skeleton["label"]))
    if check_legacy_root:
        require(previous.root_filter_partition(n, word) == partition and
                previous.path_from_partition(n, partition) == word,
                (n, heavy, rows, word, partition))
    return {"order": n, "heavy_starts": list(heavy), "even_rows": list(rows),
            "word": word, "area": expected["area"], "zero_rows": expected["zero_rows"],
            "signature": list(signature), "loss_vector": list(beta),
            "strict_partition": list(partition), "legacy_root_checked": check_legacy_root}


def contact_readings(n: int):
    validate_order(n, 4)
    for heavy in itertools.combinations(range(n - 1), 2):
        if heavy[1] - heavy[0] < 2:
            continue
        forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
        allowed = [row for row in range(n - 1) if row not in forbidden]
        for size in range(len(allowed) + 1):
            for rows in itertools.combinations(allowed, size):
                yield heavy, rows


def decode_contact(word: str, check_legacy_root: bool = False):
    n = len(word) // 2
    skeleton = fast_skeleton(word)
    require(skeleton["actual_gap"] == 6 and skeleton["label"] in CONTACT_LABELS,
            (word, skeleton["label"]))
    beta = tuple(skeleton["loss_vector"])
    heavy = tuple(row for row, value in enumerate(beta) if value >= 2)
    rows = even_rows_from_signature(n, descent_signature(word))
    require(len(heavy) == 2 and set(beta) <= {0, 1, 2} and
            all(beta[row] == 2 for row in heavy), (word, beta, heavy))
    contact_parameters(n, heavy, rows)
    require(contact_losses(n, heavy, rows) == {row: value for row, value in enumerate(beta) if value},
            (word, heavy, rows, beta))
    member = contact_member(n, heavy, rows, check_legacy_root, False)
    require(member["word"] == word, (word, heavy, rows))
    return heavy, rows


def contact_candidate_starts(n: int, even_rows, zero: set[int]) -> tuple[int, ...]:
    rows = tuple(even_rows)
    closure = ordinary_closure(n, rows)
    require(closure <= zero, (n, rows, closure - zero))
    row_set = set(rows)
    return tuple(heavy for heavy in range(n - 1)
                 if not {heavy, heavy + 1} & row_set and h_token(n, heavy) <= zero)


def contact_eventual_sharp_maximum(rank: int) -> int:
    require(type(rank) is int and rank >= 7, rank)
    return math.comb(rank, 2)


def contact_fiber_from_key(n: int, area: int, signature,
                           check_legacy_root: bool = False,
                           include_words: bool = True) -> dict:
    """Complete fiber intersected with the four-skeleton contact family."""
    validate_order(n, 4)
    rows = even_rows_from_signature(n, signature)
    rank = len(rows)
    require(area == rank + 6, (n, area, signature))
    zero = zero_rows_from_signature(n, signature)
    closure = ordinary_closure(n, rows)
    candidates = contact_candidate_starts(n, rows, zero)
    internal = tuple(row for row in candidates if h_token(n, row) <= closure)
    external_rows = sorted(zero - closure)
    external_size = len(external_rows)
    require(external_size <= 4, (n, area, signature, external_rows))
    internal_charges = [row - 1 for row in internal]
    require(len(internal) <= rank and
            all(charge in set(rows) for charge in internal_charges) and
            len(internal_charges) == len(set(internal_charges)),
            (n, rows, internal, internal_charges))
    members = []
    for first, second in itertools.combinations(candidates, 2):
        if second - first < 2:
            continue
        try:
            contact_parameters(n, (first, second), rows)
        except VerificationError:
            continue
        expected = contact_record(n, (first, second), rows)
        if set(expected["zero_rows"]) != zero:
            continue
        if include_words:
            member = contact_member(n, (first, second), rows, check_legacy_root, False)
            require(member["area"] == area and tuple(member["signature"]) == tuple(signature),
                    (n, area, signature, member))
        else:
            member = expected
        members.append(member)
    if external_size == 0:
        size_bound = max(1, math.comb(rank, 2))
        if len(candidates) == rank and rank >= 3:
            require(all(h_token(n, row) <= closure for row in candidates) and
                    all(right - left == 3 for left, right in zip(candidates, candidates[1:])) and
                    candidates[-1] == n - 2,
                    (n, rows, candidates, "saturated contact chain"))
            expected_pairs = list(itertools.combinations(candidates, 2))
            actual_pairs = [tuple(member["heavy_starts"]) for member in members]
            require(actual_pairs == expected_pairs,
                    (n, rows, candidates, actual_pairs, expected_pairs))
    else:
        size_bound = previous.external_rank_bound(rank, external_size)
    require(len(members) <= size_bound, (n, area, signature, len(members), size_bound))
    if rank >= 7:
        require(len(members) <= contact_eventual_sharp_maximum(rank),
                (n, rank, len(members)))
    return {"order": n, "area": area, "signature": list(signature),
            "even_rows": list(rows), "rank": rank, "ordinary_closure": sorted(closure),
            "zero_rows": sorted(zero), "external_zero_rows": external_rows,
            "external_size": external_size,
            "class_kind": "internal" if external_size == 0 else f"external_d{external_size}",
            "candidate_starts": list(candidates), "internal_candidates": list(internal),
            "internal_charge_rows": internal_charges,
            "complete_contact_subfamily_fiber_size": len(members),
            "proved_size_bound": size_bound,
            "eventual_sharp_bound": contact_eventual_sharp_maximum(rank) if rank >= 7 else None,
            "heavy_start_pairs": [member["heavy_starts"] for member in members],
            "members": members}


def complete_contact_fiber(n: int, heavy_starts, even_rows,
                           check_legacy_root: bool = False,
                           include_words: bool = True) -> dict:
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    record = contact_record(n, heavy, rows)
    fiber = contact_fiber_from_key(n, record["area"], record["signature"],
                                   check_legacy_root, include_words)
    require(any(member["heavy_starts"] == list(heavy) for member in fiber["members"]),
            (n, heavy, rows, fiber))
    return fiber


def periodic_contact_parameters(rank: int):
    require(type(rank) is int and rank >= 3, rank)
    n = 3 * rank
    rows = tuple(3 * index for index in range(rank))
    candidates = tuple(3 * index + 1 for index in range(rank))
    return n, rows, candidates


def periodic_contact_fiber(rank: int, check_legacy_root: bool = False,
                           include_words: bool = True) -> dict:
    n, rows, candidates = periodic_contact_parameters(rank)
    fiber = complete_contact_fiber(n, (1, 4), rows, check_legacy_root, include_words)
    expected = math.comb(rank, 2)
    require(tuple(fiber["candidate_starts"]) == candidates and
            fiber["external_size"] == 0 and
            fiber["complete_contact_subfamily_fiber_size"] == expected and
            fiber["heavy_start_pairs"] == [list(pair) for pair in itertools.combinations(candidates, 2)],
            (rank, fiber, expected))
    return fiber


def periodic_contact_formula_replay(rank: int) -> dict:
    n, rows, candidates = periodic_contact_parameters(rank)
    closure = ordinary_closure(n, rows)
    for heavy in candidates:
        require(not {heavy, heavy + 1} & set(rows) and h_token(n, heavy) <= closure,
                (rank, heavy))
    expected = math.comb(rank, 2)
    nonadjacent = math.comb(rank - 1, 2)
    adjacent = rank - 1
    require(nonadjacent + adjacent == expected, rank)
    enumerated = rank <= 10
    if enumerated:
        fiber = periodic_contact_fiber(rank, False, False)
        require(fiber["complete_contact_subfamily_fiber_size"] == expected, rank)
    member = contact_member(n, (1, 4), rows, False, rank <= 25)
    return {"rank": rank, "order": n, "area": rank + 6,
            "candidate_start_count": len(candidates),
            "nonadjacent_separated_double_h_pair_count": nonadjacent,
            "adjacent_contact_pair_count": adjacent,
            "complete_contact_subfamily_fiber_size": expected,
            "closed_form": "binomial(rank,2)",
            "enumerated_complete_contact_fiber": enumerated,
            "representative_check_level": ("component_loss_word_inverse_checked" if rank <= 25
                                            else "linear_loss_area_signature_checked"),
            "representative_word_sha256": hashlib.sha256(member["word"].encode()).hexdigest(),
            "representative_signature_sha256": hashlib.sha256(
                json.dumps(member["signature"], separators=(",", ":")).encode()).hexdigest(),
            "eventual_sharp_law_applies": rank >= 7,
            "equals_contact_eventual_sharp_maximum": rank >= 7}


def contact_reading_census(n: int, full_inverse: bool = True) -> dict:
    validate_order(n, 4)
    groups = {}
    label_counts = collections.Counter()
    reading_count = 0
    for heavy, rows in contact_readings(n):
        member = contact_member(n, heavy, rows, n <= CONTACT_STRICT_MAX_ORDER, True)
        label = fast_skeleton(member["word"])["label"]
        label_counts[label] += 1
        record = contact_record(n, heavy, rows)
        key = (record["area"], tuple(record["signature"]))
        groups.setdefault(key, []).append((heavy, rows))
        reading_count += 1
    multiplicity = collections.Counter()
    maximum = 0
    all_inverse = all_bounds = True
    for (area, signature), readings in groups.items():
        size = len(readings)
        multiplicity[size] += 1
        maximum = max(maximum, size)
        if full_inverse:
            fiber = contact_fiber_from_key(n, area, signature, False, False)
            all_inverse &= fiber["heavy_start_pairs"] == [list(row[0]) for row in readings]
            all_bounds &= size <= fiber["proved_size_bound"]
            if len(readings[0][1]) >= 7:
                all_bounds &= size <= contact_eventual_sharp_maximum(len(readings[0][1]))
    require(all_inverse and all_bounds, (n, all_inverse, all_bounds))
    return {"order": n, "reading_count": reading_count,
            "distinct_contact_key_count": len(groups),
            "skeleton_reading_histogram": [[key, label_counts[key]] for key in sorted(label_counts)],
            "maximum_contact_subfamily_fiber_size": maximum,
            "multiplicity_histogram": histogram_rows(multiplicity),
            "full_inverse_checked": full_inverse,
            "all_complete_contact_subfamily_fibers_matched": all_inverse,
            "all_internal_external_and_eventual_bounds_checked": all_bounds,
            "strict_legacy_root_checked_through_order": CONTACT_STRICT_MAX_ORDER}


def actual_gap6_census(n: int) -> dict:
    """Audit every word once, then independently rebuild every gap-six key fiber."""
    validate_order(n)
    path_count = 0
    roundtrip_count = 0
    support_violations = 0
    legacy_mismatches = 0
    groups_by_rows = {}
    skeleton_counts = collections.Counter()
    for word in ballot_words(n):
        path_count += 1
        beta = losses_from_word(word)
        partition = fitted_partition_from_beta(n, beta)
        require(partition is not None, (n, word, beta))
        if word_from_losses(n, beta) == word:
            roundtrip_count += 1
        signature = descent_signature(word)
        rows = even_rows_from_signature(n, signature)
        support_violations += sum(beta[row] == 0 for row in rows)
        if n <= LEGACY_ROOT_CROSSCHECK_MAX_ORDER:
            legacy_mismatches += int(previous.root_filter_partition(n, word) != partition)
        area = sum(beta)
        if area - len(rows) != 6:
            continue
        skeleton = fast_skeleton(word)
        require(skeleton["actual_gap"] == 6 and skeleton["label"] in GAP6_LABELS and
                tuple(skeleton["loss_vector"]) == beta, (n, word, skeleton))
        skeleton_counts[skeleton["label"]] += 1
        key = (area, signature)
        groups_by_rows.setdefault(rows, {}).setdefault(key, []).append(
            (word, skeleton["label"]))
    require(path_count == math.comb(2 * n, n) == roundtrip_count and
            support_violations == 0 and legacy_mismatches == 0,
            (n, path_count, roundtrip_count, support_violations, legacy_mismatches))

    residual_candidate_count = 0
    fitted_candidate_count = 0
    residual_word_count = 0
    matched_key_count = 0
    multiplicity = collections.Counter()
    rank_maximum = collections.defaultdict(int)
    cross_skeleton_keys = 0
    maximum = 0
    for rows, actual_groups in groups_by_rows.items():
        residual_candidate_count += len(residual_vectors(n, 6))
        rebuilt = residual_groups_for_rows(n, 6, rows)
        fitted_candidate_count += rebuilt["fitted_candidate_count"]
        groups = rebuilt["groups"]
        require(set(groups) == set(actual_groups),
                (n, rows, set(groups) ^ set(actual_groups)))
        for key, actual_members in actual_groups.items():
            members = groups[key]
            actual_words = {word for word, _ in actual_members}
            require({member["word"] for member in members} == actual_words,
                    (n, rows, key, actual_words, members))
            labels = {label for _, label in actual_members}
            size = len(actual_members)
            multiplicity[size] += 1
            rank_maximum[len(rows)] = max(rank_maximum[len(rows)], size)
            cross_skeleton_keys += int(len(labels) > 1)
            maximum = max(maximum, size)
            residual_word_count += len(members)
            matched_key_count += 1
    require(residual_word_count == sum(skeleton_counts.values()) and
            matched_key_count == sum(multiplicity.values()),
            (n, residual_word_count, matched_key_count))
    return {"order": n, "actual_path_count": path_count,
            "direct_loss_word_roundtrip_count": roundtrip_count,
            "positive_loss_support_violations": support_violations,
            "legacy_root_crosschecked": n <= LEGACY_ROOT_CROSSCHECK_MAX_ORDER,
            "legacy_root_mismatches": legacy_mismatches,
            "gap_six_path_count": sum(skeleton_counts.values()),
            "gap_six_key_count": matched_key_count,
            "gap_six_skeleton_histogram": [[key, skeleton_counts[key]]
                                            for key in sorted(skeleton_counts)],
            "fiber_multiplicity_histogram": histogram_rows(multiplicity),
            "rank_maximum_multiplicity": [[rank, rank_maximum[rank]]
                                           for rank in sorted(rank_maximum)],
            "maximum_unrestricted_actual_gap_six_fiber_size": maximum,
            "cross_skeleton_key_count": cross_skeleton_keys,
            "residual_even_row_system_count": len(groups_by_rows),
            "residual_candidate_count": residual_candidate_count,
            "fitted_residual_candidate_count": fitted_candidate_count,
            "residual_realized_word_count": residual_word_count,
            "complete_actual_keys_matched_by_residual_inverse": matched_key_count,
            "unexpected_or_missing_actual_members": 0,
            "all_complete_unrestricted_gap_six_fibers_matched": True}


def brute_fixed_gap_fiber(n: int, gap: int, area: int, signature) -> set[str]:
    result = set()
    for word in ballot_words(n):
        if descent_signature(word) != tuple(signature):
            continue
        rows = even_rows_from_signature(n, signature)
        if sum(losses_from_word(word)) == area and area - len(rows) == gap:
            result.add(word)
    return result


def summarize_actual_fiber(fiber: dict, include_words: bool = True) -> dict:
    labels = collections.Counter(member.get("skeleton", "unclassified")
                                 for member in fiber["members"])
    result = {"order": fiber["order"], "gap": fiber["gap"], "area": fiber["area"],
              "rank": fiber["rank"], "signature": fiber["signature"],
              "complete_actual_fixed_gap_fiber_size":
                  fiber["complete_actual_fixed_gap_fiber_size"],
              "skeleton_histogram": [[key, labels[key]] for key in sorted(labels)],
              "residual_candidate_count": fiber["residual_candidate_count"],
              "fitted_candidate_count": fiber["fitted_candidate_count"]}
    if include_words:
        result["words"] = [member["word"] for member in fiber["members"]]
    return result


def general_gap_crosschecks() -> list[dict]:
    gap5 = previous.previous
    gap3 = gap5.previous
    old3 = gap3.complete_h_fiber(8, 1, (0, 4), False)
    new3 = fixed_gap_fiber_from_key(8, 3, old3["area"], old3["signature"], True)
    require({member["word"] for member in new3["members"]} ==
            {member["word"] for member in old3["members"]}, (old3, new3))
    old5 = gap5.complete_gap5_fiber(8, 1, (0, 4, 6), False)
    new5 = fixed_gap_fiber_from_key(8, 5, old5["area"], old5["signature"], True)
    require({member["word"] for member in new5["members"]} ==
            {member["word"] for member in old5["members"]}, (old5, new5))
    cores = previous.cores
    old4 = cores.gap4_member(5, "A_terminal_31", {"prefix_rows": (0,)}, True)
    new4 = fixed_gap_fiber_from_key(5, 4, old4["area"], old4["signature"], True)
    brute4 = brute_fixed_gap_fiber(5, 4, old4["area"], old4["signature"])
    require({member["word"] for member in new4["members"]} == brute4 and
            old4["word"] in brute4, (old4, new4, brute4))
    return [
        {"gap": 3, "order": 8, "area": old3["area"], "signature": old3["signature"],
         "previous_complete_fiber_size": old3["complete_actual_fiber_size"],
         "residual_complete_fiber_size": new3["complete_actual_fixed_gap_fiber_size"],
         "previous_and_residual_words_identical": True},
        {"gap": 4, "order": 5, "area": old4["area"], "signature": old4["signature"],
         "brute_complete_fiber_size": len(brute4),
         "residual_complete_fiber_size": new4["complete_actual_fixed_gap_fiber_size"],
         "brute_and_residual_words_identical": True},
        {"gap": 5, "order": 8, "area": old5["area"], "signature": old5["signature"],
         "previous_complete_fiber_size": old5["complete_actual_fiber_size"],
         "residual_complete_fiber_size": new5["complete_actual_fixed_gap_fiber_size"],
         "previous_and_residual_words_identical": True},
    ]


def selected_examples() -> dict:
    smallest = fixed_gap_fiber_from_key(6, 6, 6, (3, 7, 11), True, True)
    require(smallest["complete_actual_fixed_gap_fiber_size"] == 2 and
            {member["skeleton"] for member in smallest["members"]} ==
            {"N(2,1,2,1)", "N(2,1)+T(2,1)"}, smallest)
    old = previous.complete_double_h_fiber(10, (1, 6), (0, 5), False, False)
    rank_two = fixed_gap_fiber_from_key(10, 6, old["area"], old["signature"], True, True)
    require(rank_two["complete_actual_fixed_gap_fiber_size"] == 4, rank_two)
    periodic = []
    for rank in FINITE_PERIODIC_UNRESTRICTED_RANKS:
        contact = periodic_contact_fiber(rank, False, False)
        full = fixed_gap_fiber_from_key(contact["order"], 6, contact["area"],
                                       contact["signature"], False, True)
        expected = math.comb(rank, 2)
        require(full["complete_actual_fixed_gap_fiber_size"] == expected and
                {member["skeleton"] for member in full["members"]} <= CONTACT_LABELS,
                (rank, full))
        row = summarize_actual_fiber(full, rank == 6)
        row.update({"finite_unrestricted_check_only": True,
                    "arbitrary_rank_unrestricted_uniqueness_claimed": False,
                    "equals_binomial_rank_2": True})
        periodic.append(row)
    return {"smallest_cross_skeleton_actual_fiber": summarize_actual_fiber(smallest),
            "rank_two_unrestricted_four": summarize_actual_fiber(rank_two),
            "finite_periodic_unrestricted_fibers": periodic,
            "general_gap_crosschecks": general_gap_crosschecks()}


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T028", "name": "even-descent positive rows and residual losses",
         "statement": "Every even descent row belongs to the positive-loss run of its primitive component. Hence beta=1_R+gamma with nonnegative gamma and |gamma|=area-|R|=gap."},
        {"id": "B01-T029", "name": "exact residual inverse at every fixed gap",
         "statement": "For fixed n,g and key (a,S), recover R from S, require a=|R|+g, and list exactly the fitted beta=1_R+gamma with |gamma|=g whose constructed word has signature S. There are binomial(n+g-1,g) residual candidates and no ballot-word enumeration or ordinary-row subset guessing."},
        {"id": "B01-T030", "name": "all unrestricted actual gap-six fibers",
         "statement": "The proved core bounds yield exactly ten global gap-six skeletons. Their actual words partition each residual-inverse fiber, so the residual equation classifies every unrestricted actual gap-six information-key fiber at arbitrary order."},
        {"id": "B01-T031", "name": "contact-aware double-H signature and inverse",
         "statement": "Allowing two H heavy blocks in one run unifies N/T(2,1,2,1) with separated double-H. With starts distance at least two and R disjoint from both starts and successors, area=|R|+6, e=|R|, and Z=B(R) union both C_2 tokens; key inversion checks exactly these pairs."},
        {"id": "B01-T032", "name": "contact saturation and sharp binomial-rank law",
         "statement": "On a saturated internal chain, every candidate pair is legal in the contact family: nonadjacent pairs are separated double-H and adjacent pairs are contact cores. The complete contact subfamily fiber has C(r,2) members, and its cross-order maximum for every rank r>=7 is exactly C(r,2)."},
        {"id": "B01-T033", "name": "cross-skeleton completion of adjacent pairs",
         "statement": "The r-1 adjacent pairs omitted by separated double-H are precisely supplied by contact skeletons on the period-three chain, raising its subfamily size from C(r-1,2) to C(r,2). At rank six the unrestricted residual inverse confirms all 15 actual members; arbitrary-rank unrestricted uniqueness is not asserted."},
    ]


def build_analysis() -> dict:
    classification = gap_six_skeleton_classification()
    actual_rows = [actual_gap6_census(n) for n in FULL_CENSUS_ORDERS]
    contact_rows = [contact_reading_census(n, n in CONTACT_FULL_INVERSE_ORDERS)
                    for n in CONTACT_READING_ORDERS]
    sharp_rows = [periodic_contact_formula_replay(rank) for rank in CONTACT_SHARP_RANKS]
    examples = selected_examples()
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "residual fixed-gap inverses and complete gap-six actual fibers",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "arbitrary_fixed_gap_residual_inverse_classified": True,
            "gap_six_unrestricted_actual_fibers_classified": True,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "contact_subfamily_eventual_sharp_law_classified": True,
            "arbitrary_rank_unrestricted_periodic_contact_only": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "gap_six_skeleton_classification": classification,
        "finite_complete_actual_census": actual_rows,
        "finite_contact_reading_census": contact_rows,
        "periodic_contact_formula_replays": sharp_rows,
        "selected_examples": examples,
        "evidence_summary": {
            "full_ballot_orders": list(FULL_CENSUS_ORDERS),
            "full_ballot_path_count": sum(row["actual_path_count"] for row in actual_rows),
            "direct_loss_word_roundtrip_count": sum(row["direct_loss_word_roundtrip_count"]
                                                     for row in actual_rows),
            "positive_loss_support_violations": sum(row["positive_loss_support_violations"]
                                                     for row in actual_rows),
            "legacy_root_crosscheck_orders": list(range(1, LEGACY_ROOT_CROSSCHECK_MAX_ORDER + 1)),
            "legacy_root_crosschecked_path_count": sum(
                row["actual_path_count"] for row in actual_rows
                if row["legacy_root_crosschecked"]),
            "gap_six_path_count": sum(row["gap_six_path_count"] for row in actual_rows),
            "gap_six_key_count": sum(row["gap_six_key_count"] for row in actual_rows),
            "complete_actual_keys_matched_by_residual_inverse": sum(
                row["complete_actual_keys_matched_by_residual_inverse"] for row in actual_rows),
            "unexpected_or_missing_actual_members": sum(
                row["unexpected_or_missing_actual_members"] for row in actual_rows),
            "residual_candidate_count": sum(row["residual_candidate_count"] for row in actual_rows),
            "fitted_residual_candidate_count": sum(row["fitted_residual_candidate_count"]
                                                    for row in actual_rows),
            "cross_skeleton_key_count": sum(row["cross_skeleton_key_count"]
                                             for row in actual_rows),
            "contact_reading_orders": list(CONTACT_READING_ORDERS),
            "contact_reading_count": sum(row["reading_count"] for row in contact_rows),
            "contact_key_count": sum(row["distinct_contact_key_count"] for row in contact_rows),
            "contact_full_inverse_orders": list(CONTACT_FULL_INVERSE_ORDERS),
            "periodic_contact_ranks": list(CONTACT_SHARP_RANKS),
            "finite_periodic_unrestricted_ranks": list(FINITE_PERIODIC_UNRESTRICTED_RANKS),
            "finite_periodic_unrestricted_sizes": [row["complete_actual_fixed_gap_fiber_size"]
                for row in examples["finite_periodic_unrestricted_fibers"]],
            "finite_census_is_not_used_as_the_arbitrary_order_proof": True,
        },
        "scope_boundary": "exact finite residual inverses classify every fixed-gap actual fiber and all unrestricted gap-six fibers; this is not a closed-form multiplicity theory for arbitrary gap. The C(r,2) sharp law is for the four-skeleton contact subfamily. Finite unrestricted periodic keys also have that size at ranks 3,6,7,8, but no arbitrary-rank unrestricted uniqueness, natural area partner, or original-problem solution is claimed",
    }



def main() -> None:
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
