#!/usr/bin/env python3
"""Independent standard-library replay for Branch 01 Round 004.

No project module or repository file is imported or read. Ballot geometry,
strict diagrams, primitive components, canonical cores, separated multi-H
readings, complete double-H subfamily fibers and the periodic quadratic law
are rebuilt locally. Cross-skeleton keys remain distinct from unrestricted
actual fibers. Finite censuses are not the arbitrary-order proof. Normal
and optimized runs emit identical bytes.
"""
import collections
import functools
import itertools
import json
import math
import sys

class VerificationError(ValueError):
    pass

def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)

def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")

def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))

def independent_area(word: str) -> int:
    n = len(word) // 2
    x = y = result = 0
    for step in word:
        if step == "N":
            result += (y if y < n else 2 * n - y) - x
            y += 1
        else:
            x += 1
    return result

def tableau_from_word(word: str):
    return (tuple(i + 1 for i, step in enumerate(word) if step == "N"),
            tuple(i + 1 for i, step in enumerate(word) if step == "E"))

def tableau_descents(rows) -> tuple[int, ...]:
    first, second = (set(row) for row in rows)
    return tuple(i for i in range(1, sum(map(len, rows)))
                 if i in first and i + 1 in second)

def path_record(word: str) -> dict:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    require(set(word) <= {"N", "E"}, word)
    north = east = 0
    for step in word:
        north += step == "N"
        east += step == "E"
        require(north >= east, word)
    require(north == 2 * n - east and north >= east, word)
    descents = tableau_descents(tableau_from_word(word))
    require(descents == tuple(i + 1 for i in range(len(word) - 1)
                              if word[i:i + 2] == "NE"), word)
    return {"word": word, "area": independent_area(word),
            "descent_positions": list(descents)}

def central_closure(prefix: str) -> str:
    height = 0
    for step in prefix:
        height += 1 if step == "N" else -1
        require(height >= 0, prefix)
    closure = prefix + "".join("E" if step == "N" else "N"
                               for step in reversed(prefix))
    height = 0
    for step in closure:
        height += 1 if step == "N" else -1
        require(height >= 0, closure)
    require(height == 0, closure)
    return closure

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

def validate_partition(partition, strict: bool = False) -> tuple[int, ...]:
    result = tuple(partition)
    require(all(type(value) is int and value > 0 for value in result), result)
    if strict:
        require(all(result[i] > result[i + 1] for i in range(len(result) - 1)), result)
    else:
        require(all(result[i] >= result[i + 1] for i in range(len(result) - 1)), result)
    return result

def conjugate_partition(partition) -> tuple[int, ...]:
    gamma = validate_partition(partition)
    return tuple(sum(row > column for row in gamma)
                 for column in range(gamma[0] if gamma else 0))

def strict_upper_partition(gamma) -> tuple[int, ...]:
    gamma = validate_partition(gamma)
    require(conjugate_partition(gamma) == gamma, gamma)
    return validate_partition((row - r for r, row in enumerate(gamma) if row > r),
                              strict=True)

def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    validate_order(n)
    vector = area_vector_type_a(central_closure(word))
    m = len(vector)
    rows = []
    for row in range(m):
        i = m - 1 - row
        require(type(vector[i]) is int and 0 <= vector[i] <= i, vector)
        rows.append(i - vector[i])
    while rows and rows[-1] == 0:
        rows.pop()
    gamma = validate_partition(rows)
    require(conjugate_partition(gamma) == gamma, (word, gamma))
    mu = strict_upper_partition(gamma)
    require(independent_area(word) == n * n - sum(mu), (word, mu))
    return mu

def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    partition = validate_partition(partition, strict=True)
    shifted = frozenset((row, row + offset) for row, part in enumerate(partition)
                        for offset in range(part))
    triangle = frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                         if i < j and i + j <= 2 * n - 1)
    root_filter = frozenset((i, 2 * n - 1 - j) for i, j in shifted)
    require(root_filter <= triangle, (n, partition))
    ideal = triangle - root_filter
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        entries = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in entries), (n, y, entries, capacity))
        new_x = min(entries) if entries else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, partition, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y, (n, partition, "E"))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n, (n, partition, result))
    require(root_filter_partition(n, result) == partition, (n, partition, result))
    require(independent_area(result) == n * n - sum(partition), (n, partition, result))
    return result

def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))

def maximal_runs(rows) -> list[tuple[int, int]]:
    rows = tuple(rows)
    require(list(rows) == sorted(set(rows)) and
            all(type(row) is int and row >= 0 for row in rows), rows)
    result = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result

def corner_word(n: int, support: tuple[int, ...]) -> str:
    validate_order(n)
    require(type(support) is tuple and support and
            list(support) == sorted(set(support)) and
            all(type(row) is int and 0 <= row < n for row in support), support)
    pieces = []
    position = 0
    for number, (start, length) in enumerate(maximal_runs(support)):
        gap = start - position if number == 0 else start - position - 1
        require(gap >= 0, (n, support, start, position, gap))
        pieces.append("NE" * gap)
        terminal = start + length == n
        pieces.append("NN" + "EN" * (length - 1) + ("" if terminal else "EE"))
        position = start + length
    pieces.append("NE" * max(0, n - 1 - position))
    result = "".join(pieces)
    require(len(result) == 2 * n, (n, support, result))
    return result

def replace_en_with_ne(word: str, heavy_row: int) -> str:
    position = 2 * heavy_row + 2
    require(type(heavy_row) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN", (heavy_row, word, position))
    return word[:position] + "NE" + word[position + 2:]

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

def even_descents(word: str) -> tuple[int, ...]:
    return tuple(i + 1 for i in range(len(word) - 1)
                 if word[i:i + 2] == "NE" and (i + 1) % 2 == 0)

def ordinary_component_word(m: int, terminal: bool) -> str:
    require(type(m) is int and m >= 1 and type(terminal) is bool, (m, terminal))
    return "NN" + "EN" * (m - 1) + ("" if terminal else "EE")

def component_decomposition(word: str, check_strict_support: bool = False) -> dict:
    actual = path_record(word)
    n = len(word) // 2
    x = y = 0
    contributions = []
    for step in word:
        if step == "N":
            contributions.append(min(y, 2 * n - y) - x)
            y += 1
        else:
            contributions.append(0)
            x += 1
    records = []
    neutral = 0
    position = 0
    while position < len(word):
        if word[position:position + 2] == "NE":
            neutral += 1
            position += 2
            continue
        start = position
        height = 0
        while position < len(word):
            height += 1 if word[position] == "N" else -1
            position += 1
            if height == 0:
                break
        terminal = height > 0
        require(not terminal or position == len(word), (word, start, position, height))
        component = word[start:position]
        m = (position - start) // 2 - (0 if terminal else 1)
        require(m >= 1 and component.startswith("NN"), (word, start, component, m))
        north = component.count("N")
        east = component.count("E")
        if terminal:
            require(north + east == 2 * m and east <= m - 1, (word, component, m))
        else:
            require(north == east == m + 1, (word, component, m))
        descents = tuple(i + 1 for i in range(len(component) - 1)
                         if component[i:i + 2] == "NE")
        even = sum(position % 2 == 0 for position in descents)
        ordinary = component == ordinary_component_word(m, terminal)
        area = sum(contributions[start:position])
        require(area >= m and (area == m) == ordinary, (word, component, area, m))
        require(ordinary or even <= m - 2, (word, component, even, m))
        if ordinary:
            require(even == m - int(terminal), (word, component, even, m))
        records.append({"start": start, "stop": position, "word": component,
                        "terminal": terminal, "m": m, "north": north, "east": east,
                        "even_descents": even, "ordinary": ordinary, "area": area})
    require(sum(row["even_descents"] for row in records) == len(even_descents(word)),
            (word, records))
    require(sum(row["area"] for row in records) == actual["area"], (word, records))
    result = {"neutral_factors": neutral, "components": records,
              "area": actual["area"], "even_descent_count": len(even_descents(word))}
    if check_strict_support:
        partition = root_filter_partition(n, word)
        require(path_from_partition(n, partition) == word, (n, word, partition))
        beta = tuple(staircase(n)[row] - (partition[row] if row < len(partition) else 0)
                     for row in range(n))
        runs = maximal_runs(tuple(row for row, loss in enumerate(beta) if loss))
        require(len(runs) == len(records), (word, beta, runs, records))
        for (start, length), record in zip(runs, records):
            require(record["start"] == 2 * start and record["m"] == length and
                    record["terminal"] == (start + length == n) and
                    record["area"] == sum(beta[start:start + length]),
                    (word, beta, start, length, record))
        result["loss_vector"] = beta
        result["strict_partition"] = partition
    return result


def partition_from_losses(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    validate_order(n, 2)
    require(all(type(row) is int and 0 <= row < n and
                type(loss) is int and loss >= 0 for row, loss in losses.items()),
            (n, losses))
    beta = tuple(losses.get(row, 0) for row in range(n))
    partition = [value - beta[row] for row, value in enumerate(staircase(n))]
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition) and
            all(partition[i] > partition[i + 1]
                for i in range(len(partition) - 1)), (n, losses, partition))
    require(sum(partition) == n * n - sum(beta), (n, losses, partition))
    return tuple(partition)


import hashlib


class _IndependentBase:
    component_decomposition = staticmethod(component_decomposition)
    maximal_runs = staticmethod(maximal_runs)
    corner_word = staticmethod(corner_word)
    replace_en_with_ne = staticmethod(replace_en_with_ne)


base = _IndependentBase()


def positive_loss_runs(losses) -> list[tuple[int, tuple[int, ...], bool]]:
    beta = tuple(losses)
    require(beta and all(type(value) is int and value >= 0 for value in beta), beta)
    rows = tuple(row for row, value in enumerate(beta) if value)
    result = []
    for start, length in maximal_runs(rows):
        run = beta[start:start + length]
        require(all(value > 0 for value in run), (beta, start, run))
        result.append((start, run, start + length == len(beta)))
    return result


def reduce_run(run, terminal: bool) -> tuple[int, ...]:
    run = tuple(run)
    require(run and all(type(value) is int and value > 0 for value in run), run)
    require(type(terminal) is bool, terminal)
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
    require(trailing >= 1, (run, terminal, "heavy row without a successor"))
    out.extend([1] * (min(trailing, 2) if terminal else 1))
    return tuple(out)


def validate_canonical_core(core, terminal: bool) -> tuple[int, ...]:
    core = tuple(core)
    require(core and all(type(value) is int and value > 0 for value in core), core)
    require(type(terminal) is bool, terminal)
    if core == (1,):
        return core
    heavy = [row for row, value in enumerate(core) if value >= 2]
    require(heavy and heavy[0] == 0, (core, "leading ordinary row"))
    for left, right in zip(heavy, heavy[1:]):
        require(right in (left + 1, left + 2) and
                (right == left + 1 or core[left + 1] == 1),
                (core, "uncompressed internal ordinary block"))
    trailing = len(core) - heavy[-1] - 1
    require(trailing >= 1 and all(value == 1 for value in core[heavy[-1] + 1:]),
            (core, "missing or nonordinary tail"))
    require((not terminal and trailing == 1) or
            (terminal and trailing in (1, 2)), (core, terminal, "noncanonical tail"))
    require(reduce_run(core, terminal) == core, (core, terminal))
    return core


@functools.lru_cache(None)
def core_component(core, terminal: bool) -> dict:
    core = validate_canonical_core(core, terminal)
    n = len(core) + int(not terminal)
    require(n >= 2, (core, terminal))
    losses = {row: value for row, value in enumerate(core) if value}
    partition = partition_from_losses(n, losses)
    word = path_from_partition(n, partition)
    decomposition = component_decomposition(word, True)
    require(len(decomposition["components"]) == 1 and
            decomposition["components"][0]["terminal"] == terminal and
            tuple(decomposition["loss_vector"][:len(core)]) == core and
            all(value == 0 for value in decomposition["loss_vector"][len(core):]),
            (core, terminal, word, decomposition))
    actual = path_record(word)
    gap = actual["area"] - decomposition["even_descent_count"]
    return {"losses": list(core), "terminal": terminal, "order": n, "word": word,
            "strict_partition": list(partition), "area": actual["area"],
            "even_descents": decomposition["even_descent_count"], "gap": gap,
            "heavy_count": sum(value >= 2 for value in core),
            "extra_loss": sum(value - 1 for value in core)}


def gap_skeleton(word: str) -> dict:
    decomposition = component_decomposition(word, True)
    beta = tuple(decomposition["loss_vector"])
    actual = path_record(word)
    gap = actual["area"] - decomposition["even_descent_count"]
    core_records = []
    free = 0
    tau = 0
    for start, run, terminal in positive_loss_runs(beta):
        core = reduce_run(run, terminal)
        free += len(run) - len(core)
        if core == (1,):
            if terminal:
                tau = 1
            else:
                free += 1
            continue
        record = core_component(core, terminal)
        require(record["gap"] >= 3, (word, start, run, record))
        core_records.append(record)
    core_area = sum(row["area"] for row in core_records) + tau
    core_gap = sum(row["gap"] for row in core_records) + tau
    require(actual["area"] == core_area + free and gap == core_gap,
            (word, beta, actual, gap, core_area, free))
    require(len(core_records) <= gap // 3 and
            all(not row["terminal"] or row is core_records[-1] for row in core_records) and
            (not tau or all(not row["terminal"] for row in core_records)),
            (word, core_records, tau))
    return {"nonordinary_cores": core_records, "ordinary_terminal_tau": tau,
            "free_ordinary_rows": free, "core_area": core_area, "core_gap": core_gap,
            "actual_area": actual["area"], "actual_gap": gap,
            "nonordinary_count_r": len(core_records), "loss_vector": list(beta)}


def skeleton_signature(skeleton: dict) -> tuple:
    return (tuple((tuple(row["losses"]), row["terminal"])
                  for row in skeleton["nonordinary_cores"]),
            skeleton["ordinary_terminal_tau"])


class _IndependentCores:
    gap_skeleton = staticmethod(gap_skeleton)
    skeleton_signature = staticmethod(skeleton_signature)


cores = _IndependentCores()
BRANCH = "01"
ROUND = 4
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = "eee958eed7ef3f7eaac50a209b41e2283861bed5"
PREVIOUS_ROUND_COMMIT = "098571cec1a0739779bd38f0d22941284e5ff485"
FULL_CENSUS_ORDERS = tuple(range(1, 11))
READING_CENSUS_ORDERS = tuple(range(5, 17))
FULL_INVERSE_READING_ORDERS = tuple(range(5, 15))
SHARP_RANKS = (3, 4, 5, 6, 7, 8, 9, 10, 25, 100, 1000)
def validate_even_rows(n: int, even_rows) -> tuple[int, ...]:
    validate_order(n, 2)
    rows = tuple(even_rows)
    require(list(rows) == sorted(set(rows)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in rows), rows)
    return rows


def ordinary_closure(n: int, even_rows) -> set[int]:
    rows = validate_even_rows(n, even_rows)
    return set(rows) | {row + 1 for row in rows if row + 1 < n}


def h_token(n: int, heavy: int) -> set[int]:
    validate_order(n, 2)
    require(type(heavy) is int and 0 <= heavy <= n - 2, (n, heavy))
    return {heavy} | ({heavy + 2} if heavy + 2 < n else set())


def signature_from_zero_even(n: int, zero: set[int], even_rows) -> tuple[int, ...]:
    rows = validate_even_rows(n, even_rows)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    even = {2 * row + 2 for row in rows}
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(even | odd))


def multi_h_parameters(n: int, heavy_starts, even_rows) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Separated H-cores: adjacent positive-loss runs need a zero-loss separator."""
    heavy = tuple(heavy_starts)
    rows = validate_even_rows(n, even_rows)
    require(heavy and list(heavy) == sorted(set(heavy)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in heavy), heavy)
    require(n >= 3 * len(heavy) - 1, (n, heavy, "too many H-cores"))
    require(all(right - left >= 3 for left, right in zip(heavy, heavy[1:])),
            (n, heavy, "H-cores in one loss run"))
    row_set = set(rows)
    forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
    require(not row_set & forbidden, (n, heavy, rows, "core-adjacent even row"))
    for left, right in zip(heavy, heavy[1:]):
        require(any(row not in row_set for row in range(left + 2, right)),
                (n, heavy, rows, "missing zero-loss run separator"))
    return heavy, rows


def multi_h_losses(n: int, heavy_starts, even_rows) -> dict[int, int]:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    losses = {row: 1 for row in rows}
    for heavy_row in heavy:
        losses.update({heavy_row: 2, heavy_row + 1: 1})
    return losses


def multi_h_record(n: int, heavy_starts, even_rows) -> dict:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    closure = ordinary_closure(n, rows)
    tokens = [h_token(n, heavy_row) for heavy_row in heavy]
    zero = closure | set().union(*tokens)
    signature = signature_from_zero_even(n, zero, rows)
    return {"order": n, "core_count": len(heavy), "heavy_starts": list(heavy),
            "even_rows": list(rows), "ordinary_closure": sorted(closure),
            "core_tokens": [sorted(token) for token in tokens],
            "zero_rows": sorted(zero), "area": len(rows) + 3 * len(heavy),
            "even_descent_count": len(rows), "gap": 3 * len(heavy),
            "signature": list(signature)}


def multi_h_word(n: int, heavy_starts, even_rows) -> str:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    losses = multi_h_losses(n, heavy, rows)
    partition_from_losses(n, losses)
    word = base.corner_word(n, tuple(sorted(losses)))
    for heavy_row in heavy:
        word = base.replace_en_with_ne(word, heavy_row)
    return word


def multi_h_member(n: int, heavy_starts, even_rows,
                   check_inverse: bool = False) -> dict:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    expected = multi_h_record(n, heavy, rows)
    losses = multi_h_losses(n, heavy, rows)
    partition = partition_from_losses(n, losses)
    word = multi_h_word(n, heavy, rows)
    actual = path_record(word)
    decomposition = base.component_decomposition(word, True)
    require(actual["area"] == expected["area"] and
            tuple(actual["descent_positions"]) == tuple(expected["signature"]) and
            actual["area"] - decomposition["even_descent_count"] == 3 * len(heavy),
            (n, heavy, rows, word, actual, expected, decomposition))
    if check_inverse:
        require(tuple(decomposition["loss_vector"]) ==
                tuple(losses.get(row, 0) for row in range(n)) and
                root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word,
                (n, heavy, rows, word, "local edits versus generic inverse"))
    return {"order": n, "core_count": len(heavy), "heavy_starts": list(heavy),
            "even_rows": list(rows), "word": word, "area": actual["area"],
            "zero_rows": expected["zero_rows"], "signature": list(actual["descent_positions"]),
            "loss_vector": [losses.get(row, 0) for row in range(n)],
            "strict_partition": list(partition), "strict_inverse_checked": check_inverse}


def multi_h_readings(n: int, core_count: int):
    validate_order(n, 2)
    require(type(core_count) is int and core_count >= 1, core_count)
    if n < 3 * core_count - 1:
        return
    for heavy in itertools.combinations(range(n - 1), core_count):
        if any(right - left < 3 for left, right in zip(heavy, heavy[1:])):
            continue
        forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
        allowed = [row for row in range(n - 1) if row not in forbidden]
        for size in range(len(allowed) + 1):
            for rows in itertools.combinations(allowed, size):
                row_set = set(rows)
                if all(any(row not in row_set for row in range(left + 2, right))
                       for left, right in zip(heavy, heavy[1:])):
                    yield heavy, rows


def multi_h_reading_from_losses(n: int, losses, core_count: int):
    beta = tuple(losses)
    require(len(beta) == n and all(type(value) is int and value >= 0 for value in beta),
            (n, beta))
    heavy = tuple(row for row, value in enumerate(beta) if value >= 2)
    require(len(heavy) == core_count and set(beta) <= {0, 1, 2} and
            all(beta[row] == 2 for row in heavy), (n, beta, core_count))
    require(all(row + 1 < n and beta[row + 1] == 1 for row in heavy), (n, beta))
    mandatory = {row + 1 for row in heavy}
    rows = tuple(row for row, value in enumerate(beta)
                 if value == 1 and row not in mandatory)
    require(n - 1 not in rows, (n, beta, "ordinary terminal run"))
    multi_h_parameters(n, heavy, rows)
    expected = multi_h_losses(n, heavy, rows)
    require(all(beta[row] == expected.get(row, 0) for row in range(n)), (n, beta, expected))
    return heavy, rows


def multi_h_reading_from_skeleton(n: int, skeleton: dict, core_count: int):
    records = skeleton["nonordinary_cores"]
    require(skeleton["actual_gap"] == 3 * core_count and
            skeleton["ordinary_terminal_tau"] == 0 and len(records) == core_count and
            all(row["losses"] == [2, 1] for row in records) and
            all(not row["terminal"] for row in records[:-1]),
            (n, core_count, skeleton))
    return multi_h_reading_from_losses(n, skeleton["loss_vector"], core_count)


def decode_multi_h(word: str, core_count: int, check_inverse: bool = False):
    n = len(word) // 2
    skeleton = cores.gap_skeleton(word)
    heavy, rows = multi_h_reading_from_skeleton(n, skeleton, core_count)
    require(multi_h_word(n, heavy, rows) == word, (word, heavy, rows))
    if check_inverse:
        partition = root_filter_partition(n, word)
        require(path_from_partition(n, partition) == word, (word, partition))
    return heavy, rows


def decode_double_h(word: str, check_inverse: bool = False):
    return decode_multi_h(word, 2, check_inverse)


def zero_rows_from_signature(n: int, signature) -> set[int]:
    signature = tuple(signature)
    require(list(signature) == sorted(set(signature)) and
            all(type(position) is int and 1 <= position <= 2 * n - 1
                for position in signature), (n, signature))
    return {row for row in range(n) if 2 * row + 1 not in signature}


def even_rows_from_signature(n: int, signature) -> tuple[int, ...]:
    signature = tuple(signature)
    rows = tuple(position // 2 - 1 for position in signature if position % 2 == 0)
    return validate_even_rows(n, rows)


def double_h_candidate_starts(n: int, even_rows, zero: set[int]) -> tuple[int, ...]:
    rows = validate_even_rows(n, even_rows)
    closure = ordinary_closure(n, rows)
    require(closure <= zero, (n, rows, sorted(closure - zero), "closure not in zero rows"))
    row_set = set(rows)
    result = []
    for heavy in range(n - 1):
        if {heavy, heavy + 1} & row_set:
            continue
        if h_token(n, heavy) <= zero:
            result.append(heavy)
    return tuple(result)


def internal_rank_bound(rank: int) -> int:
    require(type(rank) is int and rank >= 0, rank)
    return max(1, (rank - 1) * (rank - 2) // 2)


def external_rank_bound(rank: int, external_size: int) -> int:
    require(type(rank) is int and rank >= 0 and
            type(external_size) is int and 1 <= external_size <= 4,
            (rank, external_size))
    return {1: 2 * rank + 1, 2: rank + 6, 3: 9, 4: 3}[external_size]


def eventual_sharp_maximum(rank: int) -> int:
    require(type(rank) is int and rank >= 7, rank)
    return (rank - 1) * (rank - 2) // 2


def double_h_fiber_from_key(n: int, area: int, signature,
                            check_inverse: bool = False,
                            include_words: bool = True) -> dict:
    """Invert K^{-1}(area,signature) intersected with the actual double-H subfamily."""
    validate_order(n, 5)
    require(type(area) is int and area >= 6, (n, area))
    signature = tuple(signature)
    rows = even_rows_from_signature(n, signature)
    rank = len(rows)
    require(area == rank + 6, (n, area, signature, rows))
    zero = zero_rows_from_signature(n, signature)
    closure = ordinary_closure(n, rows)
    candidates = double_h_candidate_starts(n, rows, zero)
    internal = tuple(row for row in candidates if h_token(n, row) <= closure)
    external = tuple(row for row in candidates if row not in internal)
    external_rows = sorted(zero - closure)
    external_size = len(external_rows)
    require(external_size <= 4, (n, area, signature, external_rows))
    row_set = set(rows)
    internal_charges = [row - 1 for row in internal]
    require(len(internal) <= rank and all(charge in row_set for charge in internal_charges)
            and len(internal_charges) == len(set(internal_charges)),
            (n, rows, internal, internal_charges))
    require(len(external) <= 2 * external_size,
            (n, rows, external, external_rows))

    members = []
    for first, second in itertools.combinations(candidates, 2):
        try:
            multi_h_parameters(n, (first, second), rows)
        except VerificationError:
            continue
        expected = multi_h_record(n, (first, second), rows)
        if set(expected["zero_rows"]) != zero:
            continue
        if include_words:
            member = multi_h_member(n, (first, second), rows, check_inverse)
            require(member["area"] == area and tuple(member["signature"]) == signature,
                    (n, area, signature, member))
        else:
            member = expected
        members.append(member)

    class_kind = "internal" if external_size == 0 else f"external_d{external_size}"
    if external_size == 0:
        size_bound = internal_rank_bound(rank)
        if members:
            require(rank >= 3, (n, rows, candidates, members))
        if len(candidates) == rank and rank >= 3:
            require(all(h_token(n, row) <= closure for row in candidates) and
                    all(right - left == 3 for left, right in zip(candidates, candidates[1:]))
                    and candidates[-1] == n - 2,
                    (n, rows, candidates, "saturated internal charging must be a period-three chain"))
            expected_pairs = [(left, right) for left, right in
                              itertools.combinations(candidates, 2) if right - left > 3]
            actual_pairs = [tuple(row["heavy_starts"]) for row in members]
            require(actual_pairs == expected_pairs,
                    (n, rows, candidates, actual_pairs, expected_pairs))
    else:
        size_bound = external_rank_bound(rank, external_size)
    require(len(members) <= size_bound, (n, area, signature, len(members), size_bound))
    if rank >= 7:
        require(len(members) <= eventual_sharp_maximum(rank),
                (n, area, signature, len(members), rank))
    return {"order": n, "area": area, "signature": list(signature),
            "even_rows": list(rows), "rank": rank, "ordinary_closure": sorted(closure),
            "zero_rows": sorted(zero), "external_zero_rows": external_rows,
            "external_size": external_size, "class_kind": class_kind,
            "candidate_starts": list(candidates), "internal_candidates": list(internal),
            "external_candidates": list(external), "internal_charge_rows": internal_charges,
            "complete_double_h_subfamily_fiber_size": len(members),
            "proved_size_bound": size_bound,
            "eventual_sharp_bound": eventual_sharp_maximum(rank) if rank >= 7 else None,
            "heavy_start_pairs": [row["heavy_starts"] for row in members],
            "members": members}


def complete_double_h_fiber(n: int, heavy_starts, even_rows,
                            check_inverse: bool = False,
                            include_words: bool = True) -> dict:
    heavy, rows = multi_h_parameters(n, heavy_starts, even_rows)
    require(len(heavy) == 2, (n, heavy))
    record = multi_h_record(n, heavy, rows)
    fiber = double_h_fiber_from_key(n, record["area"], record["signature"],
                                    check_inverse, include_words)
    require(any(row["heavy_starts"] == list(heavy) for row in fiber["members"]),
            (n, heavy, rows, fiber))
    return fiber


def periodic_internal_parameters(rank: int):
    require(type(rank) is int and rank >= 3, rank)
    n = 3 * rank
    rows = tuple(3 * index for index in range(rank))
    candidates = tuple(3 * index + 1 for index in range(rank))
    return n, rows, candidates


def periodic_internal_fiber(rank: int, check_inverse: bool = False,
                            include_words: bool = True) -> dict:
    n, rows, candidates = periodic_internal_parameters(rank)
    fiber = complete_double_h_fiber(n, (1, 7), rows, check_inverse, include_words)
    expected = (rank - 1) * (rank - 2) // 2
    require(tuple(fiber["candidate_starts"]) == candidates and
            fiber["external_size"] == 0 and
            fiber["complete_double_h_subfamily_fiber_size"] == expected,
            (rank, fiber, expected))
    return fiber


def periodic_formula_replay(rank: int) -> dict:
    """Replay the proved period-three formula without enumerating huge fibers."""
    n, rows, candidates = periodic_internal_parameters(rank)
    closure = ordinary_closure(n, rows)
    for index, heavy in enumerate(candidates):
        require(not {heavy, heavy + 1} & set(rows) and h_token(n, heavy) <= closure,
                (rank, index, heavy))
    expected = (rank - 1) * (rank - 2) // 2
    adjacent = rank - 1
    require(math.comb(rank, 2) - adjacent == expected, rank)
    if rank <= 25:
        member = multi_h_member(n, (1, 7), rows, False)
        word = member["word"]
        signature = member["signature"]
        high_order_check = "component_and_loss_checked"
    else:
        # Linear high-order replay: do not build the quadratic root-filter triangle.
        expected_record = multi_h_record(n, (1, 7), rows)
        losses = multi_h_losses(n, (1, 7), rows)
        partition_from_losses(n, losses)
        word = multi_h_word(n, (1, 7), rows)
        actual = path_record(word)
        even = sum(position % 2 == 0 for position in actual["descent_positions"])
        require(actual["area"] == expected_record["area"] and
                tuple(actual["descent_positions"]) == tuple(expected_record["signature"]) and
                actual["area"] - even == 6, (rank, actual, expected_record))
        signature = actual["descent_positions"]
        high_order_check = "linear_area_signature_loss_checked"
    enumerated = rank <= 10
    if enumerated:
        fiber = periodic_internal_fiber(rank, False, False)
        require(fiber["complete_double_h_subfamily_fiber_size"] == expected, rank)
    return {"rank": rank, "order": n, "area": rank + 6,
            "candidate_start_count": len(candidates), "adjacent_pair_count": adjacent,
            "complete_double_h_subfamily_fiber_size": expected,
            "closed_form": "binomial(rank-1,2)",
            "enumerated_complete_fiber": enumerated,
            "representative_check_level": high_order_check,
            "representative_word_sha256": hashlib.sha256(word.encode()).hexdigest(),
            "representative_signature_sha256": hashlib.sha256(
                json.dumps(signature, separators=(",", ":")).encode()).hexdigest(),
            "eventual_sharp_law_applies": rank >= 7,
            "equals_eventual_sharp_maximum": rank >= 7}


def histogram_rows(counter) -> list[list[int]]:
    return [[int(key), int(counter[key])] for key in sorted(counter)]


def double_h_reading_census(n: int, full_inverse: bool = True) -> dict:
    validate_order(n, 5)
    groups = {}
    reading_count = 0
    for heavy, rows in multi_h_readings(n, 2):
        record = multi_h_record(n, heavy, rows)
        key = (record["area"], tuple(record["signature"]))
        if key not in groups:
            groups[key] = [rows, []]
        groups[key][1].append(tuple(heavy))
        reading_count += 1
    multiplicity = collections.Counter()
    class_counter = collections.Counter()
    rank_data = {}
    maximum = 0
    all_inverse = True
    all_bounds = True
    for (area, signature), (rows, heavy_pairs) in groups.items():
        rank = len(rows)
        size = len(heavy_pairs)
        multiplicity[size] += 1
        maximum = max(maximum, size)
        if full_inverse:
            fiber = double_h_fiber_from_key(n, area, signature, False, False)
            all_inverse &= [tuple(row) for row in fiber["heavy_start_pairs"]] == heavy_pairs
            class_kind = fiber["class_kind"]
            external_size = fiber["external_size"]
            all_bounds &= size <= fiber["proved_size_bound"]
            if rank >= 7:
                all_bounds &= size <= eventual_sharp_maximum(rank)
        else:
            zero = zero_rows_from_signature(n, signature)
            closure = ordinary_closure(n, rows)
            external_size = len(zero - closure)
            class_kind = "internal" if external_size == 0 else f"external_d{external_size}"
            bound = internal_rank_bound(rank) if external_size == 0 else external_rank_bound(rank, external_size)
            all_bounds &= size <= bound
            if rank >= 7:
                all_bounds &= size <= eventual_sharp_maximum(rank)
        class_counter[class_kind] += 1
        if rank not in rank_data:
            rank_data[rank] = {"multiplicity": collections.Counter(),
                               "classes": collections.Counter(), "maximum": 0}
        rank_data[rank]["multiplicity"][size] += 1
        rank_data[rank]["classes"][class_kind] += 1
        rank_data[rank]["maximum"] = max(rank_data[rank]["maximum"], size)
    rank_rows = []
    for rank in sorted(rank_data):
        row = rank_data[rank]
        rank_rows.append({"rank": rank, "distinct_key_count": sum(row["multiplicity"].values()),
                          "maximum_fiber_size": row["maximum"],
                          "multiplicity_histogram": histogram_rows(row["multiplicity"]),
                          "class_histogram": [[key, row["classes"][key]] for key in sorted(row["classes"])]})
    require(all_inverse and all_bounds, (n, all_inverse, all_bounds))
    return {"order": n, "reading_count": reading_count, "distinct_double_h_key_count": len(groups),
            "maximum_double_h_subfamily_fiber_size": maximum,
            "multiplicity_histogram": histogram_rows(multiplicity),
            "class_histogram": [[key, class_counter[key]] for key in sorted(class_counter)],
            "rank_rows": rank_rows, "full_inverse_checked": full_inverse,
            "all_complete_double_h_subfamily_fibers_matched": all_inverse,
            "all_internal_external_and_eventual_bounds_checked": all_bounds}


def skeleton_label(signature) -> str:
    cores_part, tau = signature
    pieces = []
    for core, terminal in cores_part:
        pieces.append(("T" if terminal else "N") + "(" + ",".join(map(str, core)) + ")")
    return "+".join(pieces) + ("+tau" if tau else "")


def actual_gap6_census(n: int) -> dict:
    """Census all actual gap-six words and isolate double-H/cross-skeleton keys."""
    validate_order(n)
    actual_path_count = 0
    skeleton_counts = collections.Counter()
    all_groups = {}
    double_groups = {}
    double_words = set()
    for word in ballot_words(n):
        actual_path_count += 1
        actual = path_record(word)
        even = sum(position % 2 == 0 for position in actual["descent_positions"])
        if actual["area"] - even != 6:
            continue
        skeleton = cores.gap_skeleton(word)
        require(skeleton["actual_gap"] == 6, (n, word, skeleton))
        signature = cores.skeleton_signature(skeleton)
        label = skeleton_label(signature)
        skeleton_counts[label] += 1
        key = (actual["area"], tuple(actual["descent_positions"]))
        all_groups.setdefault(key, []).append((word, label))
        is_double = (len(skeleton["nonordinary_cores"]) == 2 and
                     all(row["losses"] == [2, 1] for row in skeleton["nonordinary_cores"]) and
                     skeleton["ordinary_terminal_tau"] == 0)
        if is_double:
            heavy, rows = multi_h_reading_from_skeleton(n, skeleton, 2)
            require(multi_h_word(n, heavy, rows) == word, (n, word, heavy, rows))
            if n <= 5:
                partition = root_filter_partition(n, word)
                require(path_from_partition(n, partition) == word, (n, word))
            require(word not in double_words, (n, word, "duplicate double-H reading"))
            double_words.add(word)
            double_groups.setdefault(key, {})[(heavy, rows)] = word
    model_readings = set(multi_h_readings(n, 2)) if n >= 5 else set()
    decoded_readings = set().union(*(set(group) for group in double_groups.values())) \
        if double_groups else set()
    require(decoded_readings == model_readings,
            (n, len(decoded_readings), len(model_readings), "double-H reading coverage"))

    cross_rows = []
    missing = 0
    maximum_double = 0
    for (area, signature), readings in double_groups.items():
        fiber = double_h_fiber_from_key(n, area, signature, n <= 5, True)
        expected_words = set(readings.values())
        actual_words = {member["word"] for member in fiber["members"]}
        missing += len(expected_words ^ actual_words)
        maximum_double = max(maximum_double, len(actual_words))
        rows = all_groups[(area, signature)]
        other = [(word, label) for word, label in rows if label not in
                 {"N(2,1)+N(2,1)", "N(2,1)+T(2,1)"}]
        if other:
            cross_rows.append({"area": area, "signature": list(signature),
                               "double_h_word_count": len(actual_words),
                               "other_skeleton_word_count": len(other),
                               "unrestricted_actual_fiber_size": len(rows),
                               "other_skeleton_labels": sorted({label for _, label in other}),
                               "other_words": [word for word, _ in other] if n <= 6 else []})
    cross_rows.sort(key=lambda row: (row["area"], row["signature"]))
    cross_other_labels = collections.Counter()
    for row in cross_rows:
        for label in row["other_skeleton_labels"]:
            cross_other_labels[label] += 1
    maximum_actual = max((len(rows) for rows in all_groups.values()), default=0)
    require(missing == 0, (n, missing))
    return {"order": n, "actual_path_count": actual_path_count,
            "gap_six_path_count": sum(skeleton_counts.values()),
            "gap_six_skeleton_histogram": [[key, skeleton_counts[key]] for key in sorted(skeleton_counts)],
            "double_h_path_count": len(double_words),
            "double_h_key_count": len(double_groups),
            "maximum_double_h_subfamily_fiber_size": maximum_double,
            "maximum_unrestricted_actual_gap_six_fiber_size": maximum_actual,
            "unexpected_or_missing_double_h_words": missing,
            "all_double_h_readings_decoded_and_inverted": True,
            "cross_skeleton_key_count": len(cross_rows),
            "cross_skeleton_other_label_key_histogram": [
                [key, cross_other_labels[key]] for key in sorted(cross_other_labels)],
            "cross_skeleton_keys": cross_rows}


def multi_h_strict_replay(max_order: int = 10, max_cores: int = 3) -> list[dict]:
    rows = []
    for core_count in range(1, max_cores + 1):
        for n in range(2, max_order + 1):
            count = 0
            for heavy, even_rows in multi_h_readings(n, core_count):
                member = multi_h_member(n, heavy, even_rows, True)
                heavy_back, rows_back = decode_multi_h(member["word"], core_count, True)
                require((heavy_back, rows_back) == (heavy, even_rows),
                        (n, core_count, heavy, even_rows, heavy_back, rows_back))
                count += 1
            if count:
                rows.append({"order": n, "core_count": core_count,
                             "strict_inverse_checked_reading_count": count})
    return rows


def unrestricted_actual_gap6_fiber(n: int, area: int, signature) -> set[str]:
    signature = tuple(signature)
    result = set()
    for word in ballot_words(n):
        actual = path_record(word)
        even = sum(position % 2 == 0 for position in actual["descent_positions"])
        if actual["area"] - even == 6 and actual["area"] == area and \
                tuple(actual["descent_positions"]) == signature:
            result.add(word)
    return result


def summarize_fiber(fiber: dict, words: bool = True) -> dict:
    result = {"order": fiber["order"], "area": fiber["area"],
              "rank": fiber["rank"], "class_kind": fiber["class_kind"],
              "external_zero_rows": fiber["external_zero_rows"],
              "even_rows": fiber["even_rows"],
              "candidate_starts": fiber["candidate_starts"],
              "complete_double_h_subfamily_fiber_size":
                  fiber["complete_double_h_subfamily_fiber_size"],
              "proved_size_bound": fiber["proved_size_bound"],
              "heavy_start_pairs": fiber["heavy_start_pairs"]}
    if words:
        result["signature"] = fiber["signature"]
        result["words"] = [member["word"] for member in fiber["members"]]
    return result


def selected_examples(actual_rows) -> dict:
    triple = complete_double_h_fiber(10, (1, 6), (0, 5), True, True)
    require(triple["complete_double_h_subfamily_fiber_size"] == 3 and
            triple["rank"] == 2, triple)
    triple_actual = unrestricted_actual_gap6_fiber(10, triple["area"], triple["signature"])
    require(len(triple_actual) == 4 and
            {member["word"] for member in triple["members"]} < triple_actual,
            (triple, triple_actual))
    quadruple = complete_double_h_fiber(12, (1, 8), (0, 5, 7), True, True)
    require(quadruple["complete_double_h_subfamily_fiber_size"] == 4 and
            quadruple["rank"] == 3, quadruple)
    periodic_six = periodic_internal_fiber(6, True, True)
    triple_core = multi_h_member(8, (0, 3, 6), (), True)
    require(decode_multi_h(triple_core["word"], 3, True) == ((0, 3, 6), ()), triple_core)
    first_cross = actual_rows[5]["cross_skeleton_keys"][0]
    require(actual_rows[5]["order"] == 6 and
            first_cross["unrestricted_actual_fiber_size"] == 2, first_cross)
    return {
        "smallest_cross_skeleton_actual_key": first_cross,
        "rank_two_double_h_triple_and_unrestricted_four": {
            **summarize_fiber(triple),
            "single_core_previous_bound": 2,
            "unrestricted_actual_fiber_size": len(triple_actual),
            "unrestricted_actual_words": sorted(triple_actual),
            "other_skeleton_word_count": len(triple_actual) - 3,
        },
        "rank_three_double_h_quadruple": summarize_fiber(quadruple),
        "rank_six_periodic_double_h_ten": summarize_fiber(periodic_six),
        "three_h_core_example": {
            "order": 8, "core_count": 3, "heavy_starts": [0, 3, 6],
            "even_rows": [], "area": triple_core["area"],
            "signature": triple_core["signature"], "word": triple_core["word"],
            "strict_inverse_checked": True,
        },
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T022", "name": "multi-H unified signature calculus",
         "statement": "For m separated H-cores, area=|R|+3m, e=|R|, gap=3m and Z=B(R) union the m tokens C_2(h_j); loss-vector decoding is unique."},
        {"id": "B01-T023", "name": "complete double-H subfamily inverse",
         "statement": "From an actual key recover R and Z, then list exactly the legal pairs with B(R) union C_2(h_1) union C_2(h_2)=Z; this is K-inverse intersected with double-H, not unrestricted K-inverse."},
        {"id": "B01-T024", "name": "internal charging and period-three saturation",
         "statement": "Internal candidates inject by h to h-1 into R; if there are |R| candidates, right charges force a period-three chain ending at n-2 and the fiber is precisely its nonadjacent pairs."},
        {"id": "B01-T025", "name": "external missing-row bounds",
         "statement": "For d=|Z minus B(R)| in {1,2,3,4}, double-H subfamily fibers have at most 2r+1, r+6, 9 and 3 members respectively."},
        {"id": "B01-T026", "name": "eventual sharp quadratic rank law",
         "statement": "For every r at least 7, the maximum double-H subfamily fiber size across all orders is exactly binomial(r-1,2), attained at n=3r by the period-three internal chain."},
        {"id": "B01-T027", "name": "single-core bound failure and cross-skeleton warning",
         "statement": "At n=10, rank 2, three double-H words violate the single-core bound max(2,r)=2; their unrestricted actual key has a fourth word from another skeleton, so double-H completeness must be qualified."},
    ]


def build_analysis() -> dict:
    actual_rows = [actual_gap6_census(n) for n in FULL_CENSUS_ORDERS]
    reading_rows = [double_h_reading_census(n, n in FULL_INVERSE_READING_ORDERS)
                    for n in READING_CENSUS_ORDERS]
    strict_rows = multi_h_strict_replay()
    sharp_rows = [periodic_formula_replay(rank) for rank in SHARP_RANKS]
    examples = selected_examples(actual_rows)
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "multi-H signatures and quadratic double-H fibers",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "multi_h_signature_calculus_classified": True,
            "double_h_subfamily_full_descent_fibers_classified": True,
            "all_gap_six_unrestricted_actual_fibers_classified": False,
            "cross_skeleton_collisions_explicitly_retained": True,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "finite_complete_actual_gap_six_census": actual_rows,
        "finite_all_double_h_readings": reading_rows,
        "finite_multi_h_strict_inverse_replays": strict_rows,
        "periodic_internal_formula_replays": sharp_rows,
        "selected_examples": examples,
        "evidence_summary": {
            "full_ballot_orders": list(FULL_CENSUS_ORDERS),
            "full_ballot_path_count": sum(row["actual_path_count"] for row in actual_rows),
            "gap_six_path_count": sum(row["gap_six_path_count"] for row in actual_rows),
            "double_h_actual_path_count": sum(row["double_h_path_count"] for row in actual_rows),
            "double_h_actual_key_count": sum(row["double_h_key_count"] for row in actual_rows),
            "cross_skeleton_key_count": sum(row["cross_skeleton_key_count"] for row in actual_rows),
            "unexpected_or_missing_double_h_words": sum(
                row["unexpected_or_missing_double_h_words"] for row in actual_rows),
            "double_h_reading_orders": list(READING_CENSUS_ORDERS),
            "double_h_reading_count": sum(row["reading_count"] for row in reading_rows),
            "double_h_model_key_count": sum(row["distinct_double_h_key_count"] for row in reading_rows),
            "full_inverse_reading_orders": list(FULL_INVERSE_READING_ORDERS),
            "strict_multi_h_reading_count": sum(
                row["strict_inverse_checked_reading_count"] for row in strict_rows),
            "periodic_formula_ranks": list(SHARP_RANKS),
            "rank_six_order_eighteen_fiber_size": 10,
            "rank_seven_and_above_sharp_formula": "binomial(rank-1,2)",
            "finite_census_is_not_used_as_the_arbitrary_order_proof": True,
        },
        "scope_boundary": "all separated multi-H readings and complete double-H subfamily fibers are inverted, with an eventual sharp quadratic rank law; unrestricted actual gap-six fibers can also contain other skeletons and are not claimed to be classified, nor are arbitrary-gap fibers, a natural area partner, or the original problem",
    }




if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
