#!/usr/bin/env python3
"""Independent standard-library replay for Branch 01 Round 002.

No project module or repository file is imported or read.  Ballot geometry,
strict diagrams, primitive components, canonical cores, admissible insertions,
gap-four readings, exact formulas, the last-letter bijection and complete actual
gap-four fibers are rebuilt locally.  Finite censuses are
not the arbitrary-order proof.  Normal and optimized runs emit identical bytes.
"""
from __future__ import annotations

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



def decode_gap_three_h(word: str, check_inverse: bool = False):
    """Independent loss-shape decoder used only to validate the bijection domain."""
    n = len(word) // 2
    decomposition = component_decomposition(word, True)
    beta = tuple(decomposition["loss_vector"])
    actual = path_record(word)
    require(actual["area"] - decomposition["even_descent_count"] == 3,
            (word, actual, decomposition))
    heavy_rows = [row for row, value in enumerate(beta) if value >= 2]
    require(len(heavy_rows) == 1 and set(beta) <= {0, 1, 2}, (word, beta))
    heavy = heavy_rows[0]
    require(beta[heavy] == 2 and heavy + 1 < n and beta[heavy + 1] == 1,
            (word, beta))
    ordinary = tuple(row for row, value in enumerate(beta)
                     if value == 1 and row != heavy + 1)
    require(n - 1 not in ordinary, (word, beta, "ordinary terminal run"))
    losses = {row: value for row, value in enumerate(beta) if value}
    partition = partition_from_losses(n, losses)
    require(path_from_partition(n, partition) == word, (word, partition))
    if check_inverse:
        require(root_filter_partition(n, word) == partition, (word, partition))
    return heavy, ordinary


class _IndependentBase:
    component_decomposition = staticmethod(component_decomposition)
    maximal_runs = staticmethod(maximal_runs)

base = _IndependentBase()
BRANCH = "01"
ROUND = 2
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = "eee958eed7ef3f7eaac50a209b41e2283861bed5"
FULL_CENSUS_ORDERS = tuple(range(1, 11))
SKELETON_CENSUS_ORDERS = tuple(range(1, 9))
INSERTION_CENSUS_ORDERS = tuple(range(1, 8))
READING_CENSUS_ORDERS = tuple(range(2, 14))
FORMULA_REPLAY_ORDERS = tuple(range(2, 26)) + (50, 100, 1000)
GAP4_KINDS = ("A_terminal_31", "B_terminal_211", "C_H_plus_ordinary_terminal")

def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and 0 <= r <= n else 0


def positive_loss_runs(losses) -> list[tuple[int, tuple[int, ...], bool]]:
    beta = tuple(losses)
    require(beta and all(type(value) is int and value >= 0 for value in beta), beta)
    rows = tuple(row for row, value in enumerate(beta) if value)
    result = []
    for start, length in base.maximal_runs(rows):
        run = beta[start:start + length]
        require(all(value > 0 for value in run), (beta, start, run))
        result.append((start, run, start + length == len(beta)))
    return result


def reduce_run(run, terminal: bool) -> tuple[int, ...]:
    """Delete only loss-one rows; preserve the heavy entries and terminal type."""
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
    """Realize a standalone core, with one trailing zero row if nonterminal."""
    core = validate_canonical_core(core, terminal)
    n = len(core) + int(not terminal)
    require(n >= 2, (core, terminal))
    losses = {row: value for row, value in enumerate(core) if value}
    partition = partition_from_losses(n, losses)
    word = path_from_partition(n, partition)
    decomposition = base.component_decomposition(word, True)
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
    """Canonical arbitrary-gap skeleton with the exact free-area/gap identities."""
    decomposition = base.component_decomposition(word, True)
    beta = tuple(decomposition["loss_vector"])
    actual = path_record(word)
    gap = actual["area"] - decomposition["even_descent_count"]
    cores = []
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
        cores.append(record)
    core_area = sum(row["area"] for row in cores) + tau
    core_gap = sum(row["gap"] for row in cores) + tau
    require(actual["area"] == core_area + free and gap == core_gap,
            (word, beta, actual["area"], gap, core_area, core_gap, free))
    require(len(cores) <= gap // 3 and
            all(not row["terminal"] or row is cores[-1] for row in cores) and
            (not tau or all(not row["terminal"] for row in cores)),
            (word, cores, tau))
    return {"nonordinary_cores": cores, "ordinary_terminal_tau": tau,
            "free_ordinary_rows": free, "core_area": core_area, "core_gap": core_gap,
            "actual_area": actual["area"], "actual_gap": gap,
            "nonordinary_count_r": len(cores), "loss_vector": list(beta)}


def skeleton_signature(skeleton: dict) -> tuple:
    return (tuple((tuple(row["losses"]), row["terminal"])
                  for row in skeleton["nonordinary_cores"]),
            skeleton["ordinary_terminal_tau"])


def expected_insertion_losses(word: str, component_index: int, slot: int):
    decomposition = base.component_decomposition(word, True)
    components = decomposition["components"]
    require(type(component_index) is int and 0 <= component_index < len(components),
            (word, component_index))
    component = components[component_index]
    require(type(slot) is int and 0 <= slot < component["m"], (word, component_index, slot))
    beta = list(decomposition["loss_vector"])
    row = component["start"] // 2 + slot
    expected = beta[:row] + [1] + beta[row:]
    return decomposition, component, slot, expected


def one_insertion(word: str, component_index: int, slot: int) -> dict:
    """Admissible loss-one insertion: beta adds 1 and the word inserts EN at 2j+2."""
    decomposition, component, slot, expected = expected_insertion_losses(
        word, component_index, slot)
    n = len(word) // 2
    losses = {row: value for row, value in enumerate(expected) if value}
    partition = partition_from_losses(n + 1, losses)
    constructed = path_from_partition(n + 1, partition)
    start = component["start"]
    local = component["word"]
    position = 2 * slot + 2
    require(position <= len(local), (word, component_index, slot, local))
    inserted = word[:start + position] + "EN" + word[start + position:]
    require(inserted == constructed, (word, component_index, slot, inserted, constructed))
    new_decomposition = base.component_decomposition(inserted, True)
    require(tuple(new_decomposition["loss_vector"]) == tuple(expected),
            (word, component_index, slot, expected, new_decomposition["loss_vector"]))
    before = local[position - 1]
    after = local[position] if position < len(local) else ""
    even_delta = int(before == "N") + int(after == "E") - int(before == "N" and after == "E")
    actual_delta = new_decomposition["even_descent_count"] - decomposition["even_descent_count"]
    area_delta = path_record(inserted)["area"] - path_record(word)["area"]
    require(area_delta == 1 and actual_delta == even_delta,
            (word, component_index, slot, area_delta, actual_delta, even_delta))
    return {"component_index": component_index, "slot": slot, "cut_before": before,
            "cut_after": after or "end", "area_delta": 1, "even_delta": even_delta,
            "gap_delta": 1 - even_delta, "critical": even_delta == 0,
            "new_word": inserted}


def gap4_kind_from_skeleton(skeleton: dict) -> str:
    signature = skeleton_signature(skeleton)
    if signature == ((((3, 1), True),), 0):
        return "A_terminal_31"
    if signature == ((((2, 1, 1), True),), 0):
        return "B_terminal_211"
    if signature == ((((2, 1), False),), 1):
        return "C_H_plus_ordinary_terminal"
    raise VerificationError(("not a gap-four skeleton", signature))


def decode_gap_four(word: str, check_inverse: bool = False) -> str:
    skeleton = gap_skeleton(word)
    require(skeleton["actual_gap"] == 4, (word, skeleton))
    kind = gap4_kind_from_skeleton(skeleton)
    if check_inverse:
        n = len(word) // 2
        partition = root_filter_partition(n, word)
        require(path_from_partition(n, partition) == word, (word, partition))
    return kind


def reduced_signature(n: int, signature) -> tuple[int, ...]:
    last = 2 * n - 1
    require(last not in signature or tuple(signature).count(last) == 1, (n, signature))
    return tuple(position for position in signature if position != last)


def gap_three_to_gap_four(word: str) -> str:
    """The explicit bijection: change the final E to N and delete at most 2n-1."""
    n = len(word) // 2
    decode_gap_three_h(word)
    old = path_record(word)
    require(word[-1] == "E", (n, word))
    inserted = word[:-1] + "N"
    new = path_record(inserted)
    expected = reduced_signature(n, old["descent_positions"])
    require(new["area"] == old["area"] + 1 and
            tuple(new["descent_positions"]) == expected and
            decode_gap_four(inserted) in GAP4_KINDS, (n, word, inserted, old, new))
    old_even = {position for position in old["descent_positions"] if position % 2 == 0}
    new_even = {position for position in new["descent_positions"] if position % 2 == 0}
    require(old_even == new_even and 2 * n - 1 not in expected, (n, word, inserted))
    return inserted


def gap_four_to_gap_three(word: str) -> str:
    n = len(word) // 2
    decode_gap_four(word)
    old = path_record(word)
    require(word[-1] == "N" and 2 * n - 1 not in old["descent_positions"], (n, word))
    restored = word[:-1] + "E"
    require(gap_three_to_gap_four(restored) == word, (n, word, restored))
    return restored


def validate_bits(bits, allowed) -> tuple[int, ...]:
    require(type(bits) is tuple and list(bits) == sorted(set(bits)), bits)
    allowed = set(allowed)
    require(all(type(row) is int and row in allowed for row in bits), (bits, sorted(allowed)))
    return bits


def gap4_losses(n: int, kind: str, parameters: dict) -> dict[int, int]:
    validate_order(n, 2)
    require(kind in GAP4_KINDS and type(parameters) is dict, (n, kind, parameters))
    if kind == "A_terminal_31":
        require(set(parameters) == {"prefix_rows"}, parameters)
        prefix = validate_bits(parameters["prefix_rows"], range(n - 2))
        losses = {row: 1 for row in prefix}
        losses.update({n - 2: 3, n - 1: 1})
    elif kind == "B_terminal_211":
        require(set(parameters) == {"heavy", "prefix_rows"}, parameters)
        heavy = parameters["heavy"]
        require(type(heavy) is int and 0 <= heavy <= n - 3, (n, heavy))
        prefix = validate_bits(parameters["prefix_rows"], range(heavy))
        losses = {row: 1 for row in prefix}
        losses.update({heavy: 2, **{row: 1 for row in range(heavy + 1, n)}})
    else:
        require(set(parameters) == {"heavy", "terminal_start", "variable_rows"}, parameters)
        heavy, terminal = parameters["heavy"], parameters["terminal_start"]
        require(type(terminal) is int and 2 <= terminal <= n - 1 and
                type(heavy) is int and 0 <= heavy <= terminal - 3,
                (n, heavy, terminal))
        allowed = list(range(heavy)) + list(range(heavy + 2, terminal - 1))
        variable = validate_bits(parameters["variable_rows"], allowed)
        losses = {row: 1 for row in variable}
        losses.update({heavy: 2, heavy + 1: 1,
                       **{row: 1 for row in range(terminal, n)}})
        losses.pop(terminal - 1, None)
    partition_from_losses(n, losses)
    return losses


def gap4_readings(n: int):
    """Every A/B/C loss reading exactly once; no path or target enumeration."""
    validate_order(n, 2)
    for size in range(n - 1):
        for bits in itertools.combinations(range(n - 2), size):
            yield "A_terminal_31", {"prefix_rows": bits}
    for heavy in range(n - 2):
        for size in range(heavy + 1):
            for bits in itertools.combinations(range(heavy), size):
                yield "B_terminal_211", {"heavy": heavy, "prefix_rows": bits}
    for terminal in range(2, n):
        for heavy in range(terminal - 2):
            allowed = list(range(heavy)) + list(range(heavy + 2, terminal - 1))
            for size in range(len(allowed) + 1):
                for bits in itertools.combinations(allowed, size):
                    yield "C_H_plus_ordinary_terminal", {
                        "heavy": heavy, "terminal_start": terminal, "variable_rows": bits}


def gap4_member(n: int, kind: str, parameters: dict, check_inverse: bool = False) -> dict:
    losses = gap4_losses(n, kind, parameters)
    partition = partition_from_losses(n, losses)
    word = path_from_partition(n, partition)
    actual = path_record(word)
    decomposition = base.component_decomposition(word, True)
    gap = actual["area"] - decomposition["even_descent_count"]
    expected_losses = tuple(losses.get(row, 0) for row in range(n))
    require(gap == 4 and actual["area"] == sum(losses.values()) and
            tuple(decomposition["loss_vector"]) == expected_losses,
            (n, kind, parameters, word, actual, decomposition["loss_vector"]))
    if check_inverse:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word, (n, kind, parameters, word))
    return {"kind": kind, "parameters": {key: list(value) if type(value) is tuple else value
                                          for key, value in parameters.items()},
            "word": word, "area": actual["area"], "gap": gap,
            "signature": list(actual["descent_positions"]),
            "loss_vector": [losses.get(row, 0) for row in range(n)],
            "strict_inverse_checked": check_inverse}


def gap3_total_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    if n == 1:
        return 0
    if n == 2:
        return 1
    return n * 2 ** (n - 3)


def gap4_kind_counts(n: int) -> dict[str, int]:
    require(type(n) is int and n >= 1, n)
    if n == 1:
        return {kind: 0 for kind in GAP4_KINDS}
    a = 2 ** (n - 2)
    b = a - 1 if n >= 3 else 0
    c = 0 if n <= 3 else (n - 4) * 2 ** (n - 3) + 1
    return dict(zip(GAP4_KINDS, (a, b, c)))


def gap4_total_count(n: int) -> int:
    return sum(gap4_kind_counts(n).values())


def gap3_area_count(n: int, area: int) -> int:
    require(type(n) is int and n >= 1 and type(area) is int and area >= 0, (n, area))
    if n == 1:
        return 0
    nonterminal = (n - 2) * safe_binomial(n - 3, area - 3) if n >= 3 else 0
    terminal = safe_binomial(n - 2, area - 3)
    return nonterminal + terminal


def gap4_area_count(n: int, area: int, kind: str | None = None) -> int:
    require(type(n) is int and n >= 1 and type(area) is int and area >= 0, (n, area))
    require(kind is None or kind in GAP4_KINDS, kind)
    if kind is None:
        return sum(gap4_area_count(n, area, one) for one in GAP4_KINDS)
    if n <= 1:
        return 0
    if kind == "A_terminal_31":
        return safe_binomial(n - 2, area - 4)
    if kind == "B_terminal_211":
        return sum(safe_binomial(n - 1 - tail, area - 2 - tail)
                   for tail in range(2, n)) if n >= 3 else 0
    return sum((n - length - 2) * safe_binomial(n - length - 3, area - length - 3)
               for length in range(1, n - 2))


def arbitrary_order_theorems() -> dict:
    return {
        "loss_one_insertion": {
            "word": "at component slot j insert EN at local position 2j+2",
            "loss": "insert beta=1 at the corresponding loss row, exactly when the new fitted strict partition is legal",
            "area_delta": 1,
            "even_delta": "[A=N]+[B=E]-[A=N and B=E], where A|B is the replaced cut and B may be empty",
            "critical_gap_one": "exactly E|N or a terminal E|end cut; every other admissible slot is gap-neutral",
        },
        "canonical_run_core": {
            "ordinary": "an all-one run reduces to (1)",
            "nonordinary": "delete leading 1s; compress every internal 1-block to one 1; keep one nonterminal trailing 1, or min(q,2) terminal trailing 1s",
            "preserved": "terminal type, heavy entries, extra loss, local area-even gap, and strict realizability",
        },
        "fixed_gap_skeleton": {
            "identity": "area=sum(core areas)+tau+Omega and gap=sum(core gaps)+tau",
            "free_rows": "Omega counts precisely the suppressed loss-one rows; zero-loss rows contribute neither area nor gap",
            "bounds": "r<=floor(g/3); each nonordinary core has h<=x<=g_j-2, values<=g_j-1 and length<=2g_j-3",
            "total_core_rows": "at most 2g-3r, hence only finitely many global skeletons at fixed g",
            "terminal_constraint": "only the last nonordinary core may be terminal; tau=1 forbids a terminal nonordinary core",
        },
        "gap_three_recovered": "only N(2,1) or T(2,1), tau=0",
        "gap_four_complete_geometries": {
            "A": "T(3,1), tau=0",
            "B": "T(2,1,1), tau=0",
            "C": "N(2,1), tau=1",
            "no_other_cases": "r>=2 costs at least 6; r=0 has gap at most 1; one core uses (x,ell)=(1,1) or (2,0), or is gap-three with tau=1",
        },
        "last_letter_gap_three_gap_four_bijection": {
            "map": "Phi(w) changes the final E of a gap-three word to N; the inverse changes the final N to E",
            "loss_action": "terminal H: beta_(n-2) changes 2 to 3; nonterminal H: beta_(n-1) changes 0 to 1",
            "area": "increases by exactly one",
            "descents": "Des Phi(w)=Des(w) minus 2n-1 if that final odd descent exists; every other descent and every even descent is preserved",
            "kind_action": "terminal H maps to A; nonterminal H maps to B or C according as the new last one joins the heavy run or starts an ordinary terminal run",
        },
        "complete_gap_four_actual_fibers": {
            "reduction": "rho_n(S)=S without 2n-1",
            "formula": "F4(n,a+1,T)=Phi(F3(n,a,T)) disjoint-union Phi(F3(n,a,T union {2n-1})), with empty/nonrealized summands omitted",
            "at_most_two_preimages": True,
            "multiplicity": "sum of the one or two realized gap-three fiber sizes; Round 001 gives each summand in closed form",
            "signature_boundary": "2n-1 never belongs to a gap-four descent set; this is a full actual-fiber classification, not a natural area-partner construction",
        },
        "exact_counts": {
            "A_at_order_n": "2^(n-2)",
            "B_at_order_n": "2^(n-2)-1",
            "C_at_order_n": "(n-4)2^(n-3)+1 (with zero before its domain)",
            "total": "n2^(n-3), interpreted as 1 at n=2 and 0 at n=1",
            "gap_three_total": "the same n2^(n-3), and the gap-four area polynomial is exactly q times the gap-three polynomial",
            "A_area": "binomial(n-2,a-4)",
            "B_area": "sum_q binomial(n-1-q,a-2-q), 2<=q<=n-1, where q is the terminal one-tail length",
            "C_area": "sum_L (n-L-2) binomial(n-L-3,a-L-3), 1<=L<=n-3",
        },
    }


def formula_replay(n: int) -> dict:
    validate_order(n, 2)
    counts = gap4_kind_counts(n)
    total = gap4_total_count(n)
    require(total == gap3_total_count(n), (n, counts, gap3_total_count(n)))
    max_area = n + 3
    gap4_areas = [gap4_area_count(n, area) for area in range(max_area + 1)]
    gap3_areas = [gap3_area_count(n, area) for area in range(max_area + 1)]
    require(sum(gap4_areas) == total and sum(gap3_areas) == total and
            gap4_areas == [0] + gap3_areas[:-1],
            (n, total, gap4_areas, gap3_areas))
    return {"order": n, "kind_counts": counts, "gap_four_total": total,
            "gap_three_total": gap3_total_count(n),
            "area_polynomial_is_exactly_q_times_gap_three": True,
            "area_counts_checked_through": max_area,
            "gap_four_area_generating_coefficients": gap4_areas,
            "gap_three_area_generating_coefficients": gap3_areas}


def gap4_reading_census(n: int) -> dict:
    validate_order(n, 2)
    expected_words = set()
    kind_counts = collections.Counter()
    area_counts = collections.Counter()
    groups = collections.defaultdict(set)
    reading_count = 0
    for kind, parameters in gap4_readings(n):
        member = gap4_member(n, kind, parameters, n <= 5)
        require(member["word"] not in expected_words, (n, kind, parameters, member))
        expected_words.add(member["word"])
        kind_counts[kind] += 1
        area_counts[member["area"]] += 1
        groups[(member["area"], tuple(member["signature"]))].add(kind)
        reading_count += 1
    require(dict(kind_counts) == {kind: value for kind, value in gap4_kind_counts(n).items()
                                  if value}, (n, kind_counts))
    require(reading_count == gap4_total_count(n) and len(expected_words) == reading_count,
            (n, reading_count, len(expected_words), gap4_total_count(n)))
    for area, count in area_counts.items():
        require(count == gap4_area_count(n, area), (n, area, count, gap4_area_count(n, area)))
    collision_kinds = collections.Counter()
    for kinds in groups.values():
        collision_kinds[",".join(sorted(kinds))] += 1
    return {"order": n, "reading_count": reading_count, "distinct_word_count": len(expected_words),
            "kind_counts": dict(sorted(kind_counts.items())),
            "area_counts": [[area, area_counts[area]] for area in sorted(area_counts)],
            "distinct_full_key_count": len(groups),
            "full_key_kind_set_histogram": [[key, collision_kinds[key]]
                                             for key in sorted(collision_kinds)],
            "all_strict_inverses_checked": n <= 5,
            "closed_form_counts_matched": True}


def actual_gap4_census(n: int, check_all_skeletons: bool = False) -> dict:
    validate_order(n, 1)
    actual_words = set()
    groups = collections.defaultdict(list)
    gap3_groups = collections.defaultdict(list)
    path_count = 0
    skeleton_count = 0
    skeleton_histogram = collections.Counter()
    for word in ballot_words(n):
        path_count += 1
        actual = path_record(word)
        if check_all_skeletons:
            skeleton = gap_skeleton(word)
            gap = skeleton["actual_gap"]
            skeleton_count += 1
            if gap <= 6:
                skeleton_histogram[(gap, skeleton_signature(skeleton))] += 1
        else:
            decomposition = base.component_decomposition(word, False)
            gap = actual["area"] - decomposition["even_descent_count"]
        key = (actual["area"], tuple(actual["descent_positions"]))
        if gap == 3:
            gap3_groups[key].append(word)
        if gap == 4:
            actual_words.add(word)
            groups[key].append(word)
    require(path_count == math.comb(2 * n, n), (n, path_count))
    expected = set()
    if n >= 2:
        for kind, parameters in gap4_readings(n):
            losses = gap4_losses(n, kind, parameters)
            expected.add(path_from_partition(n, partition_from_losses(n, losses)))
    require(actual_words == expected, (n, len(actual_words), len(expected),
                                      actual_words - expected, expected - actual_words))
    image_groups = collections.defaultdict(list)
    preimages = collections.defaultdict(list)
    for (area, signature), words in sorted(gap3_groups.items()):
        target = (area + 1, reduced_signature(n, signature))
        images = [gap_three_to_gap_four(word) for word in words]
        require(all(tuple(path_record(word)["descent_positions"]) == target[1] and
                    path_record(word)["area"] == target[0] for word in images),
                (n, area, signature, target))
        image_groups[target].extend(images)
        preimages[target].append({"gap_three_area": area,
                                  "gap_three_signature": list(signature),
                                  "gap_three_fiber_size": len(words),
                                  "gap_three_words": words})
    require(set(image_groups) == set(groups), (n, set(groups) - set(image_groups),
                                              set(image_groups) - set(groups)))
    kind_counts = collections.Counter()
    multiplicities = collections.Counter()
    kind_sets = collections.Counter()
    preimage_counts = collections.Counter()
    mixed_examples = {}
    for key, words in sorted(groups.items()):
        require(set(words) == set(image_groups[key]) and
                len(preimages[key]) in (1, 2) and
                len(words) == sum(row["gap_three_fiber_size"] for row in preimages[key]),
                (n, key, words, image_groups[key], preimages[key]))
        preimage_counts[len(preimages[key])] += 1
        kinds = set()
        for word in words:
            kind = decode_gap_four(word, True)
            kind_counts[kind] += 1
            kinds.add(kind)
        multiplicities[len(words)] += 1
        label = ",".join(sorted(kinds))
        kind_sets[label] += 1
        if len(kinds) > 1 or len(words) >= 3:
            mixed_examples.setdefault((label, len(words)), {
                "order": n, "area": key[0], "signature": list(key[1]),
                "words": words, "kinds": [decode_gap_four(word) for word in words],
                "loss_vectors": [gap_skeleton(word)["loss_vector"] for word in words],
                "gap_three_preimage_fibers": preimages[key],
                "complete_actual_fiber_matched_by_bijection": True})
    require(dict(kind_counts) == {kind: value for kind, value in gap4_kind_counts(n).items()
                                  if value}, (n, kind_counts))
    return {"order": n, "actual_path_count": path_count,
            "all_path_skeletons_checked": check_all_skeletons,
            "skeleton_checked_path_count": skeleton_count,
            "gap_three_path_count": sum(map(len, gap3_groups.values())),
            "gap_three_key_count": len(gap3_groups),
            "gap_four_path_count": len(actual_words),
            "gap_four_key_count": len(groups), "kind_counts": dict(sorted(kind_counts.items())),
            "fiber_multiplicity_histogram": [[key, multiplicities[key]]
                                              for key in sorted(multiplicities)],
            "full_key_kind_set_histogram": [[key, kind_sets[key]] for key in sorted(kind_sets)],
            "gap_three_preimage_count_histogram": [[key, preimage_counts[key]]
                                                    for key in sorted(preimage_counts)],
            "gap_four_fibers_with_two_gap_three_preimages": preimage_counts[2],
            "unexpected_or_missing_gap_four_words": 0,
            "all_gap_four_strict_inverses_checked": True,
            "all_complete_gap_four_fibers_matched_by_last_letter_bijection": True,
            "mixed_or_nonsingleton_examples": [
                mixed_examples[key] for key in sorted(mixed_examples)],
            "low_gap_skeleton_histogram": [
                [gap, [[list(core), terminal] for core, terminal in signature[0]],
                 signature[1], count]
                for (gap, signature), count in sorted(
                    skeleton_histogram.items(), key=lambda row: (row[0][0], str(row[0][1])))]}


def insertion_census(n: int) -> dict:
    validate_order(n, 1)
    admissible = inadmissible = critical = neutral = 0
    cut_histogram = collections.Counter()
    for word in ballot_words(n):
        decomposition = base.component_decomposition(word, True)
        for component_index, component in enumerate(decomposition["components"]):
            for slot in range(component["m"]):
                try:
                    result = one_insertion(word, component_index, slot)
                except VerificationError:
                    inadmissible += 1
                    continue
                admissible += 1
                critical += int(result["critical"])
                neutral += int(not result["critical"])
                cut_histogram[(result["cut_before"], result["cut_after"],
                               result["gap_delta"])] += 1
                require((result["cut_before"], result["cut_after"], result["gap_delta"]) in {
                    ("E", "N", 1), ("E", "end", 1),
                    ("N", "N", 0), ("N", "E", 0), ("N", "end", 0), ("E", "E", 0),
                }, (word, result))
    return {"order": n, "admissible_insertions": admissible,
            "strictly_inadmissible_loss_insertions_rejected": inadmissible,
            "gap_critical_insertions": critical, "gap_neutral_insertions": neutral,
            "cut_histogram": [[before, after, delta, count]
                              for (before, after, delta), count in sorted(cut_histogram.items())],
            "area_or_even_or_loss_mismatches": 0}


def selected_examples(actual_rows) -> dict:
    examples = {}
    for row in actual_rows:
        for record in row["mixed_or_nonsingleton_examples"]:
            label = (len(set(record["kinds"])), len(record["words"]))
            if label == (2, 2):
                kind_pair = tuple(sorted(set(record["kinds"])))
                examples.setdefault("minimal_mixed_" + "_".join(kind_pair), record)
            if label == (2, 3):
                examples.setdefault("smallest_observed_mixed_triple", record)
    cores = [core_component((2, 1), False), core_component((2, 1), True),
             core_component((3, 1), True), core_component((2, 1, 1), True)]
    require([row["gap"] for row in cores] == [3, 3, 4, 4], cores)
    return {"gap_three_and_gap_four_atomic_cores": cores,
            "finite_complete_fiber_examples": examples}


def build_analysis() -> dict:
    actual_rows = [actual_gap4_census(n, n in SKELETON_CENSUS_ORDERS)
                   for n in FULL_CENSUS_ORDERS]
    reading_rows = [gap4_reading_census(n) for n in READING_CENSUS_ORDERS]
    insertion_rows = [insertion_census(n) for n in INSERTION_CENSUS_ORDERS]
    formula_rows = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "canonical fixed-gap cores and complete gap-four geometries",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "arbitrary_gap_full_descent_fibers_classified": False,
            "gap_four_full_descent_fibers_classified": True,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "finite_complete_actual_census": actual_rows,
        "finite_all_gap_four_readings": reading_rows,
        "finite_admissible_insertion_census": insertion_rows,
        "exact_formula_replays": formula_rows,
        "selected_examples": selected_examples(actual_rows),
        "evidence_summary": {
            "full_ballot_orders": list(FULL_CENSUS_ORDERS),
            "full_ballot_path_count": sum(row["actual_path_count"] for row in actual_rows),
            "all_path_skeleton_checked_orders": list(SKELETON_CENSUS_ORDERS),
            "all_path_skeleton_checked_count": sum(row["skeleton_checked_path_count"]
                                                   for row in actual_rows),
            "complete_gap_four_path_count": sum(row["gap_four_path_count"]
                                                for row in actual_rows),
            "complete_gap_four_key_count": sum(row["gap_four_key_count"]
                                               for row in actual_rows),
            "complete_gap_four_fibers_matched_by_bijection": sum(
                row["all_complete_gap_four_fibers_matched_by_last_letter_bijection"]
                for row in actual_rows),
            "gap_four_fibers_with_two_gap_three_preimages": sum(
                row["gap_four_fibers_with_two_gap_three_preimages"] for row in actual_rows),
            "unexpected_or_missing_gap_four_words": sum(
                row["unexpected_or_missing_gap_four_words"] for row in actual_rows),
            "all_gap_four_reading_orders": list(READING_CENSUS_ORDERS),
            "all_gap_four_reading_count": sum(row["reading_count"] for row in reading_rows),
            "admissible_insertion_count": sum(row["admissible_insertions"]
                                              for row in insertion_rows),
            "gap_critical_insertion_count": sum(row["gap_critical_insertions"]
                                                for row in insertion_rows),
            "gap_neutral_insertion_count": sum(row["gap_neutral_insertions"]
                                               for row in insertion_rows),
            "formula_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "gap_three_and_gap_four_totals_equal_at_every_replayed_order": True,
            "gap_four_area_polynomial_is_q_times_gap_three_at_every_replayed_order": True,
            "finite_census_is_not_used_as_the_arbitrary_order_proof": True,
        },
        "scope_boundary": "arbitrary fixed-gap canonical cores and all gap-four actual paths, area polynomials and complete actual full-descent fibers; not an arbitrary-gap full-fiber classification, not a natural area partner, and not a solution of the original problem",
    }


if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
