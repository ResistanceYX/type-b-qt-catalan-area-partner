#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 220 formal witness.

No project module or repository file is imported or read.  Paths, area, NE and
standard-tableau descents, strict diagrams and inverses, all ten area-seven
families, uniform Z/E formulas, the full signature candidate decoder, every
nonbinary template, every binary template, complete finite censuses,
and all higher-order representatives are rebuilt independently.  Normal and
optimized interpreter runs emit identical bytes.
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
            capacity = y if y < n else 2 * n - y
            result += capacity - x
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
    shifted = frozenset((r, r + offset) for r, part in enumerate(mu)
                        for offset in range(part))
    recovered = []
    for r, part in enumerate(mu):
        require(all((r, r + offset) in shifted for offset in range(part)), mu)
        recovered.append(part)
    require(tuple(recovered) == mu, mu)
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


def odd_positions(first: int, last: int) -> list[int]:
    require(type(first) is int and type(last) is int and first % 2 == 1,
            (first, last))
    return list(range(first, last + 1, 2)) if first <= last else []


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def maximal_runs(rows: tuple[int, ...]) -> list[tuple[int, int]]:
    require(all(type(row) is int and row >= 0 for row in rows), rows)
    require(list(rows) == sorted(set(rows)), rows)
    result: list[tuple[int, int]] = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result


def corner_partition(n: int, rows: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n)
    maximal_runs(rows)
    require(all(0 <= row < n for row in rows), (n, rows))
    partition = list(staircase(n))
    for row in rows:
        partition[row] -= 1
    if partition and partition[-1] == 0:
        partition.pop()
    require(all(partition[i] > partition[i + 1]
                for i in range(len(partition) - 1)), (n, rows, partition))
    require(sum(partition) == n * n - len(rows), (n, rows, partition))
    return tuple(partition)


def corner_word(n: int, rows: tuple[int, ...]) -> str:
    validate_order(n)
    corner_partition(n, rows)
    if not rows:
        return "NE" * n
    pieces: list[str] = []
    position = 0
    for number, (start, length) in enumerate(maximal_runs(rows)):
        gap = start - position if number == 0 else start - position - 1
        require(gap >= 0, (n, rows, start, position, gap))
        pieces.append("NE" * gap)
        terminal = start + length == n
        pieces.append("NN" + "EN" * (length - 1) + ("" if terminal else "EE"))
        position = start + length
    pieces.append("NE" * max(0, n - 1 - position))
    result = "".join(pieces)
    require(len(result) == 2 * n, (n, rows, result))
    return result


def generalized_word(n: int, base_word: str, G: tuple[int, ...]) -> str:
    k = n - 13
    require(type(n) is int and n >= 13 and type(base_word) is str and len(base_word) == 26,
            (n, base_word))
    require(type(G) is tuple and list(G) == sorted(set(G)) and
            all(type(g) is int and 0 <= g < k for g in G), (n, G))
    word = list("NE" * k + base_word)
    for g in G:
        require("".join(word[2 * g + 1:2 * g + 3]) == "EN", (n, G, g))
        word[2 * g + 1], word[2 * g + 2] = "N", "E"
    return "".join(word)


def generalized_partition(n: int, base_partition: tuple[int, ...], G: tuple[int, ...]) -> tuple[int, ...]:
    k = n - 13
    require(type(n) is int and n >= 13 and list(G) == sorted(set(G)) and
            all(type(g) is int and 0 <= g < k for g in G), (n, G))
    suspended = list(tuple(range(2 * n - 1, 26, -2)) + tuple(base_partition))
    for g in G:
        suspended[g] -= 1
    while suspended and suspended[-1] == 0:
        suspended.pop()
    result = tuple(suspended)
    require(result and all(value > 0 for value in result) and
            all(result[i] > result[i + 1] for i in range(len(result) - 1)), (n, G, result))
    return result


def generalized_signature(k: int, base_signature: tuple[int, ...], G: tuple[int, ...]) -> tuple[int, ...]:
    require(type(k) is int and k >= 0 and list(G) == sorted(set(G)) and
            all(type(g) is int and 0 <= g < k for g in G), (k, G))
    result = {2 * row + 1 for row in range(k)} | {2 * k + int(x) for x in base_signature}
    for g in G:
        result.difference_update((2 * g + 1, 2 * g + 3))
        result.add(2 * g + 2)
    return tuple(sorted(result))

def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and n >= 0 and 0 <= r <= n else 0


def odd_zero_rows(n: int, signature: list[int]) -> list[int]:
    validate_order(n)
    odd = {position for position in signature if position % 2 == 1}
    return sorted((position - 1) // 2
                  for position in set(range(1, 2 * n, 2)) - odd)


def run_successors(n: int, support: tuple[int, ...]) -> set[int]:
    """Rows immediately after nonterminal maximal runs of a nonempty support."""
    validate_order(n)
    require(type(support) is tuple and support and
            list(support) == sorted(set(support)) and
            all(type(row) is int and 0 <= row < n for row in support), (n, support))
    result = set()
    for start, length in maximal_runs(support):
        end = start + length - 1
        if end < n - 1:
            result.add(end + 1)
    return result


def validate_support(n: int, support: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n)
    require(type(support) is tuple and support and
            list(support) == sorted(set(support)) and
            all(type(row) is int and 0 <= row < n for row in support), (n, support))
    return support


def validate_decoration(n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]):
    support = validate_support(n, support)
    require(type(heavy_rows) is tuple and
            list(heavy_rows) == sorted(set(heavy_rows)) and
            set(heavy_rows) <= set(support), (n, support, heavy_rows))
    return support, heavy_rows


def decoration_losses(support: tuple[int, ...], heavy_rows: tuple[int, ...]) -> dict[int, int]:
    losses = {row: 1 for row in support}
    for row in heavy_rows:
        losses[row] += 1
    return losses


def decorated_partition(n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]):
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    losses = decoration_losses(support, heavy_rows)
    partition = list(staircase(n))
    for row, loss in losses.items():
        partition[row] -= loss
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition), (n, support, heavy_rows, partition))
    require(all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)), (n, support, heavy_rows, partition))
    require(sum(partition) == n * n - len(support) - len(heavy_rows),
            (n, support, heavy_rows, partition))
    return tuple(partition)


def replace_en_with_ne(word: str, heavy_row: int) -> str:
    position = 2 * heavy_row + 2
    require(type(heavy_row) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN",
            (heavy_row, word, position, word[position:position + 2]))
    return word[:position] + "NE" + word[position + 2:]


def decorated_word(n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]) -> str:
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    decorated_partition(n, support, heavy_rows)
    word = corner_word(n, support)
    for row in heavy_rows:
        word = replace_en_with_ne(word, row)
    return word


def decorated_components(n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]):
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    decorated_partition(n, support, heavy_rows)
    heavy = set(heavy_rows)
    zero = (set(support) - {row + 1 for row in heavy}) | run_successors(n, support)
    even = {2 * row + 2 for row in support
            if row < n - 1 and row not in heavy and row - 1 not in heavy}
    return zero, even


def decorated_record(n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...],
                     check_strict_inverse: bool = True, include_partition: bool = True) -> dict:
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    partition = decorated_partition(n, support, heavy_rows)
    word = decorated_word(n, support, heavy_rows)
    actual = path_record(word)
    expected_area = len(support) + len(heavy_rows)
    require(actual["area"] == expected_area, (n, support, heavy_rows, actual))
    zero, even = decorated_components(n, support, heavy_rows)
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    signature = sorted(odd | even)
    require(actual["descent_positions"] == signature,
            (n, support, heavy_rows, actual, signature))
    if check_strict_inverse:
        require(path_from_partition(n, partition) == word and
                root_filter_partition(n, word) == partition,
                (n, support, heavy_rows, partition, word))
    result = {"order": n, "support_rows": list(support), "heavy_rows": list(heavy_rows),
              "losses": [[row, loss] for row, loss in
                         sorted(decoration_losses(support, heavy_rows).items())],
              "area": expected_area, "word": word,
              "descent_positions": actual["descent_positions"],
              "odd_zero_rows": sorted(zero), "even_descent_positions": sorted(even),
              "strict_vector_validated": True,
              "strict_inverse_checked": check_strict_inverse}
    if include_partition:
        result["strict_partition"] = list(partition)
    else:
        result["strict_partition_length"] = len(partition)
        result["strict_partition_size"] = sum(partition)
    return result



# ROUND218_SHARED_BODY_START
FAMILIES = (
    "seven_corners",
    "two_one_four_singles",
    "separated_two_one_blocks_with_single",
    "two_two_one_two_singles",
    "two_two_two_one",
    "three_two_one_with_single",
    "terminal_two_three_with_single",
    "terminal_two_one_three",
    "terminal_three_three_singles",
    "terminal_three_three",
)
LOSS_TYPES = (
    "1^1^1^1^1^1^1",
    "2^1^1^1^1^1",
    "2^2^1^1^1",
    "2^2^2^1",
    "3^2^1^1",
    "3^1^1^1^1",
    "3^3^1",
)
COMPLETE_COLLISION_CENSUS_ORDERS = tuple(range(1, 17))
COMPLETE_COUNT_CENSUS_ORDERS = tuple(range(1, 23))
FORMULA_REPLAY_ORDERS = tuple(range(1, 26)) + (50, 100, 1000)
STRICT_REPLAY_ORDERS = tuple(range(3, 17)) + (50,)
EXPECTED_PATH_COUNTS = {
    1: 0, 2: 0, 3: 1, 4: 6, 5: 20, 6: 55, 7: 134, 8: 299,
    9: 622, 10: 1220, 11: 2275, 12: 4060, 13: 6972, 14: 11573,
    15: 18640, 16: 29225, 17: 44726, 18: 66970, 19: 98309,
    20: 141730, 21: 200980, 22: 280707,
}
FAMILY_LOSS_TYPES = {
    "seven_corners": "1^1^1^1^1^1^1",
    "two_one_four_singles": "2^1^1^1^1^1",
    "separated_two_one_blocks_with_single": "2^2^1^1^1",
    "two_two_one_two_singles": "2^2^1^1^1",
    "two_two_two_one": "2^2^2^1",
    "three_two_one_with_single": "3^2^1^1",
    "terminal_two_three_with_single": "3^2^1^1",
    "terminal_two_one_three": "3^2^1^1",
    "terminal_three_three_singles": "3^1^1^1^1",
    "terminal_three_three": "3^3^1",
}


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and 0 <= r <= n else 0


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def validate_rows(n: int, rows: tuple[int, ...], size: int) -> tuple[int, ...]:
    validate_order(n)
    require(type(rows) is tuple and len(rows) == size, (n, rows, size))
    require(all(type(row) is int for row in rows), (n, rows))
    require(list(rows) == sorted(set(rows)) and
            (not rows or 0 <= rows[0] <= rows[-1] < n), (n, rows))
    return rows


def replace_en_with_ne_at(word: str, position: int) -> str:
    require(type(position) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN", (position, word))
    return word[:position] + "NE" + word[position + 2:]


def replace_en_with_nn_at(word: str, position: int) -> str:
    require(type(position) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN", (position, word))
    return word[:position] + "NN" + word[position + 2:]


def replace_terminal_en_with_nn(word: str) -> str:
    require(word[-2:] == "EN", word)
    return word[:-2] + "NN"


def losses_from_reading(
        n: int, reading: tuple[str, tuple[int, ...]]) -> dict[int, int]:
    """Validate one of the ten geometries and return its total-loss-seven vector."""
    validate_order(n)
    require(type(reading) is tuple and len(reading) == 2, reading)
    family, parameters = reading
    require(family in FAMILIES and type(parameters) is tuple, reading)
    if family == "seven_corners":
        rows = validate_rows(n, parameters, 7)
        return {row: 1 for row in rows}
    if family == "two_one_four_singles":
        require(len(parameters) == 5, parameters)
        h = parameters[0]
        singles = validate_rows(n, tuple(parameters[1:]), 4)
        require(type(h) is int and 0 <= h <= n - 2 and
                not {h, h + 1} & set(singles), (n, parameters))
        return {h: 2, h + 1: 1, **{row: 1 for row in singles}}
    if family == "separated_two_one_blocks_with_single":
        require(len(parameters) == 3, parameters)
        h, k, extra = parameters
        require(all(type(row) is int for row in parameters) and
                0 <= h and h + 2 <= k <= n - 2 and
                0 <= extra < n and extra not in (h, h + 1, k, k + 1),
                (n, parameters))
        return {h: 2, h + 1: 1, k: 2, k + 1: 1, extra: 1}
    if family == "two_two_one_two_singles":
        require(len(parameters) == 3, parameters)
        h = parameters[0]
        extras = validate_rows(n, tuple(parameters[1:]), 2)
        require(type(h) is int and 0 <= h <= n - 3 and
                not {h, h + 1, h + 2} & set(extras), (n, parameters))
        return {h: 2, h + 1: 2, h + 2: 1,
                extras[0]: 1, extras[1]: 1}
    if family == "two_two_two_one":
        require(len(parameters) == 1 and type(parameters[0]) is int, parameters)
        i = parameters[0]
        require(0 <= i <= n - 4, (n, parameters))
        return {i: 2, i + 1: 2, i + 2: 2, i + 3: 1}
    if family == "three_two_one_with_single":
        require(len(parameters) == 2 and
                all(type(row) is int for row in parameters), parameters)
        i, extra = parameters
        require(0 <= i <= n - 3 and 0 <= extra < n and
                extra not in (i, i + 1, i + 2), (n, parameters))
        return {i: 3, i + 1: 2, i + 2: 1, extra: 1}
    if family == "terminal_two_three_with_single":
        require(n >= 4 and len(parameters) == 1 and
                type(parameters[0]) is int and 0 <= parameters[0] <= n - 4,
                (n, parameters))
        return {parameters[0]: 1, n - 3: 2, n - 2: 3, n - 1: 1}
    if family == "terminal_two_one_three":
        require(n >= 4 and len(parameters) == 1 and
                type(parameters[0]) is int and 0 <= parameters[0] <= n - 4,
                (n, parameters))
        h = parameters[0]
        return {h: 2, h + 1: 1, n - 2: 3, n - 1: 1}
    if family == "terminal_three_three_singles":
        singles = validate_rows(n, parameters, 3)
        require(n >= 5 and singles[-1] <= n - 3, (n, parameters))
        return {**{row: 1 for row in singles}, n - 2: 3, n - 1: 1}
    require(family == "terminal_three_three" and parameters == () and n >= 3,
            (n, reading))
    return {n - 3: 3, n - 2: 3, n - 1: 1}


def loss_vector(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n and
                type(loss) is int and loss >= 0 for row, loss in losses.items()),
            (n, losses))
    require(sum(losses.values()) == 7, (n, losses))
    return tuple(losses.get(row, 0) for row in range(n))


def partition_from_losses(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    losses_tuple = loss_vector(n, losses)
    partition = list(staircase(n))
    for row, loss in enumerate(losses_tuple):
        partition[row] -= loss
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition), (n, losses, partition))
    require(all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)), (n, losses, partition))
    require(sum(partition) == n * n - 7, (n, losses, partition))
    return tuple(partition)


def word_from_reading(n: int, reading: tuple[str, tuple[int, ...]]) -> str:
    """Explicit actual path; no strict-partition inversion is used here."""
    family, parameters = reading
    losses = losses_from_reading(n, reading)
    partition_from_losses(n, losses)
    support = tuple(sorted(losses))
    if family in ("seven_corners", "two_one_four_singles",
                  "separated_two_one_blocks_with_single",
                  "two_two_one_two_singles", "two_two_two_one"):
        word = corner_word(n, support)
        for row in support:
            if losses[row] == 2:
                word = replace_en_with_ne(word, row)
        return word
    if family == "three_two_one_with_single":
        i = parameters[0]
        word = corner_word(n, support)
        word = replace_en_with_ne(word, i)
        word = replace_en_with_ne(word, i + 1)
        return replace_en_with_ne_at(word, 2 * i + 3)
    if family == "terminal_two_three_with_single":
        word = corner_word(n, support)
        word = replace_en_with_ne(word, n - 3)
        return replace_terminal_en_with_nn(word)
    if family == "terminal_two_one_three":
        word = corner_word(n, support)
        word = replace_en_with_ne(word, parameters[0])
        return replace_terminal_en_with_nn(word)
    if family == "terminal_three_three_singles":
        return replace_terminal_en_with_nn(corner_word(n, support))
    require(family == "terminal_three_three", reading)
    return replace_en_with_nn_at(corner_word(n, support), 2 * (n - 3) + 2)


def loss_type(losses: tuple[int, ...]) -> str:
    values = sorted((loss for loss in losses if loss), reverse=True)
    require(values and set(values) <= {1, 2, 3} and sum(values) == 7, losses)
    return "^".join(str(value) for value in values)


def reading_from_losses(
        n: int, losses: tuple[int, ...]) -> tuple[str, tuple[int, ...]]:
    """Canonical total-loss-vector inverse for every legal area-seven partition."""
    validate_order(n)
    require(len(losses) == n and sum(losses) == 7 and
            all(type(loss) is int and loss >= 0 for loss in losses), (n, losses))
    kind = loss_type(losses)
    nonzero = [(row, loss) for row, loss in enumerate(losses) if loss]
    if kind == "1^1^1^1^1^1^1":
        return "seven_corners", tuple(row for row, _loss in nonzero)
    if kind == "2^1^1^1^1^1":
        heavy = [row for row, loss in nonzero if loss == 2]
        require(len(heavy) == 1, (n, losses))
        h = heavy[0]
        require(h + 1 < n and losses[h + 1] == 1, (n, losses))
        singles = tuple(row for row, loss in nonzero
                        if loss == 1 and row != h + 1)
        return "two_one_four_singles", (h, *singles)
    if kind == "2^2^1^1^1":
        heavy = tuple(row for row, loss in nonzero if loss == 2)
        require(len(heavy) == 2, (n, losses))
        if heavy[1] == heavy[0] + 1:
            h = heavy[0]
            require(h + 2 < n and losses[h + 2] == 1, (n, losses))
            extras = tuple(row for row, loss in nonzero
                           if loss == 1 and row != h + 2)
            require(len(extras) == 2, (n, losses))
            return "two_two_one_two_singles", (h, *extras)
        h, k = heavy
        require(losses[h + 1] == losses[k + 1] == 1, (n, losses))
        extras = tuple(row for row, loss in nonzero
                       if loss == 1 and row not in (h + 1, k + 1))
        require(len(extras) == 1, (n, losses))
        return "separated_two_one_blocks_with_single", (h, k, extras[0])
    if kind == "2^2^2^1":
        heavy = tuple(row for row, loss in nonzero if loss == 2)
        singles = tuple(row for row, loss in nonzero if loss == 1)
        require(len(heavy) == 3 and len(singles) == 1 and
                heavy == (heavy[0], heavy[0] + 1, heavy[0] + 2) and
                singles == (heavy[0] + 3,), (n, losses))
        return "two_two_two_one", (heavy[0],)
    if kind == "3^2^1^1":
        three = [row for row, loss in nonzero if loss == 3]
        two = [row for row, loss in nonzero if loss == 2]
        singles = tuple(row for row, loss in nonzero if loss == 1)
        require(len(three) == len(two) == 1 and len(singles) == 2, (n, losses))
        a, b = three[0], two[0]
        if b == a + 1 and losses[a + 2] == 1:
            extras = tuple(row for row in singles if row != a + 2)
            require(len(extras) == 1, (n, losses))
            return "three_two_one_with_single", (a, extras[0])
        require(a == n - 2 and losses[n - 1] == 1, (n, losses))
        earlier = tuple(row for row in singles if row != n - 1)
        require(len(earlier) == 1, (n, losses))
        if b == n - 3:
            return "terminal_two_three_with_single", earlier
        require(losses[b + 1] == 1 and earlier == (b + 1,), (n, losses))
        return "terminal_two_one_three", (b,)
    if kind == "3^1^1^1^1":
        three = [row for row, loss in nonzero if loss == 3]
        singles = tuple(row for row, loss in nonzero if loss == 1)
        require(three == [n - 2] and len(singles) == 4 and
                singles[-1] == n - 1, (n, losses))
        return "terminal_three_three_singles", singles[:-1]
    require(kind == "3^3^1" and
            tuple(nonzero) == ((n - 3, 3), (n - 2, 3), (n - 1, 1)),
            (n, losses))
    return "terminal_three_three", ()


def area_seven_loss_partitions(n: int):
    """Stream all fitted strict partitions of area seven by unit staircase losses."""
    validate_order(n)
    staircase_rows = staircase(n)
    losses = [0] * n

    def visit(row: int, previous: int | None, remaining: int):
        if (n - row) ** 2 == remaining:
            partition = tuple(staircase_rows[i] - losses[i] for i in range(row))
            require(all(value > 0 for value in partition) and
                    all(partition[i] > partition[i + 1]
                        for i in range(len(partition) - 1)) and
                    n * n - sum(partition) == 7, (n, row, partition))
            yield partition
        if row == n:
            return
        current = staircase_rows[row]
        low = max(0, 0 if previous is None else current - previous + 1)
        high = min(remaining, current - 1)
        for loss in range(low, high + 1):
            losses[row] = loss
            yield from visit(row + 1, current - loss, remaining - loss)
        losses[row] = 0

    yield from visit(0, None, 7)


def record_from_reading(
        n: int, reading: tuple[str, tuple[int, ...]],
        check_strict_inverse: bool = False) -> dict:
    losses = losses_from_reading(n, reading)
    partition = partition_from_losses(n, losses)
    word = word_from_reading(n, reading)
    actual = path_record(word)
    require(actual["area"] == 7, (n, reading, actual))
    if check_strict_inverse:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word, (n, reading, partition))
    return {"family": reading[0], "parameters": list(reading[1]),
            "loss_type": FAMILY_LOSS_TYPES[reading[0]],
            "loss_vector": list(loss_vector(n, losses)),
            "strict_partition": list(partition), "word": word,
            "area": actual["area"],
            "descent_positions": list(actual["descent_positions"]),
            "strict_inverse_checked": check_strict_inverse}


def family_count(n: int, family: str) -> int:
    """Exact arbitrary-order raw count; every parameter gives a distinct loss vector."""
    validate_order(n)
    require(family in FAMILIES, family)
    if family == "seven_corners":
        return safe_binomial(n, 7)
    if family == "two_one_four_singles":
        return (n - 1) * safe_binomial(n - 2, 4) if n >= 6 else 0
    if family == "separated_two_one_blocks_with_single":
        return (n - 4) * safe_binomial(n - 2, 2) if n >= 5 else 0
    if family == "two_two_one_two_singles":
        return (n - 2) * safe_binomial(n - 3, 2) if n >= 5 else 0
    if family == "two_two_two_one":
        return n - 3 if n >= 4 else 0
    if family == "three_two_one_with_single":
        return (n - 2) * (n - 3) if n >= 4 else 0
    if family in ("terminal_two_three_with_single", "terminal_two_one_three"):
        return n - 3 if n >= 4 else 0
    if family == "terminal_three_three_singles":
        return safe_binomial(n - 2, 3)
    return int(n >= 3)


def family_counts(n: int) -> dict[str, int]:
    return {family: family_count(n, family) for family in FAMILIES}


def area_seven_path_count(n: int) -> int:
    """P_7(n), including safe vanishing conventions below the minimal orders."""
    return sum(family_counts(n).values())


def representative_reading(
        n: int, family: str) -> tuple[str, tuple[int, ...]] | None:
    validate_order(n)
    require(family in FAMILIES, family)
    if family_count(n, family) == 0:
        return None
    parameters = {
        "seven_corners": (0, 1, 2, 3, 4, 5, 6),
        "two_one_four_singles": (0, 2, 3, 4, 5),
        "separated_two_one_blocks_with_single": (0, 2, 4),
        "two_two_one_two_singles": (0, 3, 4),
        "two_two_two_one": (0,),
        "three_two_one_with_single": (0, 3),
        "terminal_two_three_with_single": (0,),
        "terminal_two_one_three": (0,),
        "terminal_three_three_singles": (0, 1, 2),
        "terminal_three_three": (),
    }[family]
    reading = (family, parameters)
    losses_from_reading(n, reading)
    return reading


def _collision_example(n: int, signature: tuple[int, ...],
                       readings: list[tuple[str, tuple[int, ...]]]) -> dict:
    rows = [record_from_reading(n, reading, True) for reading in readings]
    require(len({row["word"] for row in rows}) == len(rows) == len(readings) and
            all(tuple(row["descent_positions"]) == signature for row in rows),
            (n, signature, readings))
    return {"descent_positions": list(signature), "fiber_size": len(rows),
            "readings": [{"family": reading[0], "parameters": list(reading[1])}
                         for reading in readings],
            "words": [row["word"] for row in rows],
            "strict_inverse_checked_for_every_member": True}


@functools.lru_cache(maxsize=None)
def complete_census(n: int, include_collisions: bool) -> dict:
    """Exact finite census; collision fields exist only when include_collisions=True."""
    require(n in COMPLETE_COUNT_CENSUS_ORDERS and type(include_collisions) is bool,
            (n, include_collisions))
    require(not include_collisions or n in COMPLETE_COLLISION_CENSUS_ORDERS, n)
    path_count = 0
    losses_seen = collections.Counter()
    families_seen = collections.Counter()
    fibers = ({} if include_collisions else None)
    staircase_rows = staircase(n)
    for partition in area_seven_loss_partitions(n):
        losses = tuple(staircase_rows[row] -
                       (partition[row] if row < len(partition) else 0)
                       for row in range(n))
        reading = reading_from_losses(n, losses)
        require(loss_vector(n, losses_from_reading(n, reading)) == losses,
                (n, partition, reading))
        record = record_from_reading(n, reading, False)
        require(tuple(record["strict_partition"]) == partition,
                (n, partition, reading))
        path_count += 1
        kind = loss_type(losses)
        losses_seen[kind] += 1
        families_seen[reading[0]] += 1
        if fibers is not None:
            signature = tuple(record["descent_positions"])
            fibers.setdefault(signature, []).append(reading)
    require(path_count == EXPECTED_PATH_COUNTS[n] == area_seven_path_count(n),
            (n, path_count, area_seven_path_count(n)))
    require(dict(families_seen) == {key: value for key, value in family_counts(n).items()
                                    if value}, (n, families_seen, family_counts(n)))
    result = {
        "order": n, "complete_area_seven_actual_path_count": path_count,
        "strict_partition_path_bijection_used": True,
        "full_ballot_path_set_enumerated": False,
        "all_loss_vectors_have_exactly_one_canonical_reading": True,
        "all_explicit_words_match_their_strict_partitions": True,
        "loss_family_path_counts": dict(sorted(losses_seen.items())),
        "geometric_family_path_counts": dict(sorted(families_seen.items())),
        "finite_evidence_not_the_arbitrary_order_proof": True,
        "full_signature_census_performed": include_collisions,
    }
    if fibers is not None:
        sizes = collections.Counter(len(members) for members in fibers.values())
        collisions = {signature: members for signature, members in fibers.items()
                      if len(members) >= 2}
        collision_family_counts = collections.Counter()
        for members in collisions.values():
            label = "+".join(sorted(reading[0] for reading in members))
            collision_family_counts[label] += 1
        examples = [_collision_example(n, signature, collisions[signature])
                    for signature in sorted(collisions)[:5]]
        key_count = len(fibers)
        result.update({
            "complete_area_seven_key_count_in_this_finite_census": key_count,
            "finite_key_deficit": path_count - key_count,
            "finite_collision_key_count": len(collisions),
            "finite_singleton_key_count": sizes[1],
            "finite_fiber_size_histogram": {str(size): sizes[size]
                                             for size in sorted(sizes)},
            "finite_maximum_fiber_size": max(sizes, default=0),
            "finite_collision_family_histogram": dict(sorted(collision_family_counts.items())),
            "first_five_collision_examples_by_signature": examples,
            "arbitrary_order_collision_classification_claimed": False,
        })
    return result


def formula_replays() -> list[dict]:
    rows = []
    for n in FORMULA_REPLAY_ORDERS:
        counts = family_counts(n)
        rows.append({"order": n, "family_counts": counts,
                     "area_seven_path_count": area_seven_path_count(n),
                     "complete_loss_partition_enumeration_performed":
                         n in COMPLETE_COUNT_CENSUS_ORDERS,
                     "strict_partition_inverse_replayed": False,
                     "formula_evaluation_not_a_new_finite_census": n > 22})
    return rows


def strict_inverse_replays() -> list[dict]:
    rows = []
    for n in STRICT_REPLAY_ORDERS:
        records = []
        for family in FAMILIES:
            reading = representative_reading(n, family)
            if reading is not None:
                records.append(record_from_reading(n, reading, True))
        rows.append({"order": n, "family_count": len(records),
                     "records": records,
                     "one_representative_per_nonempty_geometric_family": True,
                     "full_area_seven_fiber_enumerated": False})
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "range": "every integer order n>=1, with explicit zero conventions below each family's minimal order",
        "loss_coordinates": "lambda_i=2n-1-2i-beta_i; sum beta_i=7; strictness between two existing parts is beta_i<=beta_(i+1)+1",
        "omitted_tail": "q=n-len(lambda) has omitted staircase size q^2, hence q is 0,1,2",
        "loss_at_most_three": "for q=2 the existing loss total is three and the omitted losses are 3,1. For q=1 the existing total is six; a loss at least four either cannot occur at the last existing row n-2, whose staircase part is three, or forces a following loss at least three, already exceeding six. For q=0 the last nonzero loss is at most one, so a loss beta>=4 forces a suffix at least beta,beta-1,...,1 of size at least ten. Thus every loss is at most three",
        "seven_loss_multisets": list(LOSS_TYPES),
        "decorated_losses": "losses at most two are exactly the general decorations. They give seven corners, one heavy row with four ordinary singles, two separated (2,1) blocks with one extra single, one (2,2,1) block with two extra singles, or one contiguous (2,2,2,1) block",
        "two_two_two_one_forced_run": "with support size four and three heavy rows, each maximal heavy run needs a following ordinary support row; three heavy rows in two or more runs would require at least five support rows, so the only shape is (2,2,2,1)",
        "three_two_one_one_split": "the loss multiset 3,2,1,1 has exactly three geometries. If loss three is positive, strictness forces the following existing loss two; either the full losses contain a contiguous (3,2,1) block with one arbitrary outside single, including the case where the block ends in the omitted last row, or we are in a terminal-zero case. In the latter, loss three is at n-2: loss two is either at n-3 with one arbitrary earlier single, or forms a (2,1) block before the terminal zero. The terminal zero-tail losses 3,1 are always included in the full loss vector",
        "three_one_four_terminal": "loss three cannot be followed by an existing part because no loss at least two remains. Since a tail of length at least three has size at least nine, it must be at n-2 and begin a zero tail of length two with losses 3,1. The other three losses one are arbitrary existing singles before it",
        "three_three_one_exception": "the second loss three cannot be followed by an existing part, so it begins the size-four terminal zero tail at n-2 followed by loss one. Strictness forces the first loss three into row n-3. The explicit word replaces the internal EN at 2(n-3)+2 by NN",
        "path_bijection": "the global root-filter bijection identifies fitted strict partitions with actual shifted ballot paths and preserves area=n^2-|lambda|; all ten explicit word constructors are checked against strict inversion in the formal replays",
        "family_counts": {
            "seven_corners": "C(n,7)",
            "two_one_four_singles": "(n-1)C(n-2,4) for n>=6, else zero",
            "separated_two_one_blocks_with_single": "(n-4)C(n-2,2) for n>=5, else zero",
            "two_two_one_two_singles": "(n-2)C(n-3,2) for n>=5, else zero",
            "two_two_two_one": "n-3 for n>=4, else zero",
            "three_two_one_with_single": "(n-2)(n-3) for n>=4, else zero",
            "terminal_two_three_with_single": "n-3 for n>=4, else zero",
            "terminal_two_one_three": "n-3 for n>=4, else zero",
            "terminal_three_three_singles": "C(n-2,3)",
            "terminal_three_three": "1 for n>=3, else zero"
        },
        "total_path_count": (
            "P_7(n)=C(n,7)+(n-1)C(n-2,4)+(n-2)(n-3)(n-4)"
            "+n(n-3)+C(n-2,3)+(n-3)+1 for n>=3; P_7(1)=P_7(2)=0. "
            "The two order-two D terms have equal counts, and the three 3,2,1,1 terms sum to n(n-3)"
        ),
        "count_examples": "P_7(3)=1, P_7(8)=299, P_7(13)=6972, P_7(21)=200980, P_7(22)=280707",
        "round217_compatibility": "the seven-corner and two-one-four-single readings are exactly the Q/H inputs of the Round-217 high-even theorem; this round does not alter that theorem or its zero lower-bound increment",
        "scope_boundary": "this is a complete arbitrary-order path/loss-family and path-count theorem. It is not a complete arbitrary-order full-descent signature decoder or collision classification, and it constructs no natural area partner or actual individual second exponent"
    }


def metadata() -> dict:
    return {
        "round": 218, "section": 224, "date": "2026-12-09",
        "title": "面积七损失族完备性与任意阶路径计数",
        "fixed_key_for_finite_censuses": "K(D)=(area(D),Des(T(D))) restricted to area(D)=7",
        "independent_structure_source": "staircase-loss recurrences, omitted-tail size q^2, general decorations, three terminal loss geometries, explicit EN/NN word constructions, and the strict-partition/path bijection",
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "old_formal_witnesses_modified": False,
        "github_uploaded": False, "update_package_created": False,
        "next_round_started": False, "tentative_packaging_round": 220,
        "round217_witness_sha256": "4884933170e0eecb585bf1e6c6c7f350e65d746566d1aefdda33ecee870dfcdd",
        "independent_replay_scope": "standard-library paths, area, NE/tableau descents, strict diagrams and inverses, all ten readings, canonical loss inversion, full path counts through order 22, and full finite signature censuses through order 16"
    }


def build_analysis() -> dict:
    censuses = [complete_census(n, n in COMPLETE_COLLISION_CENSUS_ORDERS)
                for n in COMPLETE_COUNT_CENSUS_ORDERS]
    formulas = formula_replays()
    strict_replays = strict_inverse_replays()
    finite_collision_total = sum(row.get("finite_collision_key_count", 0)
                                 for row in censuses)
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "complete_area_seven_path_censuses": censuses,
        "closed_form_formula_replays": formulas,
        "one_representative_per_family_strict_inverse_replays": strict_replays,
        "summary": {
            "geometric_family_count": 10, "loss_multiset_count": 7,
            "arbitrary_order_path_classification_proved": True,
            "arbitrary_order_path_count_proved": True,
            "complete_count_census_order_range": [1, 22],
            "complete_count_census_path_total": sum(EXPECTED_PATH_COUNTS.values()),
            "full_signature_census_order_range": [1, 16],
            "full_signature_census_path_total": sum(EXPECTED_PATH_COUNTS[n]
                                                     for n in range(1, 17)),
            "finite_collision_key_total_over_all_census_orders": finite_collision_total,
            "formula_replay_count": len(formulas),
            "strict_inverse_replay_order_count": len(strict_replays),
            "arbitrary_order_collision_classification_claimed": False,
            "arbitrary_order_key_count_claimed": False,
            "round217_lower_bound_changed": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_constructed": False,
            "arbitrary_order_actual_saved_target_constructed": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }
# ROUND218_SHARED_BODY_END
# ROUND219_SHARED_BODY_START
Q = "seven_corners"
H = "two_one_four_singles"
S = "separated_two_one_blocks_with_single"
D = "two_two_one_two_singles"
U = "two_two_two_one"
A = "three_two_one_with_single"
V = "terminal_two_three_with_single"
W = "terminal_two_one_three"
T = "terminal_three_three_singles"
X = "terminal_three_three"
FAMILIES = (Q, H, S, D, U, A, V, W, T, X)
COMPLETE_CENSUS_ORDERS = tuple(range(1, 17))
FORMULA_REPLAY_ORDERS = tuple(range(1, 26)) + (50, 100, 1000)
REPRESENTATIVE_REPLAY_ORDERS = tuple(range(17, 23)) + (50, 1000)
EXPECTED_PATH_COUNTS = {
    1: 0, 2: 0, 3: 1, 4: 6, 5: 20, 6: 55, 7: 134, 8: 299,
    9: 622, 10: 1220, 11: 2275, 12: 4060, 13: 6972, 14: 11573,
    15: 18640, 16: 29225,
}
EXPECTED_NONBINARY_COUNTS = {
    1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 0, 7: 1, 8: 1,
    9: 3, 10: 7, 11: 11, 12: 12, 13: 16, 14: 20, 15: 24, 16: 28,
}
EXPECTED_MAXIMUM_FIBERS = (0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4)
EXPECTED_FINITE_COLLISION_KEYS = (0, 0, 0, 0, 0, 2, 12, 33, 66, 112, 181, 280,
                                  407, 569, 770, 1014)


def ordinary_base(n: int, rows) -> set[int]:
    """Ordinary support rows and all their nonterminal immediate successors."""
    rows = set(rows)
    require(all(type(row) is int and 0 <= row < n for row in rows), (n, rows))
    return rows | {row + 1 for row in rows if row < n - 1}


def ordinary_even(n: int, rows) -> set[int]:
    return {2 * row + 2 for row in rows if row < n - 1}


def block_token(n: int, start: int, length: int) -> set[int]:
    """The zero rows forced by one decorated block; the second may be terminal."""
    require(type(start) is int and type(length) is int and
            0 <= start and start + length <= n and length >= 2,
            (n, start, length))
    return {start} | ({start + length} if start + length < n else set())


def components_from_reading(n: int, reading) -> tuple[set[int], set[int]]:
    """Uniform odd-zero rows Z and even descents E for all ten families."""
    family, parameters = reading
    losses_from_reading(n, reading)  # validates the exact Round-218 geometry
    if family == Q:
        return ordinary_base(n, parameters), ordinary_even(n, parameters)
    if family == H:
        h = parameters[0]
        ordinary = parameters[1:]
        return (ordinary_base(n, ordinary) | block_token(n, h, 2),
                ordinary_even(n, ordinary))
    if family == S:
        h, k, extra = parameters
        return (ordinary_base(n, (extra,)) | block_token(n, h, 2) |
                block_token(n, k, 2), ordinary_even(n, (extra,)))
    if family == D:
        h = parameters[0]
        ordinary = parameters[1:]
        return (ordinary_base(n, ordinary) | block_token(n, h, 3),
                ordinary_even(n, ordinary))
    if family == U:
        return block_token(n, parameters[0], 4), set()
    if family == A:
        i, extra = parameters
        zero = set(range(i, min(i + 3, n - 1) + 1)) | {extra}
        if extra < n - 1:
            zero.add(extra + 1)
        even = {2 * i + 4}
        if extra < n - 1:
            even.add(2 * extra + 2)
        return zero, even
    if family == V:
        extra = parameters[0]
        return {n - 3, n - 1, extra, extra + 1}, {2 * extra + 2}
    if family == W:
        h = parameters[0]
        return {h, h + 2, n - 2, n - 1}, set()
    if family == T:
        singles = set(parameters)
        support = singles | {n - 2, n - 1}
        return (support | run_successors(n, tuple(sorted(support))),
                {2 * row + 2 for row in singles})
    require(family == X, reading)
    return {n - 3, n - 2, n - 1}, {2 * n - 2}


def signature_from_components(n: int, zero: set[int], even: set[int]) -> tuple[int, ...]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    require(all(type(position) is int and 1 <= position < 2 * n and
                position % 2 == 0 for position in even), even)
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(odd | even))


def signature_from_reading(n: int, reading) -> tuple[int, ...]:
    return signature_from_components(n, *components_from_reading(n, reading))


def odd_zero_rows(n: int, signature) -> list[int]:
    odd = {position for position in signature if position % 2 == 1}
    return sorted((position - 1) // 2
                  for position in set(range(1, 2 * n, 2)) - odd)


def reading_json(reading) -> dict:
    return {"family": reading[0], "parameters": list(reading[1])}


def heavy_reading(h: int, ordinary) -> tuple:
    return H, (h, *ordinary)


def separated_reading(h: int, k: int, extra: int) -> tuple:
    return S, (h, k, extra)


def _nonbinary_spec(n: int, kind: str, members) -> dict:
    members = tuple(sorted(members))
    require(len(members) >= 3 and len(set(members)) == len(members), (n, kind, members))
    signatures = {signature_from_reading(n, reading) for reading in members}
    require(len(signatures) == 1, (n, kind, members, signatures))
    signature = next(iter(signatures))
    words = {word_from_reading(n, reading) for reading in members}
    require(len(words) == len(members), (n, kind, members))
    return {"kind": kind, "signature": signature, "members": members}


@functools.lru_cache(maxsize=None)
def expected_nonbinary_specs(n: int) -> list[dict]:
    """The proved exhaustive list of fibers of size at least three."""
    validate_order(n)
    result = []

    def add(kind, members):
        result.append(_nonbinary_spec(n, kind, members))

    if n >= 7:  # S1: e=n-7, a=n-6
        a = n - 6
        extra = a - 1
        add("S1_two_separated_blocks_terminal_triangle", [
            separated_reading(a, a + 2, extra),
            separated_reading(a, a + 4, extra),
            separated_reading(a + 2, a + 4, extra),
        ])
    if n >= 9:  # S2: e=n-9, a=n-8
        a = n - 8
        extra = a - 1
        add("S2_two_separated_blocks_terminal_chain", [
            separated_reading(a, a + 4, extra),
            separated_reading(a + 2, a + 4, extra),
            separated_reading(a + 2, a + 6, extra),
        ])
        a = n - 9
        ordinary = (a, a + 3, a + 6, n - 1)
        add("HHT_unique_two_length_three_gaps", [
            (T, (a, a + 3, a + 6)),
            heavy_reading(a + 1, ordinary),
            heavy_reading(a + 4, ordinary),
        ])

    # Three internal exact gaps, without the terminal common-class candidate.
    for a in range(max(0, n - 9)):
        if n < a + 10 or n == a + 12:
            continue
        ordinary = (a, a + 3, a + 6, a + 9)
        add(f"H3_chain_at_{a}", [heavy_reading(h, ordinary)
                                  for h in (a + 1, a + 4, a + 7)])

    if n >= 10:
        a = n - 10
        geometries = (
            ((a, a + 1, a + 4, a + 7), (a + 2, a + 5, a + 8)),
            ((a, a + 3, a + 4, a + 7), (a + 1, a + 5, a + 8)),
            ((a, a + 3, a + 6, a + 7), (a + 1, a + 4, a + 8)),
        )
        for number, (ordinary, starts) in enumerate(geometries, 1):
            add(f"H3_terminal_three_runs_{number}",
                [heavy_reading(h, ordinary) for h in starts])

    # Four singleton runs: exactly two of the three internal gaps equal three.
    if n >= 11:
        for position in range(3):
            for nonexact in [2] + list(range(4, n - 8)):
                a = n - 9 - nonexact
                if a < 0:
                    continue
                gaps = [3, 3, 3]
                gaps[position] = nonexact
                ordinary = [a]
                for gap in gaps:
                    ordinary.append(ordinary[-1] + gap)
                ordinary = tuple(ordinary)
                require(ordinary[-1] == n - 3, (n, position, nonexact, ordinary))
                starts = [ordinary[j] + 1 for j in range(3) if gaps[j] == 3]
                starts.append(n - 2)
                add(f"H3_terminal_four_runs_position_{position}_gap_{nonexact}",
                    [heavy_reading(h, ordinary) for h in starts])

    if n >= 12:
        a = n - 12
        ordinary = (a, a + 3, a + 6, a + 9)
        add("H4_three_exact_gaps_and_terminal", [
            heavy_reading(h, ordinary)
            for h in (a + 1, a + 4, a + 7, a + 10)
        ])

    result.sort(key=lambda row: row["signature"])
    require(len({row["signature"] for row in result}) == len(result), n)
    return result


def hhh_count(n: int) -> int:
    validate_order(n)
    if n < 10:
        return 0
    if n == 10:
        return 4
    if n == 11:
        return 8
    return 4 * n - 40


def sss_count(n: int) -> int:
    validate_order(n)
    return 0 if n < 7 else (1 if n <= 8 else 2)


def nonbinary_count(n: int) -> int:
    validate_order(n)
    if n < 7:
        return 0
    if n <= 8:
        return 1
    if n == 9:
        return 3
    if n == 10:
        return 7
    if n == 11:
        return 11
    return 4 * n - 36


def maximum_fiber_size(n: int) -> int:
    """Exact maximum, including existence at low orders and the arbitrary-order bound."""
    validate_order(n)
    if n <= 2:
        return 0
    if n <= 5:
        return 1
    if n == 6:
        return 2
    if n <= 11:
        return 3
    return 4


@functools.lru_cache(maxsize=None)
def expected_low_mixed_specs(n: int) -> list[dict]:
    """All mixed collisions below the H/T even-descent range; all are binary."""
    validate_order(n)
    result = []

    def add(kind, members):
        members = tuple(sorted(members))
        require(len(members) == 2 and members[0][0] != members[1][0], (n, kind, members))
        signatures = {signature_from_reading(n, reading) for reading in members}
        require(len(signatures) == 1, (n, kind, members, signatures))
        result.append({"kind": kind, "signature": next(iter(signatures)),
                       "members": members})

    if n >= 6:
        extra = n - 6
        add("SV", [separated_reading(n - 5, n - 3, extra), (V, (extra,))])
        h = n - 6
        add("SW", [separated_reading(h, n - 4, n - 1), (W, (h,))])
    if n >= 7:
        extra = n - 7
        add("AD_terminal_core", [
            (A, (n - 3, extra)),
            (D, (n - 6, extra, n - 2)),
        ])
        add("AD_terminal_221", [
            (A, (n - 6, extra)),
            (D, (n - 3, extra, n - 5)),
        ])
        add("DV", [(D, (n - 6, extra, n - 1)), (V, (extra,))])
    if n >= 9:
        extra = n - 9
        add("DS", [(D, (n - 6, extra, n - 1)),
                    separated_reading(n - 8, n - 3, extra)])
    result.sort(key=lambda row: row["signature"])
    require(len({row["signature"] for row in result}) == len(result), n)
    return result


def _candidate(candidates: list, n: int, reading, signature) -> None:
    try:
        actual = signature_from_reading(n, reading)
    except VerificationError:
        return
    if actual == signature:
        candidates.append(reading)


def decode_area_seven_signature(n: int, signature: list[int]) -> list[tuple]:
    """Recover every reading of an actual area-seven signature, without path enumeration.

    This finite candidate decoder replays the arbitrary-order proof.  It deliberately
    does not turn the retained binary output into a separate closed-form theorem.
    """
    validate_order(n)
    require(type(signature) is list and signature == sorted(set(signature)) and
            all(type(position) is int and 1 <= position < 2 * n
                for position in signature), (n, signature))
    signature_tuple = tuple(signature)
    even = [position for position in signature if position % 2 == 0]
    rows = [(position - 2) // 2 for position in even]
    candidates = []

    if len(even) in (6, 7) and n >= 7:
        support = list(rows)
        if len(support) == 6:
            support.append(n - 1)
        if len(support) == 7 and support == sorted(set(support)):
            _candidate(candidates, n, (Q, tuple(support)), signature_tuple)

    if len(even) in (3, 4) and n >= 6:
        ordinary = list(rows)
        if len(ordinary) == 3:
            ordinary.append(n - 1)
        if len(ordinary) == 4 and ordinary == sorted(set(ordinary)):
            for h in range(n - 1):
                if not {h, h + 1} & set(ordinary):
                    _candidate(candidates, n, heavy_reading(h, ordinary), signature_tuple)

    if len(even) == 3 and n >= 5:
        if len(rows) == 3 and rows == sorted(set(rows)) and rows[-1] <= n - 3:
            _candidate(candidates, n, (T, tuple(rows)), signature_tuple)

    if len(even) <= 1 and n >= 5:
        extra = n - 1 if not even else rows[0]
        if 0 <= extra < n:
            for h in range(n - 1):
                for k in range(h + 2, n - 1):
                    if extra not in (h, h + 1, k, k + 1):
                        _candidate(candidates, n, separated_reading(h, k, extra),
                                   signature_tuple)

    if len(even) in (1, 2) and n >= 5:
        ordinary = list(rows)
        if len(ordinary) == 1:
            ordinary.append(n - 1)
        if len(ordinary) == 2 and ordinary == sorted(set(ordinary)):
            for h in range(n - 2):
                if not {h, h + 1, h + 2} & set(ordinary):
                    _candidate(candidates, n, (D, (h, *ordinary)), signature_tuple)

    if len(even) == 1 and n >= 4:
        i = (even[0] - 4) // 2
        _candidate(candidates, n, (A, (i, n - 1)), signature_tuple)
    elif len(even) == 2 and n >= 4:
        for first, second in (rows, rows[::-1]):
            i, extra = first - 1, second
            if (0 <= i <= n - 3 and 0 <= extra < n and
                    extra not in (i, i + 1, i + 2)):
                _candidate(candidates, n, (A, (i, extra)), signature_tuple)

    if len(even) == 1 and n >= 4:
        extra = rows[0]
        if 0 <= extra <= n - 4:
            _candidate(candidates, n, (V, (extra,)), signature_tuple)
        _candidate(candidates, n, (X, ()), signature_tuple)

    if not even:
        for i in range(max(0, n - 3)):
            _candidate(candidates, n, (U, (i,)), signature_tuple)
        for h in range(max(0, n - 3)):
            _candidate(candidates, n, (W, (h,)), signature_tuple)

    result = sorted(set(candidates))
    require(result, (n, signature, "not an area-seven signature"))
    require(len(result) <= 4, (n, signature, result))
    if len(result) >= 3:
        expected = [spec for spec in expected_nonbinary_specs(n)
                    if spec["signature"] == signature_tuple]
        require(len(expected) == 1 and list(expected[0]["members"]) == result,
                (n, signature, result, expected))
    return result


def fiber_record(n: int, spec: dict, check_strict_inverse: bool = False) -> dict:
    records = [record_from_reading(n, reading, check_strict_inverse)
               for reading in spec["members"]]
    signature = spec["signature"]
    require(all(tuple(record["descent_positions"]) == signature and
                signature_from_reading(n, spec["members"][j]) == signature
                for j, record in enumerate(records)), (n, spec))
    require(len({record["word"] for record in records}) == len(records), (n, spec))
    zero, even = components_from_reading(n, spec["members"][0])
    return {
        "kind": spec["kind"], "descent_positions": list(signature),
        "odd_zero_rows": sorted(zero), "even_descent_positions": sorted(even),
        "fiber_size": len(records), "readings": [reading_json(r) for r in spec["members"]],
        "words": [record["word"] for record in records],
        "strict_inverse_checked_for_every_member": check_strict_inverse,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def expected_nonbinary_fibers(n: int, check_strict_inverse: bool = False) -> list[dict]:
    return [fiber_record(n, spec, check_strict_inverse)
            for spec in expected_nonbinary_specs(n)]


def expected_low_mixed_fibers(n: int, check_strict_inverse: bool = False) -> list[dict]:
    return [fiber_record(n, spec, check_strict_inverse)
            for spec in expected_low_mixed_specs(n)]


def fiber_projection(spec: dict) -> dict:
    return {"kind": spec["kind"], "descent_positions": list(spec["signature"]),
            "fiber_size": len(spec["members"]),
            "readings": [reading_json(reading) for reading in spec["members"]]}


@functools.lru_cache(maxsize=None)
def complete_census(n: int) -> dict:
    """Complete finite area-seven census, separated from the arbitrary-order proof."""
    require(n in COMPLETE_CENSUS_ORDERS, n)
    staircase_rows = staircase(n)
    fibers = {}
    for partition in area_seven_loss_partitions(n):
        losses = tuple(staircase_rows[i] - (partition[i] if i < len(partition) else 0)
                       for i in range(n))
        reading = reading_from_losses(n, losses)
        record = record_from_reading(n, reading, False)
        require(tuple(record["strict_partition"]) == partition, (n, reading))
        signature = tuple(record["descent_positions"])
        require(signature == signature_from_reading(n, reading), (n, reading))
        fibers.setdefault(signature, []).append(reading)
    path_count = sum(map(len, fibers.values()))
    require(path_count == EXPECTED_PATH_COUNTS[n], (n, path_count))
    collisions = {signature: sorted(members) for signature, members in fibers.items()
                  if len(members) >= 2}
    for signature, members in collisions.items():
        require(decode_area_seven_signature(n, list(signature)) == members,
                (n, signature, members))

    expected_nonbinary = expected_nonbinary_specs(n)
    expected_by_signature = {spec["signature"]: spec for spec in expected_nonbinary}
    actual_nonbinary = {signature: members for signature, members in collisions.items()
                        if len(members) >= 3}
    require(set(actual_nonbinary) == set(expected_by_signature), n)
    for signature, members in actual_nonbinary.items():
        require(list(expected_by_signature[signature]["members"]) == members,
                (n, signature, members))

    actual_low_mixed = {}
    for signature, members in collisions.items():
        families = {reading[0] for reading in members}
        if (len(members) == 2 and len(families) == 2 and not families <= {H, T}):
            actual_low_mixed[signature] = members
    expected_low = expected_low_mixed_specs(n)
    require(set(actual_low_mixed) == {spec["signature"] for spec in expected_low}, n)
    for spec in expected_low:
        require(actual_low_mixed[spec["signature"]] == list(spec["members"]), (n, spec))

    key_count = len(fibers)
    collision_count = len(collisions)
    require(collision_count == EXPECTED_FINITE_COLLISION_KEYS[n - 1], n)
    sizes = collections.Counter(len(members) for members in fibers.values())
    maximum = max(sizes, default=0)
    require(maximum == EXPECTED_MAXIMUM_FIBERS[n - 1] == maximum_fiber_size(n), n)
    return {
        "order": n, "complete_area_seven_actual_path_count": path_count,
        "complete_area_seven_key_count_in_this_finite_census": key_count,
        "finite_collision_key_count": collision_count,
        "finite_key_deficit": path_count - key_count,
        "finite_fiber_size_histogram": {str(size): sizes[size] for size in sorted(sizes)},
        "finite_maximum_fiber_size": maximum,
        "finite_nonbinary_key_count": len(actual_nonbinary),
        "finite_low_mixed_binary_key_count": len(actual_low_mixed),
        "nonbinary_fibers": expected_nonbinary_fibers(n, True),
        "low_mixed_binary_fibers": expected_low_mixed_fibers(n, True),
        "every_collision_signature_decoded_exactly_in_this_finite_census": True,
        "finite_evidence_not_the_arbitrary_order_proof": True,
        "all_binary_fibers_classified_at_arbitrary_order": False,
    }


def formula_replay(n: int) -> dict:
    """Replay all nonbinary formulas, without enumerating the complete area-seven fiber."""
    validate_order(n)
    specs = expected_nonbinary_specs(n)
    hhh = sum(len(spec["members"]) == 3 and
              all(reading[0] == H for reading in spec["members"]) for spec in specs)
    sss = sum(all(reading[0] == S for reading in spec["members"]) for spec in specs)
    hht = sum({reading[0] for reading in spec["members"]} == {H, T} for spec in specs)
    hhhh = sum(len(spec["members"]) == 4 for spec in specs)
    require(len(specs) == nonbinary_count(n), (n, len(specs), nonbinary_count(n)))
    require((hhh, sss, hht, hhhh) ==
            (hhh_count(n), sss_count(n), int(n >= 9), int(n >= 12)), n)
    low = expected_low_mixed_specs(n)
    sizes = collections.Counter(len(spec["members"]) for spec in specs)
    return {
        "order": n, "arithmetic_nonbinary_key_count": len(specs),
        "HHH_key_count": hhh, "SSS_key_count": sss, "HHT_key_count": hht,
        "HHHH_key_count": hhhh,
        "nonbinary_fiber_size_histogram": {str(size): sizes[size] for size in sorted(sizes)},
        "low_mixed_binary_key_count": len(low),
        "arithmetic_maximum_fiber_size": maximum_fiber_size(n),
        "complete_area_seven_fiber_enumerated": False,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
        "total_key_count_computed": False,
    }


def representative_replay(n: int) -> dict:
    """Explicit actual words for every template mechanism at selected higher orders."""
    require(n in REPRESENTATIVE_REPLAY_ORDERS, n)
    specs = expected_nonbinary_specs(n)
    selected = [spec for spec in specs if
                spec["kind"].startswith(("S1_", "S2_", "HHT_", "H4_")) or
                spec["kind"].startswith("H3_terminal_three_runs_")]
    chains = [spec for spec in specs if spec["kind"].startswith("H3_chain_")]
    selected += ([chains[0], chains[-1]] if len(chains) > 1 else chains)
    for position in range(3):
        rows = [spec for spec in specs if
                spec["kind"].startswith(f"H3_terminal_four_runs_position_{position}_")]
        selected += ([rows[0], rows[-1]] if len(rows) > 1 else rows)
    selected = list({spec["signature"]: spec for spec in selected}.values())
    selected.sort(key=lambda spec: spec["signature"])
    strict = n <= 22
    nonbinary = [fiber_record(n, spec, strict) for spec in selected]
    low = [fiber_record(n, spec, strict) for spec in expected_low_mixed_specs(n)]
    for row in nonbinary + low:
        decoded = decode_area_seven_signature(n, row["descent_positions"])
        require([reading_json(reading) for reading in decoded] == row["readings"],
                (n, row["kind"]))
    return {
        "order": n, "arithmetic_nonbinary_key_count": nonbinary_count(n),
        "arithmetic_maximum_fiber_size": maximum_fiber_size(n),
        "selected_nonbinary_fibers": nonbinary,
        "all_six_low_mixed_binary_fibers": low,
        "selected_nonbinary_fiber_count": len(nonbinary),
        "strict_inverse_checked": strict,
        "complete_area_seven_fiber_enumerated": False,
        "all_nonbinary_fibers_entity_materialized": False,
        "high_order_replay_not_the_arbitrary_order_proof": True,
    }


def metadata() -> dict:
    return {
        "round": 219, "section": 225, "date": "2026-12-10",
        "title": "面积七非二元完整递降纤维与最大纤维四",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=7",
        "independent_structure_source": (
            "Round-218 ten-family path classification, ordinary-support successors, "
            "distance-two/three block tokens, minimal/maximal zero rows, run-gap "
            "compositions, and terminal zero-row comparisons"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "old_formal_witnesses_modified": False,
        "github_uploaded": False, "update_package_created": False,
        "next_round_started": False, "tentative_packaging_round": 220,
        "round218_witness_sha256":
            "25cb5dbb8384b844856842341327c05c9be7d5fd585de8a76750e07db902a908",
        "independent_replay_scope": (
            "standard-library paths, area and descents, strict inverses, all ten "
            "readings, uniform Z/E formulas, signature decoder, every nonbinary "
            "template, six low-mixed pair mechanisms, and complete finite censuses"
        ),
    }


def arbitrary_order_theorem() -> dict:
    return {
        "uniform_signature_formulas": (
            "Write B(O)=O union {o+1:o in O,o<n-1} and "
            "C_L(h)={h} union ({h+L} if h+L<n else the empty set).  For Q, "
            "(Z,E)=(B(R),{2r+2:r in R,r<n-1}).  H, D and U have "
            "Z=B(O) union C_L(h) with L=2,3,4 and their respective ordinary "
            "sets O; E consists of 2o+2 for nonterminal o in O.  S has "
            "Z=B({e}) union C_2(h) union C_2(k) and E={2e+2} exactly when "
            "e<n-1.  These are equivalent to the general decoration formula: "
            "if h+L already belongs to the support it is a zero row for another "
            "reason, and otherwise it is the new nonterminal run successor.  "
            "For A(i,e), Z={i,...,min(i+3,n-1)} union {e} union "
            "({e+1} if e<n-1), while E={2i+4} union ({2e+2} if e<n-1).  "
            "V(e) has Z={n-3,n-1,e,e+1}, E={2e+2}; W(h) has "
            "Z={h,h+2,n-2,n-1}, E empty; T(S) has support R=S union "
            "{n-2,n-1}, Z=R union Q(R), E={2s+2:s in S}; the unique X has "
            "Z={n-3,n-2,n-1}, E={2n-2}.  Odd positions are recovered by "
            "deleting 2z+1 for z in Z from all initial odd positions."
        ),
        "parity_separation_and_injective_families": (
            "Q has six or seven even descents and is uniquely decoded by them, "
            "including appending n-1 in the six-even case.  H has three or four, "
            "T has exactly three, and all remaining families have at most two.  "
            "T is uniquely decoded by its three even descents.  V is unique from "
            "its only even descent; W and U are unique from min Z; X is unique.  "
            "A is also unique: one even descent forces its extra row to be n-1 "
            "and fixes i; with two even descents the only alternative interchanges "
            "the core and extra readings.  If e<i, their minima are e and e-1; "
            "if e>i+2, their minima are i and i+1.  Hence the alternative is "
            "impossible.  Thus no nonbinary fiber contains Q, two T, two A, or "
            "two copies of any of V,W,U,X."
        ),
        "single_token_lemma": (
            "Fix O and compare Z=B(O) union C_L(h).  If one token adds two new "
            "elements, the common union fixes that token.  If it adds one new "
            "element x, then h=x or h=x-L, so there are at most two starts.  "
            "Consequently three colliding starts can occur only in the common "
            "class C_L(h) subset B(O), where every start gives Z=B(O).  This "
            "proves the nonbinary dichotomy without listing binary collisions."
        ),
        "H_common_class_and_run_gap_classification": (
            "For H, even descents fix all four ordinary singles O, including "
            "terminal membership n-1.  A common-class start h must lie in "
            "B(O) minus O.  Legality excludes h,h+1 from O, so h-1 ends an "
            "O-run.  For h<=n-3, h+2 cannot be a new run successor and hence "
            "must belong to O.  Internal candidates are therefore exactly gaps "
            "with two empty rows between consecutive O-runs.  There is one "
            "terminal candidate h=n-2 exactly when the last O-run ends at n-3 "
            "and n-2,n-1 are absent from O.  Each run contributes at most one "
            "candidate, so |C(O)|<=4.  Three candidates occur only as follows: "
            "(i) O={a,a+3,a+6,a+9}, n>=a+10, n!=a+12, with starts "
            "a+1,a+4,a+7; (ii) three runs of lengths (2,1,1), (1,2,1), or "
            "(1,1,2), two internal exact gaps and the terminal candidate, with "
            "a=n-10 and the three displayed O sets; (iii) four singleton runs, "
            "last row n-3, exactly two internal gaps equal to 3 and the third "
            "gap d in {2,4,5,...}.  In (iii), each choice of the nonexact gap "
            "position has indicator(n>=11)+max(0,n-12) possibilities.  Four "
            "candidates require four singleton runs, three exact gaps and the "
            "terminal candidate, hence uniquely O={a,a+3,a+6,a+9}, a=n-12, "
            "with starts a+1,a+4,a+7,a+10.  Therefore N_HHH=0 for n<10, 4 at "
            "n=10, 8 at n=11, and 4n-40 for n>=12; N_HHHH=1 for n>=12 and "
            "zero otherwise.  Noncommon H fibers have at most two members."
        ),
        "H_T_gap_three_lemma": (
            "If a T reading meets H, its three singles R and the H ordinary set "
            "O=R union {n-1} are fixed by the even descents.  Cancelling "
            "B(R) and the terminal zero row reduces equality to comparing the H "
            "token with the additional terminal row n-2.  If max R<n-3, the "
            "only possible start is n-4, so at most one H member.  If max R=n-3, "
            "the terminal H start n-2 is illegal because n-1 belongs to O; every "
            "H member instead corresponds exactly to a gap of three between "
            "consecutive rows of R, with start left+1=right-2.  Three rows have "
            "only two such gaps, and both occur exactly for R={a,a+3,a+6}, "
            "a=n-9.  This gives the unique HHT fiber with H starts a+1,a+4 and "
            "ordinary rows a,a+3,a+6,n-1.  It exists exactly for n>=9.  Other "
            "H--T collisions may be binary; no claim that this is the only H--T "
            "binary template is made."
        ),
        "S_two_token_classification": (
            "Even descents fix e, including e=n-1 in the zero-even case.  Put "
            "B=B({e}) and compare unions B union C_2(h) union C_2(k), where "
            "h+2<=k.  If every first start is left of e, min Z fixes h; if one "
            "is left and another right, the minima differ.  Fixing either token "
            "leaves a one-token comparison, and the four-point base admits at "
            "most two completions.  Thus three members require e<h for every "
            "member, hence e<=n-6 and max Z>e+1.  The largest token row fixes "
            "k unless max Z=n-2, when the only possibilities are k=n-4 and "
            "k=n-2.  Three members need both.  Comparing the terminal token "
            "{n-2} with the nonterminal token {n-4,n-2} forces a terminal-first "
            "start n-4 or n-6.  The first alternative gives e=n-7 and the three "
            "(h,k) pairs (a,a+2),(a,a+4),(a+2,a+4), a=n-6.  The second gives "
            "either only a binary fiber, or e=n-9 and the three pairs "
            "(a,a+4),(a+2,a+4),(a+2,a+6), a=n-8.  These are respectively S1 "
            "for n>=7 and S2 for n>=9.  There are no other SSS fibers and no "
            "S fiber of size four.  Their common signatures contain no n-1 zero "
            "row, whereas every possible one-even other-family candidate has "
            "such a row, so both triples are pure S."
        ),
        "low_family_mixed_collision_table": (
            "Direct parity and zero-row comparisons give the complete mixed "
            "table below the H/T range.  U is isolated: its at most two zero "
            "rows cannot equal the three or more rows of terminal S or W.  X is "
            "isolated: its even descent 2n-2 is unavailable to legal one-even A "
            "or V, would force S to have e=n-1, and forces D to have ordinary "
            "rows n-2,n-1, whose token comparison is incompatible with Z_X.  "
            "V meets only S(e=n-6;h=n-5,k=n-3) and D(h=n-6;O={n-7,n-1}); "
            "A never meets V or S.  W meets only S(h=n-6,k=n-4,e=n-1).  "
            "A meets D in exactly two ways: A(n-3,n-7) with "
            "D(n-6;{n-7,n-2}), and A(n-6,n-7) with D(n-3;{n-7,n-5}).  "
            "D meets S only as D(n-6;{n-9,n-1}) with S(n-8,n-3;n-9).  "
            "The displayed minima, forced n-1/n-2 rows, and one-token "
            "comparisons prove uniqueness of the other member in every mixed "
            "pair.  Hence no DD or SS pair can absorb a third low-family path. "
            "D itself has only two ordinary rows, so its common class has at "
            "most two starts; therefore no DDD fiber exists."
        ),
        "nonbinary_classification_and_exact_maximum": (
            "Every area-seven signature fiber has at most four paths.  Its size "
            "is at least three exactly for the explicit HHH, HHHH, SSS and HHT "
            "templates above.  The total number N_{>=3}(n) is 0 for n<7, 1 for "
            "n=7,8, 3 for n=9, 7 for n=10, 11 for n=11, and 4n-36 for n>=12.  "
            "The exact maximum area-seven fiber size is 0 for n=1,2, 1 for "
            "n=3,4,5, 2 for n=6, 3 for n=7,...,11, and 4 for every n>=12.  "
            "The uniform bound and all cases n>=6 follow from the symbolic proof "
            "and displayed templates; the three fixed orders n=3,4,5 use their "
            "complete finite censuses to exclude binary fibers.  Existence at six "
            "comes from SV/SW and at higher ranges from the nonbinary templates."
        ),
        "scope_boundary": (
            "This is a complete arbitrary-order classification only of fibers of "
            "size at least three, together with the low-family mixed pairs needed "
            "for its proof.  It does not classify all H-H, S-S, D-D, H-T or other "
            "binary fibers and gives no total area-seven key-count or key-deficit "
            "formula.  It constructs no natural area partner, actual individual "
            "second exponent, arbitrary-order saved target, or target decomposition."
        ),
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "all_binary_fibers_classified": False,
        "total_key_count_formula_claimed": False,
        "round217_lower_bound_changed": False,
        "original_problem_solved": False,
    }


def build_analysis() -> dict:
    finite = [complete_census(n) for n in COMPLETE_CENSUS_ORDERS]
    formulas = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    representatives = [representative_replay(n) for n in REPRESENTATIVE_REPLAY_ORDERS]
    require(sum(row["complete_area_seven_actual_path_count"] for row in finite) == 75102,
            "finite path total")
    require(sum(row["finite_collision_key_count"] for row in finite) == 3446,
            "finite collision-key total")
    require(sum(row["finite_nonbinary_key_count"] for row in finite) == 123,
            "finite nonbinary-key total")
    require(sum(row["finite_low_mixed_binary_key_count"] for row in finite) == 60,
            "finite low-mixed-key total")
    require(sum(len(row["nonbinary_fibers"]) for row in finite) == 123,
            "finite retained nonbinary-fiber total")
    require([row["arithmetic_nonbinary_key_count"] for row in formulas[:16]] ==
            [EXPECTED_NONBINARY_COUNTS[n] for n in range(1, 17)],
            "formula/nonbinary finite-count mismatch")
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "complete_finite_censuses": finite,
        "closed_form_nonbinary_replays": formulas,
        "higher_order_representative_replays": representatives,
        "summary": {
            "arbitrary_order_nonbinary_classification_proved": True,
            "arbitrary_order_maximum_fiber_size_proved": True,
            "nonbinary_key_count_formula": (
                "0 (n<7); 1 (n=7,8); 3 (n=9); 7 (n=10); 11 (n=11); "
                "4n-36 (n>=12)"
            ),
            "HHH_key_count_formula": "0 (n<10); 4 (n=10); 8 (n=11); 4n-40 (n>=12)",
            "SSS_key_count_formula": "0 (n<7); 1 (n=7,8); 2 (n>=9)",
            "HHT_key_count_formula": "1 exactly for n>=9",
            "HHHH_key_count_formula": "1 exactly for n>=12",
            "exact_maximum_fiber_size": (
                "0 (n=1,2); 1 (n=3,4,5); 2 (n=6); 3 (7<=n<=11); 4 (n>=12)"
            ),
            "complete_census_order_range": [1, 16],
            "complete_census_path_total": 75102,
            "finite_collision_key_total": 3446,
            "finite_nonbinary_key_total": 123,
            "finite_nonbinary_path_total": sum(
                sum(fiber["fiber_size"] for fiber in row["nonbinary_fibers"])
                for row in finite),
            "finite_low_mixed_binary_key_total": 60,
            "formula_replay_count": len(formulas),
            "higher_order_representative_replay_count": len(representatives),
            "higher_order_selected_nonbinary_fiber_total": sum(
                row["selected_nonbinary_fiber_count"] for row in representatives),
            "arbitrary_order_all_binary_collisions_classified": False,
            "arbitrary_order_total_key_count_formula_claimed": False,
            "round217_lower_bound_changed": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_constructed": False,
            "arbitrary_order_actual_saved_target_constructed": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_proof": (
                "The Z/E formulas, parity separation, single-token lemma, H run-gap "
                "classification, H-T gap-three lemma, S minimal/maximal-token "
                "classification, and low mixed table prove the nonbinary "
                "classification and uniform four-path bound without a finite "
                "census premise.  Only the exact singleton maxima at the three "
                "fixed orders n=3,4,5 use complete finite binary exclusion; "
                "candidate decoder assertions never replace the symbolic proof."
            ),
            "finite_computation": (
                "Orders one through sixteen enumerate all 75102 area-seven paths, "
                "decode every collision signature, and compare all 123 nonbinary "
                "keys and 60 low mixed binary keys with the templates.  These are "
                "finite checks only; binary collision totals are retained from the "
                "same census but no arbitrary-order binary count is inferred."
            ),
            "formula_and_high_order_replay": (
                "All template counts and distinct signatures are replayed through "
                "order twenty-five and at orders fifty, one hundred, and one "
                "thousand.  Selected higher-order actual words and strict inverses "
                "do not entity-materialize all linearly many nonbinary fibers or "
                "the much larger complete area-seven fiber."
            ),
            "original_problem": (
                "The maximum-fiber theorem measures information loss of this fixed "
                "key at area seven only.  It neither constructs nor excludes a "
                "natural area partner elsewhere; the original problem remains open."
            ),
        },
    }
# ROUND219_SHARED_BODY_END

# Round-219 entry points retained before Round-220 definitions replace generic names.
r219_expected_nonbinary_specs = expected_nonbinary_specs
r219_expected_low_mixed_specs = expected_low_mixed_specs
r219_decode_area_seven_signature = decode_area_seven_signature
r219_fiber_record = fiber_record
r219_fiber_projection = fiber_projection
r219_nonbinary_count = nonbinary_count
r219_hhh_count = hhh_count
r219_maximum_fiber_size = maximum_fiber_size

# ROUND220_SHARED_BODY_START
ROUND220_COMPLETE_CENSUS_ORDERS = tuple(range(1, 17))
ROUND220_FORMULA_REPLAY_ORDERS = tuple(range(1, 26)) + (50, 100, 1000)
ROUND220_REPRESENTATIVE_ORDERS = tuple(range(17, 23)) + (50, 1000)
EXPECTED_PATH_COUNTS = {
    1: 0, 2: 0, 3: 1, 4: 6, 5: 20, 6: 55, 7: 134, 8: 299,
    9: 622, 10: 1220, 11: 2275, 12: 4060, 13: 6972, 14: 11573,
    15: 18640, 16: 29225,
}
EXPECTED_BINARY_COUNTS = (
    0, 0, 0, 0, 0, 2, 11, 32, 63, 105, 170, 268, 391, 549, 746, 986,
)
EXPECTED_COLLISION_COUNTS = (
    0, 0, 0, 0, 0, 2, 12, 33, 66, 112, 181, 280, 407, 569, 770, 1014,
)
EXPECTED_KEY_COUNTS = (
    0, 0, 1, 6, 20, 53, 121, 265, 553, 1101, 2083, 3767,
    6548, 10983, 17845, 28182,
)
EXPECTED_MAXIMUM_FIBERS = (0, 0, 1, 1, 1, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4)


def _binary_spec(n: int, kind: str, members) -> dict:
    """Validate one actual two-path fiber and retain its proof-template label."""
    members = tuple(sorted(members))
    require(len(members) == 2 and len(set(members)) == 2, (n, kind, members))
    signatures = {signature_from_reading(n, reading) for reading in members}
    require(len(signatures) == 1, (n, kind, members, signatures))
    signature = next(iter(signatures))
    words = {word_from_reading(n, reading) for reading in members}
    require(len(words) == 2, (n, kind, members))
    return {"kind": kind, "signature": signature, "members": members}


def _hht_ordinary(n: int) -> tuple[int, int, int, int] | None:
    if n < 9:
        return None
    a = n - 9
    return a, a + 3, a + 6, n - 1


def _hh_specs(n: int) -> list[dict]:
    """All H--H pairs, separated into common and noncommon token classes."""
    result = []
    hht_ordinary = _hht_ordinary(n)
    for ordinary_tuple in itertools.combinations(range(n), 4):
        ordinary = tuple(ordinary_tuple)
        common_starts = [left + 1 for left, right in zip(ordinary, ordinary[1:])
                         if right - left == 3]
        if ordinary[-1] == n - 3:
            common_starts.append(n - 2)
        if len(common_starts) == 2 and ordinary != hht_ordinary:
            result.append(_binary_spec(
                n, f"HH_common_O_{'_'.join(map(str, ordinary))}",
                [heavy_reading(h, ordinary) for h in common_starts]))
        for left, right in zip(ordinary, ordinary[1:]):
            if right - left == 5:
                result.append(_binary_spec(
                    n, f"HH_internal_gap5_O_{'_'.join(map(str, ordinary))}",
                    [heavy_reading(left + 1, ordinary),
                     heavy_reading(left + 3, ordinary)]))
        if ordinary[-1] == n - 5:
            result.append(_binary_spec(
                n, f"HH_terminal_gap5_O_{'_'.join(map(str, ordinary))}",
                [heavy_reading(n - 4, ordinary), heavy_reading(n - 2, ordinary)]))
    return result


def _ss_specs(n: int) -> list[dict]:
    """The five SS pair mechanisms, deleting the two SSS subpairs in B and C."""
    result = []

    def add(kind, first, second):
        result.append(_binary_spec(n, kind, [first, second]))

    # A: the right endpoint of the second block supplies the unique new row.
    for a in range(max(0, n - 6)):
        add(f"SS_A_left_overlap_at_{a}",
            separated_reading(a, a + 2, a + 6),
            separated_reading(a, a + 4, a + 6))

    # B: different first blocks e+1/e+3, one common second block e+5.
    for extra in range(max(0, n - 6)):
        if extra in (n - 7, n - 9):
            continue
        add(f"SS_B_right_first_overlap_extra_{extra}",
            separated_reading(extra + 1, extra + 5, extra),
            separated_reading(extra + 3, extra + 5, extra))

    # C: common first block n-6, overlapping terminal second blocks.
    for extra in range(max(0, n - 6)):
        if extra in (n - 7, n - 9):
            continue
        add(f"SS_C_terminal_second_overlap_extra_{extra}",
            separated_reading(n - 6, n - 4, extra),
            separated_reading(n - 6, n - 2, extra))

    # D: the extra singleton is n-5, forcing the same terminal second overlap.
    if n >= 6:
        extra = n - 5
        for h in range(max(0, n - 6)):
            add(f"SS_D_terminal_extra_first_{h}",
                separated_reading(h, n - 4, extra),
                separated_reading(h, n - 2, extra))

    # E: the unique two-token common class.
    if n >= 7:
        add("SS_E_terminal_common_class",
            separated_reading(n - 7, n - 5, n - 3),
            separated_reading(n - 7, n - 2, n - 3))
    return result


def _dd_specs(n: int) -> list[dict]:
    """One common class, internal gap seven, and terminal gap seven."""
    result = []
    if n >= 8:
        ordinary = (n - 8, n - 4)
        result.append(_binary_spec(
            n, "DD_common", [(D, (n - 7, *ordinary)), (D, (n - 3, *ordinary))]))
        for a in range(n - 7):
            ordinary = (a, a + 7)
            result.append(_binary_spec(
                n, f"DD_internal_gap7_at_{a}",
                [(D, (a + 1, *ordinary)), (D, (a + 4, *ordinary))]))
            ordinary = (a, n - 7)
            result.append(_binary_spec(
                n, f"DD_terminal_gap7_other_{a}",
                [(D, (n - 6, *ordinary)), (D, (n - 3, *ordinary))]))
    return result


def _ht_specs(n: int) -> list[dict]:
    """All H--T binary pairs, excluding the two H members of the unique HHT triple."""
    result = []

    def add(kind, t_reading, h_start):
        ordinary = (*t_reading[1], n - 1)
        result.append(_binary_spec(n, kind, [t_reading, heavy_reading(h_start, ordinary)]))

    # A: max R=n-5 and the terminal zero row n-2 is the H token start n-4.
    if n >= 5:
        for first, second in itertools.combinations(range(max(0, n - 5)), 2):
            rows = (first, second, n - 5)
            add(f"HT_A_terminal_start_R_{'_'.join(map(str, rows))}",
                (T, rows), n - 4)
    if n >= 7:
        # B and C: exactly one gap three in R; a=n-9 is the HHT triple.
        for a in range(n - 6):
            if a == n - 9:
                continue
            rows = (a, a + 3, n - 3)
            add(f"HT_B_left_gap3_at_{a}", (T, rows), a + 1)
            rows = (a, n - 6, n - 3)
            add(f"HT_C_right_gap3_other_{a}", (T, rows), n - 5)
    return result


@functools.lru_cache(maxsize=None)
def expected_binary_specs(n: int) -> list[dict]:
    """The proved exhaustive list of all area-seven fibers of size exactly two."""
    validate_order(n)
    result = _hh_specs(n) + _ss_specs(n) + _dd_specs(n) + _ht_specs(n)
    result.extend(r219_expected_low_mixed_specs(n))
    result.sort(key=lambda row: row["signature"])
    signatures = [row["signature"] for row in result]
    require(len(set(signatures)) == len(signatures),
            (n, "duplicate binary templates", len(signatures)))
    nonbinary_signatures = {row["signature"] for row in r219_expected_nonbinary_specs(n)}
    require(not nonbinary_signatures.intersection(signatures),
            (n, "binary/nonbinary template overlap"))
    require(len(result) == binary_key_count(n),
            (n, len(result), binary_key_count(n)))
    return result


@functools.lru_cache(maxsize=None)
def expected_collision_specs(n: int) -> list[dict]:
    """All binary and nonbinary templates, disjoint and sorted by full signature."""
    result = expected_binary_specs(n) + r219_expected_nonbinary_specs(n)
    result.sort(key=lambda row: row["signature"])
    require(len({row["signature"] for row in result}) == len(result), n)
    return result


def hh_noncommon_count(n: int) -> int:
    validate_order(n)
    if n < 8:
        return 0
    return 2 * (n - 5) * (n - 6) * (n - 7) // 3


def hh_marked_candidate_pair_count(n: int) -> int:
    """All pairs of common H starts, including pairs inside larger fibers."""
    validate_order(n)
    return 3 * max(n - 6, 0) * max(n - 7, 0)


def hh_common_binary_count(n: int) -> int:
    validate_order(n)
    return (hh_marked_candidate_pair_count(n)
            - 3 * r219_hhh_count(n) - 6 * int(n >= 12) - int(n >= 9))


def hh_binary_count(n: int) -> int:
    return hh_noncommon_count(n) + hh_common_binary_count(n)


def ss_binary_count(n: int) -> int:
    validate_order(n)
    return 4 * max(n - 6, 0) - int(n >= 7) - 2 * int(n >= 9)


def dd_binary_count(n: int) -> int:
    validate_order(n)
    return 2 * n - 13 if n >= 8 else 0


def ht_binary_count(n: int) -> int:
    validate_order(n)
    return (math.comb(n - 5, 2) if n >= 7 else 0) + 2 * max(n - 6, 0) - 2 * int(n >= 9)


def low_mixed_binary_count(n: int) -> int:
    validate_order(n)
    if n < 6:
        return 0
    if n == 6:
        return 2
    if n in (7, 8):
        return 5
    return 6


def binary_key_count(n: int) -> int:
    """Exact number of area-seven two-path fibers, for every n>=1."""
    validate_order(n)
    return (hh_binary_count(n) + ss_binary_count(n) + dd_binary_count(n)
            + ht_binary_count(n) + low_mixed_binary_count(n))


def collision_key_count(n: int) -> int:
    return binary_key_count(n) + r219_nonbinary_count(n)


def key_deficit(n: int) -> int:
    """Paths minus distinct keys: binary loses one, triples two, the quadruple three."""
    return binary_key_count(n) + 2 * r219_nonbinary_count(n) + int(n >= 12)


def total_key_count(n: int) -> int:
    """Exact number of distinct (area,Des) keys on the area-seven path set."""
    return area_seven_path_count(n) - key_deficit(n)


def _finite_count_checks(n: int) -> None:
    if n <= 16:
        index = n - 1
        require(binary_key_count(n) == EXPECTED_BINARY_COUNTS[index], n)
        require(collision_key_count(n) == EXPECTED_COLLISION_COUNTS[index], n)
        require(total_key_count(n) == EXPECTED_KEY_COUNTS[index], n)


def _binary_family_counts_from_specs(specs) -> dict:
    result = {"HH": 0, "SS": 0, "DD": 0, "HT": 0, "low_mixed": 0}
    for spec in specs:
        kind = spec["kind"]
        if kind.startswith("HH_"):
            result["HH"] += 1
        elif kind.startswith("SS_"):
            result["SS"] += 1
        elif kind.startswith("DD_"):
            result["DD"] += 1
        elif kind.startswith("HT_"):
            result["HT"] += 1
        else:
            require(kind in ("SV", "SW", "AD_terminal_core", "AD_terminal_221", "DV", "DS"),
                    spec)
            result["low_mixed"] += 1
    return result


@functools.lru_cache(maxsize=None)
def complete_census(n: int) -> dict:
    """A complete finite path census, kept strictly separate from the proof."""
    require(n in ROUND220_COMPLETE_CENSUS_ORDERS, n)
    staircase_rows = staircase(n)
    fibers = {}
    for partition in area_seven_loss_partitions(n):
        losses = tuple(staircase_rows[i] - (partition[i] if i < len(partition) else 0)
                       for i in range(n))
        reading = reading_from_losses(n, losses)
        record = record_from_reading(n, reading, False)
        require(tuple(record["strict_partition"]) == partition, (n, reading))
        signature = tuple(record["descent_positions"])
        require(signature == signature_from_reading(n, reading), (n, reading))
        fibers.setdefault(signature, []).append(reading)
    path_count = sum(map(len, fibers.values()))
    require(path_count == EXPECTED_PATH_COUNTS[n] == area_seven_path_count(n), n)
    collisions = {signature: sorted(members) for signature, members in fibers.items()
                  if len(members) >= 2}
    for signature, members in collisions.items():
        require(r219_decode_area_seven_signature(n, list(signature)) == members,
                (n, signature, members))

    expected = expected_collision_specs(n)
    expected_by_signature = {spec["signature"]: spec for spec in expected}
    require(set(collisions) == set(expected_by_signature), n)
    for signature, members in collisions.items():
        require(list(expected_by_signature[signature]["members"]) == members,
                (n, signature, members))
    actual_binary = {signature: members for signature, members in collisions.items()
                     if len(members) == 2}
    require(set(actual_binary) == {row["signature"] for row in expected_binary_specs(n)}, n)
    actual_nonbinary = {signature: members for signature, members in collisions.items()
                        if len(members) >= 3}
    require(set(actual_nonbinary) ==
            {row["signature"] for row in r219_expected_nonbinary_specs(n)}, n)

    sizes = collections.Counter(len(members) for members in fibers.values())
    maximum = max(sizes, default=0)
    require(maximum == EXPECTED_MAXIMUM_FIBERS[n - 1] == r219_maximum_fiber_size(n), n)
    require(len(fibers) == total_key_count(n), n)
    require(len(collisions) == collision_key_count(n), n)
    require(path_count - len(fibers) == key_deficit(n), n)
    binary_fibers = [r219_fiber_record(n, spec, True) for spec in expected_binary_specs(n)]
    return {
        "order": n,
        "complete_area_seven_actual_path_count": path_count,
        "complete_area_seven_key_count_in_this_finite_census": len(fibers),
        "finite_binary_key_count": len(actual_binary),
        "finite_nonbinary_key_count": len(actual_nonbinary),
        "finite_collision_key_count": len(collisions),
        "finite_key_deficit": path_count - len(fibers),
        "finite_fiber_size_histogram": {str(size): sizes[size] for size in sorted(sizes)},
        "finite_maximum_fiber_size": maximum,
        "binary_family_counts": _binary_family_counts_from_specs(expected_binary_specs(n)),
        "binary_fibers": binary_fibers,
        "nonbinary_fibers": [r219_fiber_record(n, spec, True)
                             for spec in r219_expected_nonbinary_specs(n)],
        "every_collision_signature_decoded_exactly_in_this_finite_census": True,
        "every_collision_fiber_matched_to_exactly_one_template": True,
        "finite_evidence_not_the_arbitrary_order_proof": True,
        "all_binary_fibers_classified_at_arbitrary_order": True,
    }


def formula_replay(n: int) -> dict:
    """Replay every closed form; entity-materialize templates only through order 25."""
    validate_order(n)
    _finite_count_checks(n)
    hh = hh_binary_count(n)
    ss = ss_binary_count(n)
    dd = dd_binary_count(n)
    ht = ht_binary_count(n)
    low = low_mixed_binary_count(n)
    binary = binary_key_count(n)
    nonbinary = r219_nonbinary_count(n)
    collision = collision_key_count(n)
    deficit = key_deficit(n)
    keys = total_key_count(n)
    if n >= 8:
        require(hh_noncommon_count(n) ==
                (n - 5) * math.comb(n - 6, 2) + math.comb(n - 5, 3), n)
    if n >= 12:
        require(6 * binary == 4 * n**3 - 51 * n**2 + 137 * n + 396, n)
        require(6 * collision == 4 * n**3 - 51 * n**2 + 161 * n + 180, n)
        require(6 * deficit == 4 * n**3 - 51 * n**2 + 185 * n - 30, n)
    materialized = n <= 25
    family_counts = None
    if materialized:
        specs = expected_binary_specs(n)
        family_counts = _binary_family_counts_from_specs(specs)
        require(family_counts == {"HH": hh, "SS": ss, "DD": dd, "HT": ht,
                                  "low_mixed": low}, (n, family_counts))
        require(len(expected_collision_specs(n)) == collision, n)
    return {
        "order": n,
        "arithmetic_path_count": area_seven_path_count(n),
        "HH_binary_key_count": hh,
        "HH_common_binary_key_count": hh_common_binary_count(n),
        "HH_noncommon_binary_key_count": hh_noncommon_count(n),
        "HH_marked_common_candidate_pair_count": hh_marked_candidate_pair_count(n),
        "SS_binary_key_count": ss,
        "DD_binary_key_count": dd,
        "HT_binary_key_count": ht,
        "low_mixed_binary_key_count": low,
        "arithmetic_binary_key_count": binary,
        "arithmetic_nonbinary_key_count": nonbinary,
        "arithmetic_collision_key_count": collision,
        "arithmetic_key_deficit": deficit,
        "arithmetic_total_key_count": keys,
        "binary_templates_entity_materialized": materialized,
        "materialized_binary_family_counts": family_counts,
        "complete_area_seven_fiber_enumerated": False,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
        "total_key_count_computed": True,
    }


def _first_last(values):
    values = list(values)
    if not values:
        return []
    return values[:1] + (values[-1:] if len(values) > 1 else [])


def representative_binary_specs(n: int) -> list[dict]:
    """Selected representatives of every binary mechanism, without cubic materialization."""
    require(n in ROUND220_REPRESENTATIVE_ORDERS, n)
    result = []

    def add(kind, members):
        result.append(_binary_spec(n, kind, members))

    # HH: both common variants, internal gap five, and terminal gap five.
    a = 1 if n == 9 else 0
    ordinary = (a, a + 3, a + 6, n - 1)
    starts = [left + 1 for left, right in zip(ordinary, ordinary[1:]) if right - left == 3]
    if ordinary[-1] == n - 3:
        starts.append(n - 2)
    require(len(starts) == 2 and ordinary != _hht_ordinary(n), (n, ordinary, starts))
    add(f"HH_common_O_{'_'.join(map(str, ordinary))}",
        [heavy_reading(h, ordinary) for h in starts])
    ordinary = (0, 3, n - 4, n - 3)
    starts = [left + 1 for left, right in zip(ordinary, ordinary[1:]) if right - left == 3]
    if ordinary[-1] == n - 3:
        starts.append(n - 2)
    require(len(starts) == 2 and ordinary != _hht_ordinary(n), (n, ordinary, starts))
    add(f"HH_common_O_{'_'.join(map(str, ordinary))}",
        [heavy_reading(h, ordinary) for h in starts])
    ordinary = (0, 5, n - 2, n - 1)
    add(f"HH_internal_gap5_O_{'_'.join(map(str, ordinary))}",
        [heavy_reading(1, ordinary), heavy_reading(3, ordinary)])
    ordinary = (0, 1, 2, n - 5)
    add(f"HH_terminal_gap5_O_{'_'.join(map(str, ordinary))}",
        [heavy_reading(n - 4, ordinary), heavy_reading(n - 2, ordinary)])

    # SS: first and last representative of each parametrized family, plus E.
    for a in _first_last(range(n - 6)):
        add(f"SS_A_left_overlap_at_{a}",
            [separated_reading(a, a + 2, a + 6),
             separated_reading(a, a + 4, a + 6)])
    valid_extras = [e for e in range(n - 6) if e not in (n - 7, n - 9)]
    for extra in _first_last(valid_extras):
        add(f"SS_B_right_first_overlap_extra_{extra}",
            [separated_reading(extra + 1, extra + 5, extra),
             separated_reading(extra + 3, extra + 5, extra)])
        add(f"SS_C_terminal_second_overlap_extra_{extra}",
            [separated_reading(n - 6, n - 4, extra),
             separated_reading(n - 6, n - 2, extra)])
    for h in _first_last(range(n - 6)):
        add(f"SS_D_terminal_extra_first_{h}",
            [separated_reading(h, n - 4, n - 5),
             separated_reading(h, n - 2, n - 5)])
    add("SS_E_terminal_common_class",
        [separated_reading(n - 7, n - 5, n - 3),
         separated_reading(n - 7, n - 2, n - 3)])

    # DD: common, both ends of internal gap seven, both ends of terminal gap seven.
    ordinary = (n - 8, n - 4)
    add("DD_common", [(D, (n - 7, *ordinary)), (D, (n - 3, *ordinary))])
    for a in _first_last(range(n - 7)):
        ordinary = (a, a + 7)
        add(f"DD_internal_gap7_at_{a}",
            [(D, (a + 1, *ordinary)), (D, (a + 4, *ordinary))])
        ordinary = (a, n - 7)
        add(f"DD_terminal_gap7_other_{a}",
            [(D, (n - 6, *ordinary)), (D, (n - 3, *ordinary))])

    # HT: terminal-start A and the first/last legal left/right gap-three pairs.
    pairs = list(itertools.combinations(range(n - 5), 2))
    for first, second in _first_last(pairs):
        rows = (first, second, n - 5)
        add(f"HT_A_terminal_start_R_{'_'.join(map(str, rows))}",
            [(T, rows), heavy_reading(n - 4, (*rows, n - 1))])
    legal_a = [a for a in range(n - 6) if a != n - 9]
    for a in _first_last(legal_a):
        rows = (a, a + 3, n - 3)
        add(f"HT_B_left_gap3_at_{a}",
            [(T, rows), heavy_reading(a + 1, (*rows, n - 1))])
        rows = (a, n - 6, n - 3)
        add(f"HT_C_right_gap3_other_{a}",
            [(T, rows), heavy_reading(n - 5, (*rows, n - 1))])

    result.extend(r219_expected_low_mixed_specs(n))
    unique = {spec["signature"]: spec for spec in result}
    require(len(unique) == len(result), (n, "duplicate representatives"))
    result = list(unique.values())
    result.sort(key=lambda row: row["signature"])
    return result


def representative_replay(n: int) -> dict:
    """Actual path words for selected high-order binary representatives."""
    require(n in ROUND220_REPRESENTATIVE_ORDERS, n)
    specs = representative_binary_specs(n)
    strict = n <= 22
    fibers = [r219_fiber_record(n, spec, strict) for spec in specs]
    if strict:
        for row in fibers:
            decoded = r219_decode_area_seven_signature(n, row["descent_positions"])
            require([reading_json(reading) for reading in decoded] == row["readings"],
                    (n, row["kind"]))
    return {
        "order": n,
        "arithmetic_binary_key_count": binary_key_count(n),
        "arithmetic_collision_key_count": collision_key_count(n),
        "arithmetic_total_key_count": total_key_count(n),
        "selected_binary_fibers": fibers,
        "selected_binary_fiber_count": len(fibers),
        "selected_mechanism_counts": _binary_family_counts_from_specs(specs),
        "strict_inverse_checked": strict,
        "full_decoder_checked_for_every_selected_fiber": strict,
        "complete_area_seven_fiber_enumerated": False,
        "all_binary_fibers_entity_materialized": False,
        "high_order_replay_not_the_arbitrary_order_proof": True,
    }


def metadata() -> dict:
    return {
        "round": 220, "section": 226, "date": "2026-12-10",
        "title": "面积七全部递降碰撞纤维与总键数",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=7",
        "independent_structure_source": (
            "Round-218 ten-family path classification; Round-219 uniform Z/E "
            "signatures, nonbinary templates and six low mixed pairs; new "
            "run-gap, token-difference and terminal-legality classifications"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "old_formal_witnesses_modified": False,
        "github_uploaded": False, "update_package_created": False,
        "next_round_started": False, "tentative_packaging_round": 220,
        "round219_module_sha256":
            "0c0cfe2b044b5dfaa3e90945bd092824de9a92d6119d4e11b9c821ea2f6c585f",
        "independent_replay_scope": (
            "standard-library paths, area and descents, strict inverses, all ten "
            "readings, uniform Z/E formulas, every nonbinary and binary template, "
            "all collision decodings, complete finite censuses, exact count formulas, "
            "and selected higher-order actual path words"
        ),
    }


def arbitrary_order_theorem() -> dict:
    return {
        "complete_fiber_classification": (
            "For every n>=1, the area-seven signature fibers are exactly the "
            "singletons, the binary templates HH, SS-A...SS-E, DD-common/internal/"
            "terminal, HT-A/B/C and SV/SW/AD-I/AD-II/DV/DS, and the Round-219 "
            "HHH, HHHH, S1, S2 and HHT templates.  Q,U,A,V,W,X have no same-family "
            "collision; the Round-219 parity and zero-row arguments exclude every "
            "mixed type not displayed.  The unique HHT triple is removed from the "
            "HH common pairs and from HT-B/HT-C, and S1/S2 subpairs are removed "
            "from SS-B/SS-C.  Every other collision fiber has exactly two members."
        ),
        "HH_token_classification": (
            "Even descents fix the four ordinary rows O.  Relative to B(O), two "
            "different legal C_2 starts either both belong to the common class, "
            "or have one new row x and starts x-2,x.  Common starts are exactly "
            "left+1 for an adjacent ordinary gap right-left=3, plus n-2 when "
            "max O=n-3.  A noncommon pair requires two empty rows on each side "
            "of x.  Internally this is exactly an adjacent ordinary gap five, "
            "with starts left+1,left+3.  Terminally it is exactly max O=n-5, "
            "with starts n-4,n-2.  The common pair with O={n-9,n-6,n-3,n-1} is "
            "not binary: its two H paths and the T path form the unique HHT triple."
        ),
        "HH_count_proof": (
            "Noncommon pairs split into those whose other two ordinary rows lie "
            "left of an internal gap-five pair and those with one ordinary row on "
            "each side.  Their number is (n-5)binom(n-6,2)+binom(n-5,3)= "
            "2(n-5)(n-6)(n-7)/3 for n>=8, and zero below eight.  The terminal "
            "gap-five count is the second binomial term.  If c(O) is the number "
            "of common candidates, summing binom(c(O),2) gives 3(n-6)(n-7) for "
            "n>=8.  Indeed, there are three unordered pairs of internal gap markers "
            "and three internal/terminal marker pairs.  For each fixed marker pair, "
            "the remaining start, nonmarked gaps and end slack form a composition "
            "with binom(n-6,2) solutions, so M=6binom(n-6,2)=3(n-6)(n-7).  "
            "Delete three marked pairs per "
            "HHH, six per HHHH, and the one HH subpair of HHT.  Thus N_HH= "
            "N_HH_noncommon+3(n-6)(n-7)-3N_HHH-6*1_{n>=12}-1_{n>=9}."
        ),
        "SS_fixed_first_token_table": (
            "Even descents fix the extra row e.  Put B=B({e}).  If two colliding "
            "S readings have the same first start h, legality and the one-token "
            "lemma leave exactly four possibilities.  A singleton-new-row pair "
            "with k=h+2 forces either e=h+6 (SS-A), or h+6=n (SS-C); the formal "
            "alternative e=h+5 is illegal because e lies in the second block.  "
            "A legal start k=e is impossible, while k=e+1 forces the terminal "
            "case e+5=n (SS-D).  In the common class, the only possible pair has "
            "e=h+4, e=n-3, h=n-7 and second starts n-5,n-2 (SS-E).  These are "
            "all same-first-start binary possibilities."
        ),
        "SS_different_first_token_proof": (
            "If e<h<h', equality of minima above B forces h=e+1 and h'=e+3.  "
            "The row e+5 must then occur in the first second-block token, so its "
            "start k is e+3 or e+5.  If k=e+3, the only possible different second "
            "start is terminal k'=e+5 with e+7=n, and a third legal reading "
            "(h,e+5) exists: this is an S1 subpair, not a binary fiber.  If k=e+5, "
            "equal second starts give SS-B.  A different second start forces "
            "k'=e+7 and e+9=n, and again a third legal reading (h',e+5) exists: "
            "this is an S2 subpair.  Hence every SS pair with different first "
            "starts is either SS-B or lies in S1/S2.  In SS-B and SS-C the raw "
            "ranges are e=0,...,n-7; delete e=n-7 (S1) and e=n-9 (S2)."
        ),
        "SS_count_proof": (
            "SS-A and SS-D each have n-6 pairs.  SS-B and SS-C each have raw "
            "count n-6, then lose one S1 subpair for n>=7 and one S2 subpair for "
            "n>=9.  SS-E has one pair for n>=7.  Therefore N_SS=4max(n-6,0)-"
            "1_{n>=7}-2*1_{n>=9}; equivalently 0 below seven, 3 at seven, 7 at "
            "eight, and 4n-27 for n>=9."
        ),
        "DD_token_classification_and_count": (
            "Even descents fix the two ordinary rows O.  The same one-token lemma "
            "with L=3 gives common candidates exactly for gap four, plus n-3 when "
            "max O=n-4.  The only common pair is O={n-8,n-4}, starts n-7,n-3.  "
            "A noncommon pair has starts x-3,x and two empty rows around x; "
            "internally this is O={a,a+7}, starts a+1,a+4.  Terminally max O=n-7 "
            "and starts n-6,n-3, with the other ordinary row a=0,...,n-8.  Hence "
            "N_DD=1+(n-7)+(n-7)=2n-13 for n>=8 and zero otherwise."
        ),
        "HT_classification_and_count": (
            "A T reading has three ordinary singles R; an H collision must have "
            "O=R union {n-1}.  After cancelling common zero rows, equality is a "
            "one-token comparison with the additional T row n-2.  If max R<n-3, "
            "only H start n-4 can occur, and legality plus coverage force max R=n-5; "
            "the other two rows are arbitrary below n-5, giving binom(n-5,2) pairs "
            "HT-A.  If max R=n-4 there is no legal solution.  If max R=n-3, H "
            "starts are exactly the gap-three positions of R.  One such gap gives "
            "HT-B or HT-C for a=0,...,n-7.  Two gaps occur only at a=n-9 and give "
            "the HHT triple, so delete two pairs when n>=9.  Thus N_HT="
            "binom(n-5,2)+2max(n-6,0)-2*1_{n>=9}, with out-of-range binomials zero."
        ),
        "total_key_count_and_deficit": (
            "Write B_7=N_HH+N_SS+N_DD+N_HT+N_low, where N_low is 0 below six, "
            "2 at six, 5 at seven and eight, and 6 from nine onward.  Let "
            "N_{>=3} be the Round-219 nonbinary key count.  Then C_7=B_7+N_{>=3}, "
            "Delta_7=P_7-K_7=B_7+2N_{>=3}+1_{n>=12}, because the unique "
            "quadruple contributes one further deficit beyond the triple term.  "
            "Consequently K_7=P_7-B_7-2N_{>=3}-1_{n>=12}.  For n>=12, "
            "B_7=2n^3/3-17n^2/2+137n/6+66, C_7=2n^3/3-17n^2/2+161n/6+30, "
            "and Delta_7=2n^3/3-17n^2/2+185n/6-5."
        ),
        "scope_boundary": (
            "This completes the fixed-key fiber classification and total key count "
            "at area seven only.  It does not classify other areas or general m, "
            "and constructs no natural area partner, actual individual second "
            "exponent, arbitrary-order saved target, or target decomposition.  "
            "The Round-217 construction lower bound is unchanged."
        ),
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "all_binary_fibers_classified": True,
        "all_collision_fibers_classified": True,
        "total_key_count_formula_claimed": True,
        "round217_lower_bound_changed": False,
        "original_problem_solved": False,
    }


def build_analysis() -> dict:
    finite = [complete_census(n) for n in ROUND220_COMPLETE_CENSUS_ORDERS]
    formulas = [formula_replay(n) for n in ROUND220_FORMULA_REPLAY_ORDERS]
    representatives = [representative_replay(n) for n in ROUND220_REPRESENTATIVE_ORDERS]
    require(sum(row["complete_area_seven_actual_path_count"] for row in finite) == 75102,
            "finite path total")
    require(sum(row["finite_binary_key_count"] for row in finite) == 3323,
            "finite binary-key total")
    require(sum(row["finite_nonbinary_key_count"] for row in finite) == 123,
            "finite nonbinary-key total")
    require(sum(row["finite_collision_key_count"] for row in finite) == 3446,
            "finite collision-key total")
    require(sum(row["binary_family_counts"]["low_mixed"] for row in finite) == 60,
            "finite low-mixed-key total")
    require(sum(len(row["binary_fibers"]) for row in finite) == 3323,
            "retained binary-fiber total")
    require([row["arithmetic_binary_key_count"] for row in formulas[:16]] ==
            list(EXPECTED_BINARY_COUNTS), "formula/binary finite-count mismatch")
    require([row["arithmetic_total_key_count"] for row in formulas[:16]] ==
            list(EXPECTED_KEY_COUNTS), "formula/key finite-count mismatch")
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "complete_finite_censuses": finite,
        "closed_form_all_key_replays": formulas,
        "higher_order_binary_representative_replays": representatives,
        "summary": {
            "arbitrary_order_all_binary_collisions_classified": True,
            "arbitrary_order_all_collision_fibers_classified": True,
            "arbitrary_order_total_key_count_formula_claimed": True,
            "binary_key_count_formula": (
                "sum of HH, SS, DD, HT and low-mixed formulas; for n>=12, "
                "2n^3/3-17n^2/2+137n/6+66"
            ),
            "collision_key_count_formula": (
                "B_7+N_{>=3}; for n>=12, 2n^3/3-17n^2/2+161n/6+30"
            ),
            "key_deficit_formula": (
                "B_7+2N_{>=3}+1_{n>=12}; for n>=12, "
                "2n^3/3-17n^2/2+185n/6-5"
            ),
            "total_key_count_formula": "K_7=P_7-B_7-2N_{>=3}-1_{n>=12}",
            "complete_census_order_range": [1, 16],
            "complete_census_path_total": 75102,
            "finite_binary_key_total": 3323,
            "finite_binary_path_total": sum(
                sum(fiber["fiber_size"] for fiber in row["binary_fibers"])
                for row in finite),
            "finite_nonbinary_key_total": 123,
            "finite_nonbinary_path_total": sum(
                sum(fiber["fiber_size"] for fiber in row["nonbinary_fibers"])
                for row in finite),
            "finite_collision_key_total": 3446,
            "finite_low_mixed_binary_key_total": 60,
            "finite_total_key_sum": sum(
                row["complete_area_seven_key_count_in_this_finite_census"] for row in finite),
            "finite_total_key_deficit": sum(row["finite_key_deficit"] for row in finite),
            "formula_replay_count": len(formulas),
            "higher_order_representative_replay_count": len(representatives),
            "higher_order_selected_binary_fiber_total": sum(
                row["selected_binary_fiber_count"] for row in representatives),
            "round217_lower_bound_changed": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_constructed": False,
            "arbitrary_order_actual_saved_target_constructed": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_proof": (
                "The HH run-gap and one-new-row argument, SS fixed-first table and "
                "different-first minimum argument, DD one-token argument, HT "
                "terminal/gap-three argument, and the Round-219 nonbinary and mixed "
                "classifications prove every template and every count for arbitrary n.  "
                "The HHT and S1/S2 deletions are forced by an actual third member, "
                "not inferred from a count mismatch."
            ),
            "finite_computation": (
                "Orders one through sixteen enumerate all 75102 area-seven paths, "
                "decode all 3446 collision signatures, and match all 3323 binary "
                "and 123 nonbinary fibers to exactly one template.  Actual words and "
                "strict inverses are checked for every retained collision member.  "
                "This is finite verification, not a premise of the arbitrary-order proof."
            ),
            "formula_and_high_order_replay": (
                "All counts are replayed through order twenty-five and at orders "
                "fifty, one hundred and one thousand.  All templates are materially "
                "generated only through order twenty-five; selected representatives "
                "cover every mechanism at higher orders without materializing the "
                "cubic number of HH fibers or the full area-seven path set."
            ),
            "original_problem": (
                "The result is a complete information-loss formula for one fixed "
                "key at one fixed area.  It does not construct an area partner or "
                "solve the original Type-B q,t-Catalan problem."
            ),
        },
    }
# ROUND220_SHARED_BODY_END


def validate_fixed_inputs():
    require(EXPECTED_PATH_COUNTS[13] == 6972 and
            sum(EXPECTED_PATH_COUNTS.values()) == 75102,
            "fixed Round-218 finite path counts")
    require(sum(1 for _ in area_seven_loss_partitions(13)) == 6972,
            "order-thirteen loss-partition compatibility")
    require(EXPECTED_BINARY_COUNTS[12] == 391 and
            sum(EXPECTED_BINARY_COUNTS) == 3323,
            "fixed Round-220 finite binary counts")
    require(r219_nonbinary_count(16) == 28,
            "fixed Round-219 nonbinary count")


def main():
    validate_fixed_inputs()
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
