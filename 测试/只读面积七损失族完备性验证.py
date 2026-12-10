#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 218 formal witness.

No project module or repository file is imported or read.  Paths, area, NE and
standard-tableau descents, strict diagrams and inverses, the ten area-seven
geometric readings, canonical loss inversion, complete path counts through
order 22, and full finite signature censuses through order 16 are rebuilt
independently.  Normal and optimized interpreter runs emit identical bytes.
"""
from __future__ import annotations

import collections
import functools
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

def validate_fixed_inputs():
    require(EXPECTED_PATH_COUNTS[13] == 6972 and
            EXPECTED_PATH_COUNTS[21] == 200980 and
            EXPECTED_PATH_COUNTS[22] == 280707, "fixed prior census counts")
    require(sum(1 for _ in area_seven_loss_partitions(13)) == 6972,
            "order-thirteen prior compatibility")


def main():
    validate_fixed_inputs()
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
