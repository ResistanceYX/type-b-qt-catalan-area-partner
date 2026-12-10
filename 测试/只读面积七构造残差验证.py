#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 221 formal witness.

No project module or repository file is imported or read.  Actual paths, area,
full descents, strict diagrams and inverses, all ten area-seven readings, Z/E
signatures, the 52-key sparse base table, all old source units through order
twenty, migration, high-order representatives and both exact residual ledgers
are rebuilt independently.  Normal and optimized runs emit identical bytes.
"""
from __future__ import annotations

import collections
import itertools
import json
import math
import sys

class VerificationError(ValueError):
    pass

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

def replace_en_with_ne(word: str, heavy_row: int) -> str:
    position = 2 * heavy_row + 2
    require(type(heavy_row) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN",
            (heavy_row, word, position, word[position:position + 2]))
    return word[:position] + "NE" + word[position + 2:]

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

SOURCE_REPLAY_ORDERS = tuple(range(11, 21))
FORMULA_REPLAY_ORDERS = tuple(range(1, 26)) + (50, 100, 1000)
REPRESENTATIVE_ORDERS = (22, 50, 1000)
SOURCE_BASE_AREA = {"round209": 7, "round210": 6, "round211": 5}
SOURCE_PADDING = {"round209": 0, "round210": 1, "round211": 2}
FAMILY_LOSS_TYPES = {
    Q: "1^1^1^1^1^1^1", H: "2^1^1^1^1^1",
    S: "2^2^1^1^1", D: "2^2^1^1^1", U: "2^2^2^1",
    A: "3^2^1^1", V: "3^2^1^1", W: "3^2^1^1",
    T: "3^1^1^1^1", X: "3^3^1",
}

# Each pair is the exact order-thirteen sparse strict-loss vector of one of the
# two old source words.  The finite base table is not an order-extrapolation:
# the lifting theorem below is applied to every row and every legal padding set.
BASE_COLLISIONS = {
    "round209": (
        ("zs001", ((7, 1), (10, 2), (11, 3), (12, 1)), ((7, 1), (8, 2), (9, 1), (10, 2), (11, 1))),
        ("zs003", ((6, 1), (7, 1), (10, 1), (11, 3), (12, 1)), ((6, 1), (7, 1), (8, 2), (9, 1), (10, 1), (12, 1))),
        ("zs006", ((6, 1), (10, 2), (11, 3), (12, 1)), ((6, 1), (7, 2), (8, 2), (9, 1), (12, 1))),
        ("zs013", ((6, 2), (7, 1), (10, 1), (11, 2), (12, 1)), ((6, 2), (7, 1), (8, 2), (9, 1), (10, 1))),
        ("zs014", ((6, 2), (7, 1), (10, 2), (11, 1), (12, 1)), ((6, 2), (7, 1), (8, 2), (9, 1), (12, 1))),
        ("zs017", ((5, 1), (8, 1), (9, 1), (10, 2), (11, 1), (12, 1)), ((5, 1), (6, 2), (7, 1), (8, 1), (9, 1), (12, 1))),
        ("zs018", ((5, 1), (8, 2), (9, 1), (10, 1), (11, 1), (12, 1)), ((5, 1), (6, 2), (7, 1), (10, 1), (11, 1), (12, 1))),
        ("zs032", ((3, 1), (6, 2), (7, 1), (8, 1), (9, 1), (12, 1)), ((3, 1), (4, 2), (5, 1), (8, 1), (9, 1), (12, 1))),
        ("zs033", ((3, 1), (6, 2), (7, 1), (8, 2), (9, 1)), ((3, 1), (4, 2), (5, 1), (8, 2), (9, 1))),
        ("zs060", ((2, 1), (3, 1), (6, 2), (7, 1), (8, 1), (9, 1)), ((2, 1), (3, 1), (4, 2), (5, 1), (8, 1), (9, 1))),
        ("zs061", ((2, 1), (3, 1), (6, 2), (7, 1), (8, 1), (12, 1)), ((2, 1), (3, 1), (4, 2), (5, 1), (8, 1), (12, 1))),
        ("zs068", ((2, 1), (7, 1), (10, 1), (11, 3), (12, 1)), ((2, 1), (7, 1), (8, 2), (9, 1), (10, 1), (12, 1))),
        ("zs076", ((2, 1), (6, 1), (7, 1), (10, 1), (11, 2), (12, 1)), ((2, 1), (6, 1), (7, 1), (8, 2), (9, 1), (10, 1))),
        ("zs077", ((2, 1), (6, 1), (7, 1), (10, 2), (11, 1), (12, 1)), ((2, 1), (6, 1), (7, 1), (8, 2), (9, 1), (12, 1))),
        ("zs081", ((2, 1), (6, 1), (10, 2), (11, 2), (12, 1)), ((2, 1), (6, 1), (7, 2), (8, 2), (9, 1))),
        ("zs082", ((2, 1), (6, 1), (9, 1), (10, 2), (11, 1), (12, 1)), ((2, 1), (6, 1), (7, 2), (8, 1), (9, 1), (12, 1))),
        ("zs087", ((2, 1), (6, 2), (7, 2), (8, 1), (9, 1)), ((2, 1), (3, 2), (4, 2), (5, 1), (9, 1))),
        ("zs102", ((2, 1), (5, 1), (9, 1), (10, 2), (11, 1), (12, 1)), ((2, 1), (3, 2), (4, 1), (5, 1), (9, 1), (12, 1))),
        ("zs105", ((2, 1), (5, 1), (6, 2), (7, 1), (8, 1), (9, 1)), ((2, 1), (3, 2), (4, 1), (5, 1), (8, 1), (9, 1))),
        ("zs106", ((2, 1), (5, 1), (6, 2), (7, 1), (8, 1), (12, 1)), ((2, 1), (3, 2), (4, 1), (5, 1), (8, 1), (12, 1))),
        ("zs109", ((2, 1), (5, 1), (8, 2), (9, 1), (10, 1), (12, 1)), ((2, 1), (5, 1), (6, 2), (7, 1), (10, 1), (12, 1))),
        ("zs110", ((2, 1), (5, 1), (8, 2), (9, 1), (10, 1), (11, 1)), ((2, 1), (5, 1), (6, 2), (7, 1), (10, 1), (11, 1))),
        ("zs126", ((2, 1), (5, 2), (6, 1), (7, 1), (8, 1), (9, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (8, 1), (9, 1))),
        ("zs127", ((2, 1), (5, 2), (6, 1), (7, 1), (8, 1), (12, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (8, 1), (12, 1))),
        ("zs128", ((2, 1), (5, 2), (6, 1), (7, 1), (11, 1), (12, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (11, 1), (12, 1))),
        ("zs129", ((2, 1), (5, 2), (6, 1), (7, 1), (10, 1), (12, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (10, 1), (12, 1))),
        ("zs130", ((2, 1), (5, 2), (6, 1), (7, 1), (10, 1), (11, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (10, 1), (11, 1))),
        ("zs131", ((2, 1), (5, 2), (6, 1), (7, 1), (9, 1), (12, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (9, 1), (12, 1))),
    ),
    "round210": (
        ("ws006", ((7, 1), (10, 1), (11, 3), (12, 1)), ((7, 1), (8, 2), (9, 1), (10, 1), (12, 1))),
        ("ws014", ((6, 1), (7, 1), (10, 1), (11, 2), (12, 1)), ((6, 1), (7, 1), (8, 2), (9, 1), (10, 1))),
        ("ws015", ((6, 1), (7, 1), (10, 2), (11, 1), (12, 1)), ((6, 1), (7, 1), (8, 2), (9, 1), (12, 1))),
        ("ws019", ((6, 1), (10, 2), (11, 2), (12, 1)), ((6, 1), (7, 2), (8, 2), (9, 1))),
        ("ws020", ((6, 1), (9, 1), (10, 2), (11, 1), (12, 1)), ((6, 1), (7, 2), (8, 1), (9, 1), (12, 1))),
        ("ws047", ((5, 1), (8, 2), (9, 1), (10, 1), (12, 1)), ((5, 1), (6, 2), (7, 1), (10, 1), (12, 1))),
        ("ws048", ((5, 1), (8, 2), (9, 1), (10, 1), (11, 1)), ((5, 1), (6, 2), (7, 1), (10, 1), (11, 1))),
        ("ws082", ((3, 1), (6, 2), (7, 1), (8, 1), (9, 1)), ((3, 1), (4, 2), (5, 1), (8, 1), (9, 1))),
        ("ws083", ((3, 1), (6, 2), (7, 1), (8, 1), (12, 1)), ((3, 1), (4, 2), (5, 1), (8, 1), (12, 1))),
        ("ws137", ((2, 1), (3, 1), (6, 2), (7, 1), (8, 1)), ((2, 1), (3, 1), (4, 2), (5, 1), (8, 1))),
        ("ws155", ((2, 1), (7, 1), (10, 1), (11, 2), (12, 1)), ((2, 1), (7, 1), (8, 2), (9, 1), (10, 1))),
        ("ws156", ((2, 1), (7, 1), (10, 2), (11, 1), (12, 1)), ((2, 1), (7, 1), (8, 2), (9, 1), (12, 1))),
        ("ws214", ((2, 1), (5, 1), (6, 2), (7, 1), (8, 1)), ((2, 1), (3, 2), (4, 1), (5, 1), (8, 1))),
        ("ws219", ((2, 1), (5, 1), (8, 2), (9, 1), (10, 1)), ((2, 1), (5, 1), (6, 2), (7, 1), (10, 1))),
        ("ws237", ((2, 1), (5, 2), (6, 1), (7, 1), (8, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (8, 1))),
        ("ws238", ((2, 1), (5, 2), (6, 1), (7, 1), (12, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (12, 1))),
        ("ws239", ((2, 1), (5, 2), (6, 1), (7, 1), (11, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (11, 1))),
        ("ws240", ((2, 1), (5, 2), (6, 1), (7, 1), (10, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (10, 1))),
        ("ws241", ((2, 1), (5, 2), (6, 1), (7, 1), (9, 1)), ((2, 1), (3, 2), (4, 1), (7, 1), (9, 1))),
    ),
    "round211": (
        ("xs014", ((7, 1), (10, 1), (11, 2), (12, 1)), ((7, 1), (8, 2), (9, 1), (10, 1))),
        ("xs015", ((7, 1), (10, 2), (11, 1), (12, 1)), ((7, 1), (8, 2), (9, 1), (12, 1))),
        ("xs075", ((5, 1), (8, 2), (9, 1), (10, 1)), ((5, 1), (6, 2), (7, 1), (10, 1))),
        ("xs138", ((3, 1), (6, 2), (7, 1), (8, 1)), ((3, 1), (4, 2), (5, 1), (8, 1))),
        ("xs295", ((2, 1), (5, 2), (6, 1), (7, 1)), ((2, 1), (3, 2), (4, 1), (7, 1))),
    ),
}


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and 0 <= r <= n else 0


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def dense_losses(n: int, sparse) -> tuple[int, ...]:
    require(type(sparse) is tuple, sparse)
    result = [0] * n
    for row, loss in sparse:
        require(type(row) is int and type(loss) is int and
                0 <= row < n and loss > 0, (n, sparse))
        result[row] = loss
    return tuple(result)


def partition_from_loss_vector(n: int, losses: tuple[int, ...], area: int = 7) -> tuple[int, ...]:
    require(len(losses) == n and sum(losses) == area and
            all(type(loss) is int and loss >= 0 for loss in losses), (n, losses, area))
    partition = [value - loss for value, loss in zip(staircase(n), losses)]
    while partition and partition[-1] == 0:
        partition.pop()
    require(partition and all(value > 0 for value in partition) and
            all(partition[i] > partition[i + 1] for i in range(len(partition) - 1)) and
            sum(partition) == n * n - area, (n, losses, partition))
    return tuple(partition)


def loss_type(losses: tuple[int, ...]) -> str:
    return "^".join(str(value) for value in sorted(losses, reverse=True) if value)


def validate_rows(n: int, rows: tuple[int, ...], count: int) -> tuple[int, ...]:
    require(type(rows) is tuple and len(rows) == count and
            all(type(row) is int for row in rows) and
            list(rows) == sorted(set(rows)) and
            all(0 <= row < n for row in rows), (n, rows, count))
    return rows


def losses_from_reading(n: int, reading) -> dict[int, int]:
    """The exact Round-218 ten-family loss geometry, independently replayed."""
    validate_order(n)
    require(type(reading) is tuple and len(reading) == 2, reading)
    family, parameters = reading
    require(family in FAMILY_LOSS_TYPES and type(parameters) is tuple, reading)
    if family == Q:
        return {row: 1 for row in validate_rows(n, parameters, 7)}
    if family == H:
        require(len(parameters) == 5, parameters)
        h = parameters[0]
        singles = validate_rows(n, tuple(parameters[1:]), 4)
        require(type(h) is int and 0 <= h <= n - 2 and
                not {h, h + 1} & set(singles), (n, parameters))
        return {h: 2, h + 1: 1, **{row: 1 for row in singles}}
    if family == S:
        require(len(parameters) == 3, parameters)
        h, k, extra = parameters
        require(all(type(row) is int for row in parameters) and
                0 <= h and h + 2 <= k <= n - 2 and
                0 <= extra < n and extra not in (h, h + 1, k, k + 1),
                (n, parameters))
        return {h: 2, h + 1: 1, k: 2, k + 1: 1, extra: 1}
    if family == D:
        require(len(parameters) == 3, parameters)
        h = parameters[0]
        extras = validate_rows(n, tuple(parameters[1:]), 2)
        require(type(h) is int and 0 <= h <= n - 3 and
                not {h, h + 1, h + 2} & set(extras), (n, parameters))
        return {h: 2, h + 1: 2, h + 2: 1, extras[0]: 1, extras[1]: 1}
    if family == U:
        require(len(parameters) == 1 and type(parameters[0]) is int, parameters)
        i = parameters[0]
        require(0 <= i <= n - 4, (n, parameters))
        return {i: 2, i + 1: 2, i + 2: 2, i + 3: 1}
    if family == A:
        require(len(parameters) == 2 and
                all(type(row) is int for row in parameters), parameters)
        i, extra = parameters
        require(0 <= i <= n - 3 and 0 <= extra < n and
                extra not in (i, i + 1, i + 2), (n, parameters))
        return {i: 3, i + 1: 2, i + 2: 1, extra: 1}
    if family == V:
        require(n >= 4 and len(parameters) == 1 and type(parameters[0]) is int and
                0 <= parameters[0] <= n - 4, (n, parameters))
        return {parameters[0]: 1, n - 3: 2, n - 2: 3, n - 1: 1}
    if family == W:
        require(n >= 4 and len(parameters) == 1 and type(parameters[0]) is int and
                0 <= parameters[0] <= n - 4, (n, parameters))
        h = parameters[0]
        return {h: 2, h + 1: 1, n - 2: 3, n - 1: 1}
    if family == T:
        singles = validate_rows(n, parameters, 3)
        require(n >= 5 and singles[-1] <= n - 3, (n, parameters))
        return {**{row: 1 for row in singles}, n - 2: 3, n - 1: 1}
    require(family == X and parameters == () and n >= 3, (n, reading))
    return {n - 3: 3, n - 2: 3, n - 1: 1}


def reading_from_losses(n: int, losses: tuple[int, ...]):
    """Canonical area-seven reading; this is the arbitrary-order lift decoder."""
    validate_order(n)
    require(len(losses) == n and sum(losses) == 7 and
            all(type(loss) is int and loss >= 0 for loss in losses), (n, losses))
    kind = loss_type(losses)
    nonzero = [(row, loss) for row, loss in enumerate(losses) if loss]
    if kind == "1^1^1^1^1^1^1":
        return Q, tuple(row for row, _loss in nonzero)
    if kind == "2^1^1^1^1^1":
        heavy = [row for row, loss in nonzero if loss == 2]
        require(len(heavy) == 1, (n, losses))
        h = heavy[0]
        require(h + 1 < n and losses[h + 1] == 1, (n, losses))
        singles = tuple(row for row, loss in nonzero if loss == 1 and row != h + 1)
        return H, (h, *singles)
    if kind == "2^2^1^1^1":
        heavy = tuple(row for row, loss in nonzero if loss == 2)
        require(len(heavy) == 2, (n, losses))
        if heavy[1] == heavy[0] + 1:
            h = heavy[0]
            require(h + 2 < n and losses[h + 2] == 1, (n, losses))
            extras = tuple(row for row, loss in nonzero if loss == 1 and row != h + 2)
            require(len(extras) == 2, (n, losses))
            return D, (h, *extras)
        h, k = heavy
        require(losses[h + 1] == losses[k + 1] == 1, (n, losses))
        extras = tuple(row for row, loss in nonzero
                       if loss == 1 and row not in (h + 1, k + 1))
        require(len(extras) == 1, (n, losses))
        return S, (h, k, extras[0])
    if kind == "2^2^2^1":
        heavy = tuple(row for row, loss in nonzero if loss == 2)
        singles = tuple(row for row, loss in nonzero if loss == 1)
        require(len(heavy) == 3 and len(singles) == 1 and
                heavy == (heavy[0], heavy[0] + 1, heavy[0] + 2) and
                singles == (heavy[0] + 3,), (n, losses))
        return U, (heavy[0],)
    if kind == "3^2^1^1":
        three = [row for row, loss in nonzero if loss == 3]
        two = [row for row, loss in nonzero if loss == 2]
        singles = tuple(row for row, loss in nonzero if loss == 1)
        require(len(three) == len(two) == 1 and len(singles) == 2, (n, losses))
        a, b = three[0], two[0]
        if b == a + 1 and losses[a + 2] == 1:
            extras = tuple(row for row in singles if row != a + 2)
            require(len(extras) == 1, (n, losses))
            return A, (a, extras[0])
        require(a == n - 2 and losses[n - 1] == 1, (n, losses))
        earlier = tuple(row for row in singles if row != n - 1)
        require(len(earlier) == 1, (n, losses))
        if b == n - 3:
            return V, earlier
        require(losses[b + 1] == 1 and earlier == (b + 1,), (n, losses))
        return W, (b,)
    if kind == "3^1^1^1^1":
        three = [row for row, loss in nonzero if loss == 3]
        singles = tuple(row for row, loss in nonzero if loss == 1)
        require(three == [n - 2] and len(singles) == 4 and
                singles[-1] == n - 1, (n, losses))
        return T, singles[:-1]
    require(kind == "3^3^1" and
            tuple(nonzero) == ((n - 3, 3), (n - 2, 3), (n - 1, 1)), (n, losses))
    return X, ()


def word_from_reading(n: int, reading) -> str:
    family, parameters = reading
    losses = losses_from_reading(n, reading)
    partition_from_loss_vector(n, tuple(losses.get(row, 0) for row in range(n)))
    support = tuple(sorted(losses))
    if family in (Q, H, S, D, U):
        word = corner_word(n, support)
        for row in support:
            if losses[row] == 2:
                word = replace_en_with_ne(word, row)
        return word
    if family == A:
        i = parameters[0]
        word = corner_word(n, support)
        word = replace_en_with_ne(word, i)
        word = replace_en_with_ne(word, i + 1)
        return replace_en_with_ne_at(word, 2 * i + 3)
    if family == V:
        word = corner_word(n, support)
        word = replace_en_with_ne(word, n - 3)
        return replace_terminal_en_with_nn(word)
    if family == W:
        word = corner_word(n, support)
        word = replace_en_with_ne(word, parameters[0])
        return replace_terminal_en_with_nn(word)
    if family == T:
        return replace_terminal_en_with_nn(corner_word(n, support))
    require(family == X, reading)
    return replace_en_with_nn_at(corner_word(n, support), 2 * (n - 3) + 2)


def ordinary_base(n: int, rows) -> set[int]:
    rows = set(rows)
    require(all(type(row) is int and 0 <= row < n for row in rows), (n, rows))
    return rows | {row + 1 for row in rows if row < n - 1}


def ordinary_even(n: int, rows) -> set[int]:
    return {2 * row + 2 for row in rows if row < n - 1}


def block_token(n: int, start: int, length: int) -> set[int]:
    require(type(start) is int and type(length) is int and
            0 <= start and start + length <= n and length >= 2,
            (n, start, length))
    return {start} | ({start + length} if start + length < n else set())


def run_successors(n: int, support: tuple[int, ...]) -> set[int]:
    result = set()
    for row in support:
        if row + 1 < n and row + 1 not in support:
            result.add(row + 1)
    return result


def signature_from_components(n: int, zero: set[int], even: set[int]) -> tuple[int, ...]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    require(all(type(position) is int and 1 <= position < 2 * n and
                position % 2 == 0 for position in even), even)
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(odd | even))


def components_from_reading(n: int, reading) -> tuple[set[int], set[int]]:
    family, parameters = reading
    losses_from_reading(n, reading)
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


def signature_from_reading(n: int, reading) -> tuple[int, ...]:
    return signature_from_components(n, *components_from_reading(n, reading))


def heavy_reading(h: int, ordinary: tuple[int, ...]):
    return H, (h, *ordinary)


def reading_json(reading) -> dict:
    return {"family": reading[0], "parameters": list(reading[1])}


def nonconsecutive_choices(candidate_count: int, added: int) -> list[tuple[int, ...]]:
    require(type(candidate_count) is int and candidate_count >= 0 and
            type(added) is int and added >= 0, (candidate_count, added))
    return [choice for choice in itertools.combinations(range(candidate_count), added)
            if all(b - a >= 2 for a, b in zip(choice, choice[1:]))]


def target_padding_choices(k: int, m: int) -> list[tuple[int, ...]]:
    require(type(k) is int and k >= 0 and type(m) is int and m >= 0, (k, m))
    return [choice for choice in itertools.combinations(range(max(0, k - 1)), m)
            if all(b - a >= 2 for a, b in zip(choice, choice[1:]))]


def generalized_word(n: int, base_word: str, F: tuple[int, ...]) -> str:
    k = n - 13
    require(type(n) is int and n >= 13 and type(base_word) is str and
            len(base_word) == 26, (n, base_word))
    require(type(F) is tuple and list(F) == sorted(set(F)) and
            all(type(row) is int and 0 <= row < k for row in F), (n, F))
    word = list("NE" * k + base_word)
    for row in F:
        require("".join(word[2 * row + 1:2 * row + 3]) == "EN", (n, F, row))
        word[2 * row + 1], word[2 * row + 2] = "N", "E"
    return "".join(word)


def generalized_signature(k: int, base_signature: tuple[int, ...],
                          F: tuple[int, ...]) -> tuple[int, ...]:
    require(type(k) is int and k >= 0 and list(F) == sorted(set(F)) and
            all(type(row) is int and 0 <= row < k for row in F), (k, F))
    result = {2 * row + 1 for row in range(k)} | {
        2 * k + int(position) for position in base_signature}
    for row in F:
        result.difference_update((2 * row + 1, 2 * row + 3))
        result.add(2 * row + 2)
    return tuple(sorted(result))


def lifted_losses(n: int, base_losses: tuple[int, ...],
                  F: tuple[int, ...], base_area: int) -> tuple[int, ...]:
    """For every n and F: low loss is 1_{r in F}; all 13 base losses shift by k."""
    k = n - 13
    require(type(n) is int and n >= 13 and len(base_losses) == 13 and
            sum(base_losses) == base_area and len(F) == 7 - base_area and
            type(F) is tuple and list(F) == sorted(set(F)) and
            all(type(row) is int and 0 <= row < max(0, k - 1) for row in F) and
            all(b - a >= 2 for a, b in zip(F, F[1:])),
            (n, base_losses, F, base_area))
    result = tuple(int(row in F) for row in range(k)) + base_losses
    require(len(result) == n and sum(result) == 7, (n, F, result))
    return result


def member_record(n: int, reading, check_strict_inverse: bool) -> dict:
    losses = losses_from_reading(n, reading)
    vector = tuple(losses.get(row, 0) for row in range(n))
    partition = partition_from_loss_vector(n, vector)
    word = word_from_reading(n, reading)
    actual = path_record(word)
    require(actual["area"] == 7 and
            tuple(actual["descent_positions"]) == signature_from_reading(n, reading),
            (n, reading, actual))
    if check_strict_inverse:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word, (n, reading, partition))
    return {"family": reading[0], "parameters": list(reading[1]),
            "loss_type": FAMILY_LOSS_TYPES[reading[0]],
            "loss_vector": list(vector), "strict_partition": list(partition),
            "word": word, "area": actual["area"],
            "strict_inverse_checked": check_strict_inverse}


def actual_h_fiber(n: int, generated: list[tuple]) -> tuple[str, list[tuple]]:
    """Round-220 HH run-gap classification, including migration to a triple."""
    ordinary_values = {reading[1][1:] for reading in generated}
    require(len(generated) == 2 and len(ordinary_values) == 1 and
            all(reading[0] == H for reading in generated), (n, generated))
    ordinary = next(iter(ordinary_values))
    heavy = tuple(sorted(reading[1][0] for reading in generated))
    common_starts = [left + 1 for left, right in zip(ordinary, ordinary[1:])
                     if right - left == 3]
    if ordinary[-1] == n - 3:
        common_starts.append(n - 2)
    if set(heavy) <= set(common_starts):
        actual = [heavy_reading(h, ordinary) for h in common_starts]
        require(len(actual) in (2, 3), (n, ordinary, common_starts))
        return "HH_common" if len(actual) == 2 else "HHH", sorted(actual)
    if ordinary[-1] == n - 5 and heavy == (n - 4, n - 2):
        return "HH_terminal_gap5", sorted(generated)
    for left, right in zip(ordinary, ordinary[1:]):
        if right - left == 5 and heavy == (left + 1, left + 3):
            return "HH_internal_gap5", sorted(generated)
    raise VerificationError((n, "unclassified generated HH pair", generated))


def actual_fiber_from_generated(n: int, generated: list[tuple]) -> tuple[str, list[tuple]]:
    families = sorted(reading[0] for reading in generated)
    if families == [H, H]:
        return actual_h_fiber(n, generated)
    require(len(generated) == 2, (n, generated))
    if families == [S, S]:
        return "SS", sorted(generated)
    if families == [D, D]:
        return "DD", sorted(generated)
    if set(families) == {H, T}:
        return "HT", sorted(generated)
    return "low_mixed", sorted(generated)


def make_source_spec(n: int, source: str, code: str, padding: tuple[int, ...],
                     generated: list[tuple], actual: list[tuple] | None,
                     category: str | None, legacy_deficit: int,
                     check_strict_inverse: bool) -> dict:
    generated = sorted(generated)
    require(len(generated) == len(set(generated)) and generated, (n, source, code))
    if actual is None:
        category, actual = actual_fiber_from_generated(n, generated)
    actual = sorted(actual)
    require(category is not None and len(actual) >= 2 and
            len(actual) == len(set(actual)) and set(generated) <= set(actual),
            (n, source, code, generated, actual))
    signatures = {signature_from_reading(n, reading) for reading in actual}
    require(len(signatures) == 1, (n, source, code, signatures))
    signature = next(iter(signatures))
    members = [member_record(n, reading, check_strict_inverse) for reading in actual]
    require(len({member["word"] for member in members}) == len(members),
            (n, source, code))
    return {
        "source": source, "source_key_code": code, "padding": list(padding),
        "category": category, "signature": list(signature),
        "generated_members": [reading_json(reading) for reading in generated],
        "actual_members": members,
        "actual_fiber_size": len(actual),
        "actual_key_deficit": len(actual) - 1,
        "legacy_lower_bound_deficit": legacy_deficit,
        "additional_deficit_on_this_touched_key": len(actual) - 1 - legacy_deficit,
        "additional_actual_members": [reading_json(reading) for reading in actual
                                      if reading not in generated],
        "strict_inverse_checked_for_every_actual_member": check_strict_inverse,
        "complete_actual_fiber_attributed": True,
    }


def base_words_and_signature(source: str, sparse_pair) -> tuple[list[str], tuple[int, ...]]:
    area = SOURCE_BASE_AREA[source]
    words = []
    signatures = set()
    for sparse in sparse_pair:
        losses = dense_losses(13, sparse)
        partition = partition_from_loss_vector(13, losses, area)
        word = path_from_partition(13, partition)
        record = path_record(word)
        require(record["area"] == area, (source, sparse, record))
        words.append(word)
        signatures.add(tuple(record["descent_positions"]))
    require(len(set(words)) == 2 and len(signatures) == 1, (source, sparse_pair))
    return words, next(iter(signatures))


def lifted_source_spec(n: int, source: str, base_row, F: tuple[int, ...],
                       check_strict_inverse: bool) -> dict:
    code, first_sparse, second_sparse = base_row
    words, base_signature = base_words_and_signature(source, (first_sparse, second_sparse))
    generated = []
    for sparse, base_word in zip((first_sparse, second_sparse), words):
        base_losses = dense_losses(13, sparse)
        losses = lifted_losses(n, base_losses, F, SOURCE_BASE_AREA[source])
        reading = reading_from_losses(n, losses)
        require(word_from_reading(n, reading) == generalized_word(n, base_word, F),
                (n, source, code, F, reading))
        generated.append(reading)
    signature = signature_from_reading(n, generated[0])
    require(all(signature_from_reading(n, reading) == signature for reading in generated) and
            signature == generalized_signature(n - 13, base_signature, F),
            (n, source, code, F))
    return make_source_spec(n, source, code, F, generated, None, None, 1,
                            check_strict_inverse)


def old_binary_spec(n: int, p: tuple[int, ...], check_strict_inverse: bool) -> dict:
    validate_order(n)
    require(type(p) is tuple and len(p) == 3 and
            all(type(row) is int for row in p) and
            list(p) == sorted(set(p)) and all(0 <= row < n - 6 for row in p) and
            all(b - a >= 2 for a, b in zip(p, p[1:])), (n, p))
    ordinary = (*p, n - 5)
    actual = [heavy_reading(n - 4, ordinary), heavy_reading(n - 2, ordinary)]
    signature = signature_from_reading(n, actual[0])
    zero = set(p) | {row + 1 for row in p} | {n - 5, n - 4, n - 2}
    even = {2 * row + 2 for row in p} | {2 * n - 8}
    require(signature == signature_from_components(n, zero, even), (n, p))
    return make_source_spec(n, "old_area4_binary_triple_padding",
                            "p_" + "_".join(map(str, p)), (), actual, actual,
                            "HH_terminal_gap5", 1, check_strict_inverse)


def old_ternary_spec(n: int, p: int, check_strict_inverse: bool) -> dict:
    validate_order(n)
    require(type(p) is int and 0 <= p <= n - 11, (n, p))
    ordinary = (p, n - 9, n - 6, n - 3)
    if p == n - 12:
        heavy = (n - 11, n - 8, n - 5, n - 2)
        category = "HHHH"
    else:
        heavy = (n - 8, n - 5, n - 2)
        category = "HHH"
    actual = [heavy_reading(h, ordinary) for h in heavy]
    signature = signature_from_reading(n, actual[0])
    zero = ({p} | {p + 1} | {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2})
    even = {2 * p + 2, 2 * n - 16, 2 * n - 10, 2 * n - 4}
    require(signature == signature_from_components(n, zero, even), (n, p))
    return make_source_spec(n, "old_area6_ternary_single_padding", f"p_{p}", (),
                            actual, actual, category, 2, check_strict_inverse)


def old_output_specs(n: int, check_strict_inverse: bool) -> list[dict]:
    result = [old_binary_spec(n, p, check_strict_inverse)
              for p in nonconsecutive_choices(n - 6, 3)]
    result.extend(old_ternary_spec(n, p[0], check_strict_inverse)
                  for p in nonconsecutive_choices(n - 10, 1))
    return result


def lower_bound_parameters(n: int) -> dict[str, int]:
    validate_order(n)
    return {"b": safe_binomial(n - 8, 3), "t": max(n - 10, 0),
            "c": int(n >= 13), "u": max(n - 14, 0),
            "z": safe_binomial(n - 15, 2), "h": max(n - 17, 0),
            "H4": int(n >= 12)}


def legacy_lower_bound_pair(n: int) -> tuple[int, int]:
    p = lower_bound_parameters(n)
    keys = p["b"] + p["t"] + 28 * p["c"] + 19 * p["u"] + 5 * p["z"]
    deficits = p["b"] + 2 * p["t"] + 28 * p["c"] + 19 * p["u"] + 5 * p["z"]
    return keys, deficits


def all_source_specs(n: int, check_strict_inverse: bool = False) -> list[dict]:
    """Materialize every touched key; used only at the finite replay orders."""
    validate_order(n)
    result = old_output_specs(n, check_strict_inverse)
    for source in ("round209", "round210", "round211"):
        if n < 13:
            continue
        for F in target_padding_choices(n - 13, SOURCE_PADDING[source]):
            for base_row in BASE_COLLISIONS[source]:
                result.append(lifted_source_spec(n, source, base_row, F,
                                                 check_strict_inverse))
    signatures = [tuple(row["signature"]) for row in result]
    require(len(signatures) == len(set(signatures)), (n, "duplicate touched signature"))
    p = lower_bound_parameters(n)
    require(len(result) == legacy_lower_bound_pair(n)[0], (n, len(result)))
    require(sum(row["actual_key_deficit"] for row in result) ==
            legacy_lower_bound_pair(n)[1] + p["h"] + p["H4"], n)
    result.sort(key=lambda row: row["signature"])
    return result


def area_seven_path_count(n: int) -> int:
    validate_order(n)
    if n < 3:
        return 0
    return (safe_binomial(n, 7) + (n - 1) * safe_binomial(n - 2, 4) +
            (n - 2) * (n - 3) * (n - 4) + n * (n - 3) +
            safe_binomial(n - 2, 3) + (n - 3) + 1)


def hhh_count(n: int) -> int:
    validate_order(n)
    if n < 10:
        return 0
    if n == 10:
        return 4
    if n == 11:
        return 8
    return 4 * n - 40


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


def binary_family_counts(n: int) -> dict[str, int]:
    validate_order(n)
    hh_terminal = safe_binomial(n - 5, 3)
    hh_internal = (n - 5) * safe_binomial(n - 6, 2)
    marked = 3 * max(n - 6, 0) * max(n - 7, 0)
    hh_common = marked - 3 * hhh_count(n) - 6 * int(n >= 12) - int(n >= 9)
    ss = 4 * max(n - 6, 0) - int(n >= 7) - 2 * int(n >= 9)
    dd = 2 * n - 13 if n >= 8 else 0
    ht = safe_binomial(n - 5, 2) + 2 * max(n - 6, 0) - 2 * int(n >= 9)
    if n < 6:
        low = 0
    elif n == 6:
        low = 2
    elif n in (7, 8):
        low = 5
    else:
        low = 6
    return {"HH_terminal_gap5": hh_terminal, "HH_internal_gap5": hh_internal,
            "HH_common": hh_common, "SS": ss, "DD": dd, "HT": ht,
            "low_mixed": low}


def attribution_counts(n: int) -> dict[str, int]:
    p = lower_bound_parameters(n)
    b, t, c, u, z, h, H4 = (p[key] for key in ("b", "t", "c", "u", "z", "h", "H4"))
    return {"HH_terminal_gap5": b, "HH_internal_gap5": 13 * c + 13 * u + 4 * z,
            "HH_common": 6 * c + 4 * u + z - h, "SS": 3 * c,
            "DD": 2 * c + u, "HT": 2 * c + u, "low_mixed": 2 * c,
            "HHH": t - H4 + h, "HHHH": H4}


def residual_family_counts(n: int) -> dict[str, int]:
    exact = binary_family_counts(n)
    touched = attribution_counts(n)
    result = {key: exact[key] - touched[key] for key in exact}
    result["HHH"] = hhh_count(n) - touched["HHH"]
    result["HHHH"] = 1 - touched["HHHH"] if n >= 12 else 0
    result["SSS"] = int(n >= 7) + int(n >= 9)
    result["HHT"] = int(n >= 9)
    return result


def formula_replay(n: int) -> dict:
    validate_order(n)
    p = lower_bound_parameters(n)
    legacy_c, legacy_d = legacy_lower_bound_pair(n)
    touched = attribution_counts(n)
    residual = residual_family_counts(n)
    binary_names = tuple(binary_family_counts(n))
    exact_b = sum(binary_family_counts(n).values())
    exact_n = nonbinary_count(n)
    exact_c = exact_b + exact_n
    exact_delta = exact_b + 2 * exact_n + int(n >= 12)
    touched_b = sum(touched[name] for name in binary_names)
    touched_n = touched["HHH"] + touched["HHHH"]
    touched_c = touched_b + touched_n
    touched_d = touched_b + 2 * touched["HHH"] + 3 * touched["HHHH"]
    residual_b = sum(residual[name] for name in binary_names)
    residual_n = sum(residual[name] for name in ("HHH", "HHHH", "SSS", "HHT"))
    residual_c = residual_b + residual_n
    residual_d = residual_b + 2 * residual_n
    require(hhh_count(n) + int(n >= 12) + residual["SSS"] + residual["HHT"] == exact_n, n)
    require(touched_c == legacy_c and
            touched_d == legacy_d + p["h"] + p["H4"], (n, touched_c, touched_d))
    require(residual_c == exact_c - legacy_c and
            residual_d == exact_delta - touched_d and
            exact_c == touched_c + residual_c and exact_delta == touched_d + residual_d, n)
    require(exact_delta - legacy_d == residual_d + p["h"] + p["H4"], n)
    require(all(value >= 0 for value in touched.values()) and
            all(value >= 0 for value in residual.values()), (n, touched, residual))
    expected_hhh_residual = (0 if n < 10 else 4 if n == 10 else 7 if n == 11 else
                             3 * n - 29 if n <= 16 else 2 * n - 12)
    require(residual["HHH"] == expected_hhh_residual, (n, residual["HHH"]))
    if 12 <= n <= 16:
        require(residual_n == 3 * n - 26, n)
    if n >= 17:
        require(residual_n == 2 * n - 9, n)
        require(6 * touched_d == n**3 - 12 * n**2 - 91 * n + 1236, n)
        require(2 * residual_c == n**3 - 13 * n**2 + 88 * n - 404, n)
        require(2 * residual_d == n**3 - 13 * n**2 + 92 * n - 422, n)
    return {
        "order": n, "parameters": p,
        "legacy_collision_key_lower_bound": legacy_c,
        "legacy_deficit_lower_bound": legacy_d,
        "touched_by_binary_family": {name: touched[name] for name in binary_names},
        "touched_nonbinary": {"HHH": touched["HHH"], "HHHH": touched["HHHH"]},
        "touched_binary_key_count": touched_b,
        "touched_nonbinary_key_count": touched_n,
        "touched_collision_key_count": touched_c,
        "actual_deficit_on_touched_keys": touched_d,
        "extra_deficit_on_already_touched_keys": p["h"] + p["H4"],
        "migration_deficit_increment": p["h"], "quadruple_deficit_increment": p["H4"],
        "untouched_by_binary_family": {name: residual[name] for name in binary_names},
        "untouched_nonbinary": {name: residual[name]
                                for name in ("HHH", "HHHH", "SSS", "HHT")},
        "untouched_binary_key_count": residual_b,
        "untouched_nonbinary_key_count": residual_n,
        "untouched_collision_key_count": residual_c,
        "untouched_actual_key_deficit": residual_d,
        "exact_binary_key_count": exact_b, "exact_nonbinary_key_count": exact_n,
        "exact_collision_key_count": exact_c, "exact_key_deficit": exact_delta,
        "exact_total_key_count": area_seven_path_count(n) - exact_delta,
        "legacy_arithmetic_gap_not_called_untouched": exact_delta - legacy_d,
        "source_entities_materialized": False,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def source_replay(n: int) -> dict:
    require(n in SOURCE_REPLAY_ORDERS, n)
    rows = all_source_specs(n, True)
    categories = collections.Counter(row["category"] for row in rows)
    require(dict(categories) == {key: value for key, value in attribution_counts(n).items()
                                 if value}, (n, categories))
    migrations = [row for row in rows
                  if row["source"] == "round211" and row["category"] == "HHH"]
    require(len(migrations) == max(n - 17, 0), (n, len(migrations)))
    require(all(row["source_key_code"] == "xs014" and len(row["padding"]) == 2 and
                row["padding"][1] - row["padding"][0] == 3 and
                row["actual_fiber_size"] == 3 and
                len(row["additional_actual_members"]) == 1 for row in migrations), n)
    return {
        "order": n, "touched_collision_key_count": len(rows),
        "actual_deficit_on_touched_keys": sum(row["actual_key_deficit"] for row in rows),
        "category_counts": dict(sorted(categories.items())),
        "migration_count": len(migrations),
        "all_touched_signatures_distinct": True,
        "all_actual_members_checked_by_strict_inverse": True,
        "complete_area_seven_path_census_performed": False,
        "records": rows,
    }


def representative_specs(n: int, check_strict_inverse: bool) -> list[dict]:
    validate_order(n)
    require(n >= 18, n)
    result = [old_binary_spec(n, (0, 2, 4), check_strict_inverse),
              old_ternary_spec(n, 0, check_strict_inverse),
              old_ternary_spec(n, n - 12, check_strict_inverse)]
    result.extend(lifted_source_spec(n, "round209", row, (), check_strict_inverse)
                  for row in BASE_COLLISIONS["round209"])
    result.extend(lifted_source_spec(n, "round210", row, (0,), check_strict_inverse)
                  for row in BASE_COLLISIONS["round210"])
    result.extend(lifted_source_spec(n, "round211", row, (0, 2), check_strict_inverse)
                  for row in BASE_COLLISIONS["round211"])
    result.append(lifted_source_spec(n, "round211", BASE_COLLISIONS["round211"][0],
                                     (0, 3), check_strict_inverse))
    signatures = [tuple(row["signature"]) for row in result]
    require(len(signatures) == len(set(signatures)), (n, "representative overlap"))
    migration = result[-1]
    require(migration["source_key_code"] == "xs014" and
            migration["category"] == "HHH" and migration["actual_fiber_size"] == 3 and
            len(migration["additional_actual_members"]) == 1, (n, migration))
    result.sort(key=lambda row: row["signature"])
    return result


def representative_replay(n: int) -> dict:
    require(n in REPRESENTATIVE_ORDERS, n)
    strict = n == 22
    rows = representative_specs(n, strict)
    return {"order": n, "selected_touched_key_count": len(rows),
            "strict_inverse_checked": strict,
            "includes_old_binary_old_ternary_and_quadruple": True,
            "includes_every_fixed_52_key_base_table_entry": True,
            "includes_one_migrated_xs014_fiber": True,
            "all_selected_signatures_distinct": True,
            "complete_source_unit_enumeration_performed": False,
            "records": rows}


def metadata() -> dict:
    return {
        "round": 221, "section": 227, "date": "2026-12-10",
        "title": "面积七构造来源归因、实际纤维饱和与未触及残差",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=7",
        "independent_structure_source": (
            "explicit row-wise lifting of strict losses; Round-218 canonical readings; "
            "Round-219/220 exact full-fiber classification; old lower-bound source separation"),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "old_formal_witnesses_modified": False,
        "github_uploaded": False, "update_package_created": False,
        "next_round_started": False,
        "round220_module_sha256":
            "2654bab1796a365a365ea7db8859bdf2b6d82f5d50a0e3f75859bf6996329c4c",
        "independent_replay_scope": (
            "standard-library actual paths, area, descents and strict inverses; all ten "
            "loss readings and Z/E signatures; the 52-key sparse base table; all old "
            "output families; every legal source unit through order twenty; migration; "
            "closed-form touched and untouched ledgers; selected high-order words"),
    }


def arbitrary_order_theorem() -> dict:
    return {
        "range": "every integer n>=1; all binomials outside their integer range are zero",
        "loss_lifting": (
            "Write k=n-13.  Prepending k ordinary NE rows gives new staircase parts "
            "2n-1-2r.  A padding row r loses exactly one, while base row 13+i retains "
            "its old loss because (2n-1)-2(k+i)=25-2i.  Hence lifted_losses[r]=1_{r in F} "
            "for r<k and lifted_losses[k+i]=base_losses[i].  The total is 7."
        ),
        "word_and_signature_compatibility": (
            "The low-row EN-to-NE rule is precisely the word change caused by loss one; "
            "odd descents 2r+1,2r+3 are replaced by 2r+2, and every base descent is "
            "shifted by 2k.  Thus the canonical loss reading, generalized actual word "
            "and generalized full signature coincide for every legal F."
        ),
        "old_output_attribution": (
            "The area-four binary source is H(n-4;O),H(n-2;O) with O=(p1,p2,p3,n-5), "
            "hence lies in terminal gap five.  For every area-six ternary source, "
            "O=(p,n-9,n-6,n-3).  The two internal gaps of three and the terminal "
            "condition always give heavy starts n-8,n-5,n-2.  Exactly at p=n-12 "
            "the first gap is also three and adds n-11, giving the unique "
            "four-common-start fiber; every other p gives HHH.  Direct Z/E substitution "
            "matches the historical old-output signature formulas."
        ),
        "round209_round210_fixed_tables": (
            "Substituting the 28 and 19 sparse base pairs into the lifting formula gives, "
            "per legal unit, respectively 13/6/2/1/1/1/1/1/1 and 13/4/1/1 keys in "
            "HH-internal/HH-common/HT/DD/SS/low-mixed as stated in the attribution table. "
            "These are evaluations of fixed finite base data under an arbitrary-order "
            "symbolic theorem, not extrapolations from template names at several orders."
        ),
        "round211_migration": (
            "Four source keys remain HH internal gap five.  For xs014 the two generated "
            "readings have ordinary rows O=(r,s,n-6,n-3) and heavy starts n-5,n-2. "
            "The tail gap three and terminal condition always give those two starts. "
            "Since s<=k-2, the gap from s to n-6=k+7 is at least nine.  Consequently "
            "there is an additional common start exactly when s-r=3, namely r+1. "
            "The full fiber is then H(r+1;O),H(n-5;O),H(n-2;O), an HHH triple; "
            "otherwise it is the original HH common binary pair."
        ),
        "migration_count": (
            "Legal double units are nonadjacent rows in 0,...,k-2.  Those with s=r+3 "
            "are (r,r+3), 0<=r<=k-4=n-17, so their number is h=max(n-17,0)."
        ),
        "source_separation": (
            "The previous lower-bound proof already separates the five sources and all "
            "keys inside each source.  The present construction reuses precisely those "
            "signatures and adds no key.  Round-220 then supplies the complete actual "
            "fiber on every touched signature.  Finite replay additionally checks "
            "signature distinctness and exact decoding; it is not the separation proof."
        ),
        "touched_formulas": {
            "binary": (
                "A_B=b+28c+19u+5z-h; HH terminal/internal/common are respectively "
                "b, 13c+13u+4z, 6c+4u+z-h; SS=3c, DD=HT=2c+u, low=2c"
            ),
            "nonbinary": "A_HHH=t-H4+h, A_HHHH=H4, A_N=t+h",
            "collision_keys": "A_C=A_B+A_N=L_C",
            "actual_deficit": "A_D=A_B+2A_HHH+3H4=L_D+h+H4",
        },
        "untouched_formulas": (
            "Subtract the nine touched family counts from the exact Round-220 family "
            "counts.  R_HHH=N_HHH-(t-H4+h); the only other untouched nonbinary keys "
            "are S1,S2 and HHT.  Thus R_N=R_HHH+1_{n>=7}+2*1_{n>=9}, R_B=B_7-A_B, "
            "R_C=C_7-L_C and R_D=R_B+2R_N=Delta_7-(L_D+h+H4)."
        ),
        "hhh_residual_piecewise": (
            "R_HHH is 0 for n<10, 4 at n=10, 7 at n=11, 3n-29 for 12<=n<=16, "
            "and 2n-12 for n>=17.  Hence R_N=3n-26 for 12<=n<=16 and 2n-9 for n>=17."
        ),
        "high_order_closed_forms": (
            "For n>=17, A_D=(n^3-12n^2-91n+1236)/6, "
            "R_C=(n^3-13n^2+88n-404)/2 and R_D=(n^3-13n^2+92n-422)/2."
        ),
        "nonnegativity": (
            "Every family residual is a difference of explicit monotone parameter "
            "ranges.  Terminal and internal cubic terms dominate their source terms; "
            "for n>=17 their polynomials are respectively (3n^2-45n+170)/2 and "
            "(n^3-22n^2+205n-832)/2.  HH-common is (5n^2-77n+304)/2, with negative "
            "discriminant; the remaining residuals are nonnegative by direct linear "
            "or quadratic formulas.  The low-order finitely many degeneracies are "
            "evaluated exactly by the zero conventions."
        ),
        "scope_boundary": (
            "This is a complete source-to-full-fiber attribution at area seven, not a "
            "new collision-key source and not a natural area partner.  It constructs no "
            "actual individual second exponent, arbitrary-order saved target or target "
            "decomposition, and does not solve the original problem."
        ),
        "round217_collision_key_lower_bound_changed": False,
        "round217_deficit_attribution_strengthened_in_new_ledger_only": True,
        "original_problem_solved": False,
    }


def build_analysis() -> dict:
    finite = [source_replay(n) for n in SOURCE_REPLAY_ORDERS]
    formulas = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    representatives = [representative_replay(n) for n in REPRESENTATIVE_ORDERS]
    require(sum(row["touched_collision_key_count"] for row in finite) ==
            sum(legacy_lower_bound_pair(n)[0] for n in SOURCE_REPLAY_ORDERS),
            "finite touched-key total")
    require(sum(row["migration_count"] for row in finite) ==
            sum(max(n - 17, 0) for n in SOURCE_REPLAY_ORDERS), "finite migration total")
    base_table = {source: [{"source_key_code": code,
                            "sparse_loss_pairs": [list(map(list, first)), list(map(list, second))],
                            "base_area": SOURCE_BASE_AREA[source]}
                           for code, first, second in rows]
                  for source, rows in BASE_COLLISIONS.items()}
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_order_thirteen_base_loss_table": base_table,
        "finite_complete_source_unit_replays": finite,
        "closed_form_touched_and_untouched_replays": formulas,
        "higher_order_source_representative_replays": representatives,
        "summary": {
            "arbitrary_order_source_attribution_proved": True,
            "arbitrary_order_full_actual_fibers_on_touched_keys_used": True,
            "collision_key_lower_bound_formula": "L_C=b+t+28c+19u+5z (unchanged)",
            "strengthened_actual_deficit_attribution_formula": (
                "A_D=L_D+max(n-17,0)+1_{n>=12}"),
            "untouched_collision_key_formula": "R_C=C_7-L_C",
            "untouched_actual_deficit_formula": "R_D=Delta_7-(L_D+h+H4)=R_B+2R_N",
            "finite_complete_source_replay_order_range": [11, 20],
            "finite_touched_collision_key_total": sum(
                row["touched_collision_key_count"] for row in finite),
            "finite_actual_deficit_on_touched_keys_total": sum(
                row["actual_deficit_on_touched_keys"] for row in finite),
            "finite_actual_member_total": sum(
                len(record["actual_members"]) for row in finite for record in row["records"]),
            "finite_strict_inverse_checked_member_total": sum(
                len(record["actual_members"]) for row in finite for record in row["records"]),
            "finite_migration_total": sum(row["migration_count"] for row in finite),
            "formula_replay_count": len(formulas),
            "higher_order_representative_order_range": list(REPRESENTATIVE_ORDERS),
            "higher_order_selected_key_total": sum(
                row["selected_touched_key_count"] for row in representatives),
            "new_collision_keys_added": 0,
            "round217_old_functions_or_witnesses_modified": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_constructed": False,
            "arbitrary_order_actual_saved_target_constructed": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_proof": (
                "The row-wise loss identity, exact canonical reading, fixed finite base "
                "table, old-output Z/E formulas, Round-220 full-fiber templates and the "
                "previous source-separation theorem prove the attribution for all n. "
                "The xs014 equivalence s-r=3 is proved by the complete common-start list."
            ),
            "finite_computation": (
                "Orders eleven through twenty materialize every old source unit, check "
                "all touched signatures distinct, replay every actual word and strict "
                "inverse, and compare the category totals with the formulas.  No complete "
                "area-seven path census is performed by this round's shared build."
            ),
            "high_order_replay": (
                "Orders twenty-two, fifty and one thousand retain every fixed base-table "
                "mechanism and one migrated xs014 fiber without materializing all cubic "
                "old-output parameters.  Strict inversion is additionally checked at "
                "order twenty-two.  Formula-only points are not entity enumerations."
            ),
            "exact_failure_counterexamples": (
                "No inconsistency survived the final formal replay.  An exploratory "
                "assertion that the two generated words must saturate xs014 was falsified "
                "at order eighteen, F=(0,3): the third actual word is H(1;(0,3,12,15)). "
                "A provisional p+4/p+2 parametrization of the old ternary source was also "
                "falsified by the exact signature check at order seventeen, p=0; it was "
                "replaced by the unified O=(p,n-9,n-6,n-3) theorem before witness writing. "
                "Both are precise failed exploratory statements, not final ledger errors."
            ),
            "original_problem": (
                "The strengthened deficit is information accounting on known keys.  It "
                "does not supply a target-independent second statistic or solve Type-B "
                "q,t-Catalan area-partner problem."
            ),
        },
    }


def validate_fixed_inputs():
    require(tuple(map(len, map(BASE_COLLISIONS.get, ("round209", "round210", "round211")))) ==
            (28, 19, 5), "52-key base table")
    require(formula_replay(13)["touched_collision_key_count"] == 41 and
            formula_replay(13)["actual_deficit_on_touched_keys"] == 45,
            "order-thirteen strengthened attribution")
    require(formula_replay(18)["migration_deficit_increment"] == 1 and
            formula_replay(18)["actual_deficit_on_touched_keys"] == 257,
            "order-eighteen migration")


def main():
    validate_fixed_inputs()
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
