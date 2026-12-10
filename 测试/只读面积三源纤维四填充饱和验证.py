#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 217 formal witness.

No project module or repository file is imported or read. Paths, area, complete
tableau descents, strict diagrams, the fixed area-three inputs, loss-constrained
area-seven partitions, Q/H signatures and the complete high-even decoder are
rebuilt independently. Old-family separation is inherited symbolically from
T377. Normal and optimized interpreter runs emit identical canonical JSON bytes.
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



def area_three_record(n: int, family: str, parameters: tuple[int, ...], check: bool) -> dict:
    if family == "triple_corner":
        require(len(parameters) == 3, parameters)
        i, j, h = parameters
        require(0 <= i < j < h < n, (n, parameters))
        partition = corner_partition(n, parameters)
        word = corner_word(n, parameters)
        expected = path_record(word)["descent_positions"]
    else:
        require(family == "adjacent_two_one" and len(parameters) == 1, (family, parameters))
        i = parameters[0]
        require(0 <= i <= n - 2, (n, i))
        partition_list = list(staircase(n))
        partition_list[i] -= 2
        partition_list[i + 1] -= 1
        while partition_list and partition_list[-1] == 0:
            partition_list.pop()
        partition = tuple(partition_list)
        word = ("NE" * (n - 2) + "NNNE" if i == n - 2 else
                "NE" * i + "NNNEEE" + "NE" * (n - i - 3))
        expected = sorted(odd_positions(1, 2 * i - 1) + [2 * i + 3] +
                          odd_positions(2 * i + 7, 2 * n - 1))
    actual = path_record(word)
    require(actual["area"] == 3 and actual["descent_positions"] == expected and
            sum(partition) == n * n - 3, (n, family, parameters, actual))
    if check:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word, (n, family, parameters))
    return {"word": word, "area": 3, "descent_positions": list(expected),
            "strict_partition": list(partition), "strict_inverse_checked": check}


# Fixed immutable input: (source key, area-three family, parameters, signature, word).
BASE_INPUT = (('ts001',
  'adjacent_two_one',
  (11,),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 25),
  'NENENENENENENENENENENENNNE'),
 ('ts002',
  'triple_corner',
  (10, 11, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22, 24),
  'NENENENENENENENENENENNENEN'),
 ('ts003', 'adjacent_two_one', (10,), (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23), 'NENENENENENENENENENENNNEEE'),
 ('ts004',
  'triple_corner',
  (9, 10, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22),
  'NENENENENENENENENENNENEENN'),
 ('ts005',
  'triple_corner',
  (9, 10, 11),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 22, 24),
  'NENENENENENENENENENNENENEE'),
 ('ts006',
  'triple_corner',
  (9, 11, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 24),
  'NENENENENENENENENENNEENNEN'),
 ('ts007',
  'triple_corner',
  (8, 9, 10),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 22, 25),
  'NENENENENENENENENNENENEENE'),
 ('ts008',
  'triple_corner',
  (8, 9, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 23),
  'NENENENENENENENENNENEENENN'),
 ('ts009',
  'triple_corner',
  (8, 9, 11),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 24),
  'NENENENENENENENENNENEENNEE'),
 ('ts010',
  'triple_corner',
  (8, 11, 12),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 21, 24),
  'NENENENENENENENENNEENENNEN'),
 ('ts011', 'triple_corner', (8, 10, 12), (1, 3, 5, 7, 9, 11, 13, 15, 18, 22), 'NENENENENENENENENNEENNEENN'),
 ('ts012',
  'triple_corner',
  (8, 10, 11),
  (1, 3, 5, 7, 9, 11, 13, 15, 18, 22, 24),
  'NENENENENENENENENNEENNENEE'),
 ('ts013', 'adjacent_two_one', (8,), (1, 3, 5, 7, 9, 11, 13, 15, 19, 23, 25), 'NENENENENENENENENNNEEENENE'),
 ('ts014',
  'triple_corner',
  (7, 8, 9),
  (1, 3, 5, 7, 9, 11, 13, 16, 18, 20, 23, 25),
  'NENENENENENENENNENENEENENE'),
 ('ts015',
  'triple_corner',
  (7, 8, 12),
  (1, 3, 5, 7, 9, 11, 13, 16, 18, 21, 23),
  'NENENENENENENENNENEENENENN'),
 ('ts016',
  'triple_corner',
  (7, 8, 11),
  (1, 3, 5, 7, 9, 11, 13, 16, 18, 21, 24),
  'NENENENENENENENNENEENENNEE'),
 ('ts017',
  'triple_corner',
  (7, 8, 10),
  (1, 3, 5, 7, 9, 11, 13, 16, 18, 22, 25),
  'NENENENENENENENNENEENNEENE'),
 ('ts018',
  'triple_corner',
  (7, 11, 12),
  (1, 3, 5, 7, 9, 11, 13, 16, 19, 21, 24),
  'NENENENENENENENNEENENENNEN'),
 ('ts019', 'triple_corner', (7, 10, 12), (1, 3, 5, 7, 9, 11, 13, 16, 19, 22), 'NENENENENENENENNEENENNEENN'),
 ('ts020',
  'triple_corner',
  (7, 10, 11),
  (1, 3, 5, 7, 9, 11, 13, 16, 19, 22, 24),
  'NENENENENENENENNEENENNENEE'),
 ('ts021',
  'triple_corner',
  (7, 9, 10),
  (1, 3, 5, 7, 9, 11, 13, 16, 20, 22, 25),
  'NENENENENENENENNEENNENEENE'),
 ('ts022', 'triple_corner', (7, 9, 12), (1, 3, 5, 7, 9, 11, 13, 16, 20, 23), 'NENENENENENENENNEENNEENENN'),
 ('ts023', 'triple_corner', (7, 9, 11), (1, 3, 5, 7, 9, 11, 13, 16, 20, 24), 'NENENENENENENENNEENNEENNEE'),
 ('ts024', 'adjacent_two_one', (7,), (1, 3, 5, 7, 9, 11, 13, 17, 21, 23, 25), 'NENENENENENENENNNEEENENENE'),
 ('ts025',
  'triple_corner',
  (6, 7, 8),
  (1, 3, 5, 7, 9, 11, 14, 16, 18, 21, 23, 25),
  'NENENENENENENNENENEENENENE'),
 ('ts026',
  'triple_corner',
  (6, 7, 12),
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 21, 23),
  'NENENENENENENNENEENENENENN'),
 ('ts027',
  'triple_corner',
  (6, 7, 11),
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 21, 24),
  'NENENENENENENNENEENENENNEE'),
 ('ts028',
  'triple_corner',
  (6, 7, 10),
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 22, 25),
  'NENENENENENENNENEENENNEENE'),
 ('ts029', 'triple_corner', (6, 7, 9), (1, 3, 5, 7, 9, 11, 14, 16, 20, 23, 25), 'NENENENENENENNENEENNEENENE'),
 ('ts030',
  'triple_corner',
  (6, 11, 12),
  (1, 3, 5, 7, 9, 11, 14, 17, 19, 21, 24),
  'NENENENENENENNEENENENENNEN'),
 ('ts031', 'triple_corner', (6, 10, 12), (1, 3, 5, 7, 9, 11, 14, 17, 19, 22), 'NENENENENENENNEENENENNEENN'),
 ('ts032',
  'triple_corner',
  (6, 10, 11),
  (1, 3, 5, 7, 9, 11, 14, 17, 19, 22, 24),
  'NENENENENENENNEENENENNENEE'),
 ('ts033',
  'triple_corner',
  (6, 9, 10),
  (1, 3, 5, 7, 9, 11, 14, 17, 20, 22, 25),
  'NENENENENENENNEENENNENEENE'),
 ('ts034', 'triple_corner', (6, 9, 12), (1, 3, 5, 7, 9, 11, 14, 17, 20, 23), 'NENENENENENENNEENENNEENENN'),
 ('ts035', 'triple_corner', (6, 9, 11), (1, 3, 5, 7, 9, 11, 14, 17, 20, 24), 'NENENENENENENNEENENNEENNEE'),
 ('ts036', 'triple_corner', (6, 8, 9), (1, 3, 5, 7, 9, 11, 14, 18, 20, 23, 25), 'NENENENENENENNEENNENEENENE'),
 ('ts037', 'triple_corner', (6, 8, 12), (1, 3, 5, 7, 9, 11, 14, 18, 21, 23), 'NENENENENENENNEENNEENENENN'),
 ('ts038', 'triple_corner', (6, 8, 11), (1, 3, 5, 7, 9, 11, 14, 18, 21, 24), 'NENENENENENENNEENNEENENNEE'),
 ('ts039', 'triple_corner', (6, 8, 10), (1, 3, 5, 7, 9, 11, 14, 18, 22, 25), 'NENENENENENENNEENNEENNEENE'),
 ('ts040', 'adjacent_two_one', (6,), (1, 3, 5, 7, 9, 11, 15, 19, 21, 23, 25), 'NENENENENENENNNEEENENENENE'),
 ('ts041',
  'triple_corner',
  (5, 6, 7),
  (1, 3, 5, 7, 9, 12, 14, 16, 19, 21, 23, 25),
  'NENENENENENNENENEENENENENE'),
 ('ts042',
  'triple_corner',
  (5, 6, 12),
  (1, 3, 5, 7, 9, 12, 14, 17, 19, 21, 23),
  'NENENENENENNENEENENENENENN'),
 ('ts043',
  'triple_corner',
  (5, 6, 11),
  (1, 3, 5, 7, 9, 12, 14, 17, 19, 21, 24),
  'NENENENENENNENEENENENENNEE'),
 ('ts044',
  'triple_corner',
  (5, 6, 10),
  (1, 3, 5, 7, 9, 12, 14, 17, 19, 22, 25),
  'NENENENENENNENEENENENNEENE'),
 ('ts045', 'triple_corner', (5, 6, 9), (1, 3, 5, 7, 9, 12, 14, 17, 20, 23, 25), 'NENENENENENNENEENENNEENENE'),
 ('ts046', 'triple_corner', (5, 6, 8), (1, 3, 5, 7, 9, 12, 14, 18, 21, 23, 25), 'NENENENENENNENEENNEENENENE'),
 ('ts047',
  'triple_corner',
  (5, 11, 12),
  (1, 3, 5, 7, 9, 12, 15, 17, 19, 21, 24),
  'NENENENENENNEENENENENENNEN'),
 ('ts048', 'triple_corner', (5, 10, 12), (1, 3, 5, 7, 9, 12, 15, 17, 19, 22), 'NENENENENENNEENENENENNEENN'),
 ('ts049',
  'triple_corner',
  (5, 10, 11),
  (1, 3, 5, 7, 9, 12, 15, 17, 19, 22, 24),
  'NENENENENENNEENENENENNENEE'),
 ('ts050',
  'triple_corner',
  (5, 9, 10),
  (1, 3, 5, 7, 9, 12, 15, 17, 20, 22, 25),
  'NENENENENENNEENENENNENEENE'),
 ('ts051', 'triple_corner', (5, 9, 12), (1, 3, 5, 7, 9, 12, 15, 17, 20, 23), 'NENENENENENNEENENENNEENENN'),
 ('ts052', 'triple_corner', (5, 9, 11), (1, 3, 5, 7, 9, 12, 15, 17, 20, 24), 'NENENENENENNEENENENNEENNEE'),
 ('ts053', 'triple_corner', (5, 8, 9), (1, 3, 5, 7, 9, 12, 15, 18, 20, 23, 25), 'NENENENENENNEENENNENEENENE'),
 ('ts054', 'triple_corner', (5, 8, 12), (1, 3, 5, 7, 9, 12, 15, 18, 21, 23), 'NENENENENENNEENENNEENENENN'),
 ('ts055', 'triple_corner', (5, 8, 11), (1, 3, 5, 7, 9, 12, 15, 18, 21, 24), 'NENENENENENNEENENNEENENNEE'),
 ('ts056', 'triple_corner', (5, 8, 10), (1, 3, 5, 7, 9, 12, 15, 18, 22, 25), 'NENENENENENNEENENNEENNEENE'),
 ('ts057', 'triple_corner', (5, 7, 8), (1, 3, 5, 7, 9, 12, 16, 18, 21, 23, 25), 'NENENENENENNEENNENEENENENE'),
 ('ts058', 'triple_corner', (5, 7, 12), (1, 3, 5, 7, 9, 12, 16, 19, 21, 23), 'NENENENENENNEENNEENENENENN'),
 ('ts059', 'triple_corner', (5, 7, 11), (1, 3, 5, 7, 9, 12, 16, 19, 21, 24), 'NENENENENENNEENNEENENENNEE'),
 ('ts060', 'triple_corner', (5, 7, 10), (1, 3, 5, 7, 9, 12, 16, 19, 22, 25), 'NENENENENENNEENNEENENNEENE'),
 ('ts061', 'triple_corner', (5, 7, 9), (1, 3, 5, 7, 9, 12, 16, 20, 23, 25), 'NENENENENENNEENNEENNEENENE'),
 ('ts062', 'adjacent_two_one', (5,), (1, 3, 5, 7, 9, 13, 17, 19, 21, 23, 25), 'NENENENENENNNEEENENENENENE'),
 ('ts063',
  'triple_corner',
  (4, 5, 12),
  (1, 3, 5, 7, 10, 12, 15, 17, 19, 21, 23),
  'NENENENENNENEENENENENENENN'),
 ('ts064',
  'triple_corner',
  (4, 5, 9),
  (1, 3, 5, 7, 10, 12, 15, 17, 20, 23, 25),
  'NENENENENNENEENENENNEENENE'),
 ('ts065',
  'triple_corner',
  (4, 5, 8),
  (1, 3, 5, 7, 10, 12, 15, 18, 21, 23, 25),
  'NENENENENNENEENENNEENENENE'),
 ('ts066',
  'triple_corner',
  (4, 11, 12),
  (1, 3, 5, 7, 10, 13, 15, 17, 19, 21, 24),
  'NENENENENNEENENENENENENNEN'),
 ('ts067', 'triple_corner', (4, 10, 12), (1, 3, 5, 7, 10, 13, 15, 17, 19, 22), 'NENENENENNEENENENENENNEENN'),
 ('ts068',
  'triple_corner',
  (4, 10, 11),
  (1, 3, 5, 7, 10, 13, 15, 17, 19, 22, 24),
  'NENENENENNEENENENENENNENEE'),
 ('ts069',
  'triple_corner',
  (4, 9, 10),
  (1, 3, 5, 7, 10, 13, 15, 17, 20, 22, 25),
  'NENENENENNEENENENENNENEENE'),
 ('ts070', 'triple_corner', (4, 9, 12), (1, 3, 5, 7, 10, 13, 15, 17, 20, 23), 'NENENENENNEENENENENNEENENN'),
 ('ts071', 'triple_corner', (4, 9, 11), (1, 3, 5, 7, 10, 13, 15, 17, 20, 24), 'NENENENENNEENENENENNEENNEE'),
 ('ts072',
  'triple_corner',
  (4, 8, 9),
  (1, 3, 5, 7, 10, 13, 15, 18, 20, 23, 25),
  'NENENENENNEENENENNENEENENE'),
 ('ts073', 'triple_corner', (4, 8, 12), (1, 3, 5, 7, 10, 13, 15, 18, 21, 23), 'NENENENENNEENENENNEENENENN'),
 ('ts074', 'triple_corner', (4, 8, 11), (1, 3, 5, 7, 10, 13, 15, 18, 21, 24), 'NENENENENNEENENENNEENENNEE'),
 ('ts075', 'triple_corner', (4, 8, 10), (1, 3, 5, 7, 10, 13, 15, 18, 22, 25), 'NENENENENNEENENENNEENNEENE'),
 ('ts076',
  'triple_corner',
  (4, 7, 8),
  (1, 3, 5, 7, 10, 13, 16, 18, 21, 23, 25),
  'NENENENENNEENENNENEENENENE'),
 ('ts077', 'triple_corner', (4, 7, 12), (1, 3, 5, 7, 10, 13, 16, 19, 21, 23), 'NENENENENNEENENNEENENENENN'),
 ('ts078', 'triple_corner', (4, 7, 11), (1, 3, 5, 7, 10, 13, 16, 19, 21, 24), 'NENENENENNEENENNEENENENNEE'),
 ('ts079', 'triple_corner', (4, 7, 10), (1, 3, 5, 7, 10, 13, 16, 19, 22, 25), 'NENENENENNEENENNEENENNEENE'),
 ('ts080', 'triple_corner', (4, 7, 9), (1, 3, 5, 7, 10, 13, 16, 20, 23, 25), 'NENENENENNEENENNEENNEENENE'),
 ('ts081', 'adjacent_two_one', (4,), (1, 3, 5, 7, 11, 15, 17, 19, 21, 23, 25), 'NENENENENNNEEENENENENENENE'),
 ('ts082',
  'triple_corner',
  (3, 4, 5),
  (1, 3, 5, 8, 10, 12, 15, 17, 19, 21, 23, 25),
  'NENENENNENENEENENENENENENE'),
 ('ts083',
  'triple_corner',
  (3, 4, 12),
  (1, 3, 5, 8, 10, 13, 15, 17, 19, 21, 23),
  'NENENENNENEENENENENENENENN'),
 ('ts084',
  'triple_corner',
  (3, 4, 11),
  (1, 3, 5, 8, 10, 13, 15, 17, 19, 21, 24),
  'NENENENNENEENENENENENENNEE'),
 ('ts085',
  'triple_corner',
  (3, 4, 10),
  (1, 3, 5, 8, 10, 13, 15, 17, 19, 22, 25),
  'NENENENNENEENENENENENNEENE'),
 ('ts086',
  'triple_corner',
  (3, 4, 9),
  (1, 3, 5, 8, 10, 13, 15, 17, 20, 23, 25),
  'NENENENNENEENENENENNEENENE'),
 ('ts087',
  'triple_corner',
  (3, 4, 8),
  (1, 3, 5, 8, 10, 13, 15, 18, 21, 23, 25),
  'NENENENNENEENENENNEENENENE'),
 ('ts088',
  'triple_corner',
  (3, 4, 7),
  (1, 3, 5, 8, 10, 13, 16, 19, 21, 23, 25),
  'NENENENNENEENENNEENENENENE'),
 ('ts089',
  'triple_corner',
  (3, 11, 12),
  (1, 3, 5, 8, 11, 13, 15, 17, 19, 21, 24),
  'NENENENNEENENENENENENENNEN'),
 ('ts090', 'triple_corner', (3, 10, 12), (1, 3, 5, 8, 11, 13, 15, 17, 19, 22), 'NENENENNEENENENENENENNEENN'),
 ('ts091',
  'triple_corner',
  (3, 10, 11),
  (1, 3, 5, 8, 11, 13, 15, 17, 19, 22, 24),
  'NENENENNEENENENENENENNENEE'),
 ('ts092',
  'triple_corner',
  (3, 9, 10),
  (1, 3, 5, 8, 11, 13, 15, 17, 20, 22, 25),
  'NENENENNEENENENENENNENEENE'),
 ('ts093', 'triple_corner', (3, 9, 12), (1, 3, 5, 8, 11, 13, 15, 17, 20, 23), 'NENENENNEENENENENENNEENENN'),
 ('ts094', 'triple_corner', (3, 9, 11), (1, 3, 5, 8, 11, 13, 15, 17, 20, 24), 'NENENENNEENENENENENNEENNEE'),
 ('ts095',
  'triple_corner',
  (3, 8, 9),
  (1, 3, 5, 8, 11, 13, 15, 18, 20, 23, 25),
  'NENENENNEENENENENNENEENENE'),
 ('ts096', 'triple_corner', (3, 8, 12), (1, 3, 5, 8, 11, 13, 15, 18, 21, 23), 'NENENENNEENENENENNEENENENN'),
 ('ts097', 'triple_corner', (3, 8, 11), (1, 3, 5, 8, 11, 13, 15, 18, 21, 24), 'NENENENNEENENENENNEENENNEE'),
 ('ts098', 'triple_corner', (3, 8, 10), (1, 3, 5, 8, 11, 13, 15, 18, 22, 25), 'NENENENNEENENENENNEENNEENE'),
 ('ts099',
  'triple_corner',
  (3, 7, 8),
  (1, 3, 5, 8, 11, 13, 16, 18, 21, 23, 25),
  'NENENENNEENENENNENEENENENE'),
 ('ts100', 'triple_corner', (3, 7, 12), (1, 3, 5, 8, 11, 13, 16, 19, 21, 23), 'NENENENNEENENENNEENENENENN'),
 ('ts101', 'triple_corner', (3, 7, 11), (1, 3, 5, 8, 11, 13, 16, 19, 21, 24), 'NENENENNEENENENNEENENENNEE'),
 ('ts102', 'triple_corner', (3, 7, 10), (1, 3, 5, 8, 11, 13, 16, 19, 22, 25), 'NENENENNEENENENNEENENNEENE'),
 ('ts103', 'triple_corner', (3, 7, 9), (1, 3, 5, 8, 11, 13, 16, 20, 23, 25), 'NENENENNEENENENNEENNEENENE'),
 ('ts104',
  'triple_corner',
  (3, 6, 7),
  (1, 3, 5, 8, 11, 14, 16, 19, 21, 23, 25),
  'NENENENNEENENNENEENENENENE'),
 ('ts105', 'triple_corner', (3, 6, 12), (1, 3, 5, 8, 11, 14, 17, 19, 21, 23), 'NENENENNEENENNEENENENENENN'),
 ('ts106', 'triple_corner', (3, 6, 9), (1, 3, 5, 8, 11, 14, 17, 20, 23, 25), 'NENENENNEENENNEENENNEENENE'),
 ('ts107', 'triple_corner', (3, 6, 8), (1, 3, 5, 8, 11, 14, 18, 21, 23, 25), 'NENENENNEENENNEENNEENENENE'),
 ('ts108', 'triple_corner', (3, 5, 12), (1, 3, 5, 8, 12, 15, 17, 19, 21, 23), 'NENENENNEENNEENENENENENENN'),
 ('ts109', 'triple_corner', (3, 5, 9), (1, 3, 5, 8, 12, 15, 17, 20, 23, 25), 'NENENENNEENNEENENENNEENENE'),
 ('ts110', 'triple_corner', (3, 5, 8), (1, 3, 5, 8, 12, 15, 18, 21, 23, 25), 'NENENENNEENNEENENNEENENENE'),
 ('ts111', 'adjacent_two_one', (3,), (1, 3, 5, 9, 13, 15, 17, 19, 21, 23, 25), 'NENENENNNEEENENENENENENENE'),
 ('ts112',
  'triple_corner',
  (2, 3, 4),
  (1, 3, 6, 8, 10, 13, 15, 17, 19, 21, 23, 25),
  'NENENNENENEENENENENENENENE'),
 ('ts113',
  'triple_corner',
  (2, 3, 12),
  (1, 3, 6, 8, 11, 13, 15, 17, 19, 21, 23),
  'NENENNENEENENENENENENENENN'),
 ('ts114',
  'triple_corner',
  (2, 3, 11),
  (1, 3, 6, 8, 11, 13, 15, 17, 19, 21, 24),
  'NENENNENEENENENENENENENNEE'),
 ('ts115',
  'triple_corner',
  (2, 3, 10),
  (1, 3, 6, 8, 11, 13, 15, 17, 19, 22, 25),
  'NENENNENEENENENENENENNEENE'),
 ('ts116',
  'triple_corner',
  (2, 3, 9),
  (1, 3, 6, 8, 11, 13, 15, 17, 20, 23, 25),
  'NENENNENEENENENENENNEENENE'),
 ('ts117',
  'triple_corner',
  (2, 3, 8),
  (1, 3, 6, 8, 11, 13, 15, 18, 21, 23, 25),
  'NENENNENEENENENENNEENENENE'),
 ('ts118',
  'triple_corner',
  (2, 3, 7),
  (1, 3, 6, 8, 11, 13, 16, 19, 21, 23, 25),
  'NENENNENEENENENNEENENENENE'),
 ('ts119',
  'triple_corner',
  (2, 3, 6),
  (1, 3, 6, 8, 11, 14, 17, 19, 21, 23, 25),
  'NENENNENEENENNEENENENENENE'),
 ('ts120',
  'triple_corner',
  (2, 3, 5),
  (1, 3, 6, 8, 12, 15, 17, 19, 21, 23, 25),
  'NENENNENEENNEENENENENENENE'),
 ('ts121',
  'triple_corner',
  (2, 11, 12),
  (1, 3, 6, 9, 11, 13, 15, 17, 19, 21, 24),
  'NENENNEENENENENENENENENNEN'),
 ('ts122', 'triple_corner', (2, 10, 12), (1, 3, 6, 9, 11, 13, 15, 17, 19, 22), 'NENENNEENENENENENENENNEENN'),
 ('ts123',
  'triple_corner',
  (2, 10, 11),
  (1, 3, 6, 9, 11, 13, 15, 17, 19, 22, 24),
  'NENENNEENENENENENENENNENEE'),
 ('ts124',
  'triple_corner',
  (2, 9, 10),
  (1, 3, 6, 9, 11, 13, 15, 17, 20, 22, 25),
  'NENENNEENENENENENENNENEENE'),
 ('ts125', 'triple_corner', (2, 9, 12), (1, 3, 6, 9, 11, 13, 15, 17, 20, 23), 'NENENNEENENENENENENNEENENN'),
 ('ts126', 'triple_corner', (2, 9, 11), (1, 3, 6, 9, 11, 13, 15, 17, 20, 24), 'NENENNEENENENENENENNEENNEE'),
 ('ts127',
  'triple_corner',
  (2, 8, 9),
  (1, 3, 6, 9, 11, 13, 15, 18, 20, 23, 25),
  'NENENNEENENENENENNENEENENE'),
 ('ts128', 'triple_corner', (2, 8, 12), (1, 3, 6, 9, 11, 13, 15, 18, 21, 23), 'NENENNEENENENENENNEENENENN'),
 ('ts129', 'triple_corner', (2, 8, 11), (1, 3, 6, 9, 11, 13, 15, 18, 21, 24), 'NENENNEENENENENENNEENENNEE'),
 ('ts130', 'triple_corner', (2, 8, 10), (1, 3, 6, 9, 11, 13, 15, 18, 22, 25), 'NENENNEENENENENENNEENNEENE'),
 ('ts131',
  'triple_corner',
  (2, 7, 8),
  (1, 3, 6, 9, 11, 13, 16, 18, 21, 23, 25),
  'NENENNEENENENENNENEENENENE'),
 ('ts132', 'triple_corner', (2, 7, 12), (1, 3, 6, 9, 11, 13, 16, 19, 21, 23), 'NENENNEENENENENNEENENENENN'),
 ('ts133', 'triple_corner', (2, 7, 11), (1, 3, 6, 9, 11, 13, 16, 19, 21, 24), 'NENENNEENENENENNEENENENNEE'),
 ('ts134', 'triple_corner', (2, 7, 10), (1, 3, 6, 9, 11, 13, 16, 19, 22, 25), 'NENENNEENENENENNEENENNEENE'),
 ('ts135', 'triple_corner', (2, 7, 9), (1, 3, 6, 9, 11, 13, 16, 20, 23, 25), 'NENENNEENENENENNEENNEENENE'),
 ('ts136',
  'triple_corner',
  (2, 6, 7),
  (1, 3, 6, 9, 11, 14, 16, 19, 21, 23, 25),
  'NENENNEENENENNENEENENENENE'),
 ('ts137', 'triple_corner', (2, 6, 12), (1, 3, 6, 9, 11, 14, 17, 19, 21, 23), 'NENENNEENENENNEENENENENENN'),
 ('ts138', 'triple_corner', (2, 6, 11), (1, 3, 6, 9, 11, 14, 17, 19, 21, 24), 'NENENNEENENENNEENENENENNEE'),
 ('ts139', 'triple_corner', (2, 6, 10), (1, 3, 6, 9, 11, 14, 17, 19, 22, 25), 'NENENNEENENENNEENENENNEENE'),
 ('ts140', 'triple_corner', (2, 6, 9), (1, 3, 6, 9, 11, 14, 17, 20, 23, 25), 'NENENNEENENENNEENENNEENENE'),
 ('ts141', 'triple_corner', (2, 6, 8), (1, 3, 6, 9, 11, 14, 18, 21, 23, 25), 'NENENNEENENENNEENNEENENENE'),
 ('ts142',
  'triple_corner',
  (2, 5, 6),
  (1, 3, 6, 9, 12, 14, 17, 19, 21, 23, 25),
  'NENENNEENENNENEENENENENENE'),
 ('ts143', 'triple_corner', (2, 5, 12), (1, 3, 6, 9, 12, 15, 17, 19, 21, 23), 'NENENNEENENNEENENENENENENN'),
 ('ts144', 'triple_corner', (2, 5, 11), (1, 3, 6, 9, 12, 15, 17, 19, 21, 24), 'NENENNEENENNEENENENENENNEE'),
 ('ts145', 'triple_corner', (2, 5, 10), (1, 3, 6, 9, 12, 15, 17, 19, 22, 25), 'NENENNEENENNEENENENENNEENE'),
 ('ts146', 'triple_corner', (2, 5, 9), (1, 3, 6, 9, 12, 15, 17, 20, 23, 25), 'NENENNEENENNEENENENNEENENE'),
 ('ts147', 'triple_corner', (2, 5, 8), (1, 3, 6, 9, 12, 15, 18, 21, 23, 25), 'NENENNEENENNEENENNEENENENE'),
 ('ts148', 'triple_corner', (2, 5, 7), (1, 3, 6, 9, 12, 16, 19, 21, 23, 25), 'NENENNEENENNEENNEENENENENE'),
 ('ts149',
  'triple_corner',
  (2, 4, 5),
  (1, 3, 6, 10, 12, 15, 17, 19, 21, 23, 25),
  'NENENNEENNENEENENENENENENE'),
 ('ts150', 'triple_corner', (2, 4, 12), (1, 3, 6, 10, 13, 15, 17, 19, 21, 23), 'NENENNEENNEENENENENENENENN'),
 ('ts151', 'triple_corner', (2, 4, 11), (1, 3, 6, 10, 13, 15, 17, 19, 21, 24), 'NENENNEENNEENENENENENENNEE'),
 ('ts152', 'triple_corner', (2, 4, 10), (1, 3, 6, 10, 13, 15, 17, 19, 22, 25), 'NENENNEENNEENENENENENNEENE'),
 ('ts153', 'triple_corner', (2, 4, 9), (1, 3, 6, 10, 13, 15, 17, 20, 23, 25), 'NENENNEENNEENENENENNEENENE'),
 ('ts154', 'triple_corner', (2, 4, 8), (1, 3, 6, 10, 13, 15, 18, 21, 23, 25), 'NENENNEENNEENENENNEENENENE'),
 ('ts155', 'triple_corner', (2, 4, 7), (1, 3, 6, 10, 13, 16, 19, 21, 23, 25), 'NENENNEENNEENENNEENENENENE'))


# Shared theorem body; every primitive above is independent.
FULL_REPLAY_ORDERS = tuple(range(21, 25))
COMPLETE_CENSUS_ORDERS = (21, 22)
HIGH_ORDER_REPLAY_ORDERS = (50, 100, 1000)
EXPECTED_BASE_FAMILY_COUNTS = {"triple_corner": 147, "adjacent_two_one": 8}
EXPECTED_LIFTED_FAMILY_COUNTS = {"seven_corners": 147, "two_one_four_singles": 8}
BASE_HEAVY_OFFSETS = (3, 4, 5, 6, 7, 8, 10, 11)
EXPECTED_COMPLETE_CENSUS_COUNTS = {21: 200980, 22: 280707}


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def validate_rows(n: int, rows: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n)
    require(type(rows) is tuple and list(rows) == sorted(set(rows)) and
            all(type(row) is int and 0 <= row < n for row in rows), (n, rows))
    return rows


def reading_decoration(
        n: int, reading: tuple[str, tuple[int, ...]]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Return support and heavy rows for the two high-even area-seven families."""
    validate_order(n, 21)
    family, parameters = reading
    if family == "seven_corners":
        require(len(parameters) == 7, reading)
        support = validate_rows(n, tuple(parameters))
        require(len(support) == 7, reading)
        return support, ()
    require(family == "two_one_four_singles" and len(parameters) == 5, reading)
    h, singles = parameters[0], tuple(parameters[1:])
    require(type(h) is int and 0 <= h <= n - 2, reading)
    singles = validate_rows(n, singles)
    require(len(singles) == 4 and not {h, h + 1} & set(singles), reading)
    support = tuple(sorted((h, h + 1, *singles)))
    require(len(support) == 6, reading)
    return support, (h,)


def area_seven_partition(n: int, reading: tuple[str, tuple[int, ...]]) -> tuple[int, ...]:
    support, heavy = reading_decoration(n, reading)
    partition = decorated_partition(n, support, heavy)
    require(n * n - sum(partition) == 7, (n, reading))
    return partition


def area_seven_components(
        n: int, reading: tuple[str, tuple[int, ...]]) -> tuple[set[int], set[int]]:
    support, heavy = reading_decoration(n, reading)
    return decorated_components(n, support, heavy)


def area_seven_signature_fast(
        n: int, reading: tuple[str, tuple[int, ...]]) -> tuple[int, ...]:
    """The proved Z/E formula, without rebuilding the strict partition in a census."""
    validate_order(n, 21)
    family, parameters = reading
    if family == "seven_corners":
        support = validate_rows(n, tuple(parameters))
        require(len(support) == 7, reading)
        heavy = ()
    else:
        require(family == "two_one_four_singles" and len(parameters) == 5, reading)
        h = parameters[0]
        singles = tuple(parameters[1:])
        require(type(h) is int and 0 <= h <= n - 2, reading)
        require(validate_rows(n, singles) == singles and len(singles) == 4 and
                not {h, h + 1} & set(singles), reading)
        support = tuple(sorted((h, h + 1, *singles)))
        heavy = (h,)
    heavy_set = set(heavy)
    zero = ((set(support) - {row + 1 for row in heavy}) |
            run_successors(n, support))
    even = {2 * row + 2 for row in support
            if row < n - 1 and row not in heavy_set and row - 1 not in heavy_set}
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(odd | even))


def area_seven_record(
        n: int, reading: tuple[str, tuple[int, ...]], check: bool) -> dict:
    support, heavy = reading_decoration(n, reading)
    partition = area_seven_partition(n, reading)
    record = decorated_record(n, support, heavy, check, include_partition=True)
    require(tuple(record["strict_partition"]) == partition and record["area"] == 7 and
            tuple(record["descent_positions"]) == area_seven_signature_fast(n, reading),
            (n, reading, record))
    return {"family": reading[0], "parameters": list(reading[1]), **record}


def decode_area_seven_high_even_signature_slow(
        n: int, signature: list[int]) -> list[tuple[str, tuple[int, ...]]]:
    """Complete inverse in the proved high-even scope; reject every other input."""
    validate_order(n, 21)
    require(type(signature) is list and
            all(type(position) is int for position in signature), (n, signature))
    require(signature == sorted(set(signature)) and
            all(1 <= position < 2 * n for position in signature), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    require(len(even) >= 4, (n, signature, "outside the high-even scope"))
    candidates = []
    if len(even) in (6, 7):
        rows = [(position - 2) // 2 for position in even]
        if len(rows) == 6:
            rows.append(n - 1)
        if (len(rows) == 7 and rows == sorted(set(rows)) and
                0 <= rows[0] <= rows[-1] < n):
            reading = ("seven_corners", tuple(rows))
            if tuple(signature) == area_seven_signature_fast(n, reading):
                candidates.append(reading)
    elif len(even) == 4:
        singles = tuple((position - 2) // 2 for position in even)
        if (singles == tuple(sorted(set(singles))) and
                0 <= singles[0] <= singles[-1] < n - 1):
            for h in range(n - 1):
                if {h, h + 1} & set(singles):
                    continue
                reading = ("two_one_four_singles", (h, *singles))
                if tuple(signature) == area_seven_signature_fast(n, reading):
                    candidates.append(reading)
    return sorted(set(candidates))


def decode_area_seven_high_even_signature(
        n: int, signature: list[int]) -> list[tuple[str, tuple[int, ...]]]:
    """Equivalent H scan using odd-zero rows as a non-candidate-eliminating screen.

    The screen only avoids signature construction on rows whose already proved Z
    set differs.  Every accepted candidate is checked against the full signature.
    """
    validate_order(n, 21)
    require(type(signature) is list and signature == sorted(set(signature)) and
            all(type(position) is int and 1 <= position < 2 * n for position in signature),
            (n, signature))
    even = [position for position in signature if position % 2 == 0]
    require(len(even) >= 4, (n, signature, "outside the high-even scope"))
    if len(even) != 4:
        return decode_area_seven_high_even_signature_slow(n, signature)
    singles = tuple((position - 2) // 2 for position in even)
    if not (singles == tuple(sorted(set(singles))) and
            0 <= singles[0] <= singles[-1] < n - 1):
        return []
    target_zero = set(odd_zero_rows(n, signature))
    candidates = []
    for h in range(n - 1):
        if {h, h + 1} & set(singles):
            continue
        support = tuple(sorted((h, h + 1, *singles)))
        zero = (set(support) - {h + 1}) | run_successors(n, support)
        if zero != target_zero:
            continue
        reading = ("two_one_four_singles", (h, *singles))
        if tuple(signature) == area_seven_signature_fast(n, reading):
            candidates.append(reading)
    return sorted(set(candidates))


def quadruple_padding_cell_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return safe_binomial(n - 17, 4)


def is_quadruple_padding_cell(n: int, F: tuple[int, int, int, int]) -> bool:
    return (type(n) is int and n >= 21 and type(F) is tuple and len(F) == 4 and
            all(type(row) is int for row in F) and
            0 <= F[0] and all(right - left >= 2 for left, right in zip(F, F[1:])) and
            F[-1] <= n - 15)


def quadruple_padding_cell_by_index(n: int, index: int) -> tuple[int, int, int, int]:
    """Lexicographic unranking through (a,b,c,d) |-> (a,b-1,c-2,d-3)."""
    require(type(index) is int and 0 <= index < quadruple_padding_cell_count(n),
            (n, index))
    size = n - 17
    ordinary = []
    start = 0
    for position in range(4):
        remaining = 4 - position
        for value in range(start, size - remaining + 1):
            count = safe_binomial(size - value - 1, remaining - 1)
            if index < count:
                ordinary.append(value)
                start = value + 1
                break
            index -= count
        else:
            require(False, (n, index, ordinary))
    result = tuple(value + position for position, value in enumerate(ordinary))
    require(is_quadruple_padding_cell(n, result), (n, index, result))
    return result


def quadruple_padding_cells(n: int) -> tuple[tuple[int, int, int, int], ...]:
    require(type(n) is int and n >= 1, n)
    if n < 21:
        return ()
    return tuple(quadruple_padding_cell_by_index(n, index)
                 for index in range(quadruple_padding_cell_count(n)))


def low_even_rows(k: int, signature: tuple[int, ...]) -> tuple[int, ...]:
    require(type(k) is int and k >= 0 and type(signature) is tuple, (k, signature))
    return tuple((position - 2) // 2 for position in signature
                 if position % 2 == 0 and 2 <= position <= 2 * k)


def mapped_reading(
        n: int, F: tuple[int, int, int, int], family: str,
        parameters: tuple[int, ...]) -> tuple[str, tuple[int, ...]]:
    require(is_quadruple_padding_cell(n, F), (n, F))
    k = n - 13
    if family == "triple_corner":
        require(len(parameters) == 3, parameters)
        i, j, h = parameters
        require(0 <= i < j < h < 13, parameters)
        rows = tuple(F) + (k + i, k + j, k + h)
        require(len(rows) == 7 and list(rows) == sorted(set(rows)) and rows[-1] < n,
                (n, F, parameters, rows))
        return "seven_corners", rows
    require(family == "adjacent_two_one" and len(parameters) == 1,
            (family, parameters))
    i = parameters[0]
    require(i in BASE_HEAVY_OFFSETS, i)
    h = k + i
    require(n - 10 <= h <= n - 2 and not {h, h + 1} & set(F), (n, F, i, h))
    return "two_one_four_singles", (h, *F)


def base_census() -> dict:
    rows = []
    counts = collections.Counter()
    for code, family, parameters, signature, word in BASE_INPUT:
        record = area_three_record(13, family, parameters, True)
        require(record["word"] == word and record["area"] == 3 and
                tuple(record["descent_positions"]) == signature and
                record["strict_inverse_checked"], (code, record))
        counts[family] += 1
        rows.append({"source_key_code": code, "base_family": family,
                     "base_parameters": list(parameters),
                     "base_descent_positions": list(signature),
                     "base_word": word, "base_area": 3, "base_fiber_size": 1,
                     "base_strict_partition": record["strict_partition"]})
    require(len(rows) == 155 and dict(counts) == EXPECTED_BASE_FAMILY_COUNTS, counts)
    require(len({row["source_key_code"] for row in rows}) == 155 and
            len({row["base_word"] for row in rows}) == 155 and
            len({tuple(row["base_descent_positions"]) for row in rows}) == 155, rows)
    require([row["source_key_code"] for row in rows] ==
            [f"ts{index:03d}" for index in range(1, 156)], rows)
    return {"order": 13, "source_key_count": 155, "source_path_count": 155,
            "source_family_counts": dict(counts), "fixed_input_used": True,
            "complete_area_three_decoder_checked": True, "source_keys": rows}


def symbolic_certificates() -> list[dict]:
    rows = []
    for code, family, parameters, _signature, _word in BASE_INPUT:
        if family == "triple_corner":
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "seven_corners",
                         "lifted_parameter_formula": "(r,s,t,u,k+i,k+j,k+h)",
                         "quadruple_padding_count": 4,
                         "lifted_even_descent_count": "six or seven",
                         "collision_exclusion": "the even set recovers all seven rows, appending n-1 exactly when needed; every other area-seven loss family has at most three even descents",
                         "exact_singleton_at_every_order": True})
        else:
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "two_one_four_singles",
                         "lifted_parameter_formula": "(k+i,r,s,t,u)",
                         "heavy_row_formula": "n-13+i",
                         "heavy_row_minimum": "n-10",
                         "ordinary_single_rows": "F={r,s,t,u}",
                         "quadruple_padding_count": 4,
                         "lifted_even_descent_count": 4,
                         "collision_exclusion": "the four even descents recover F; any alternative heavy start is at least n-13 and isolated from F, and equality of the high zero-row increments forces the same start",
                         "exact_singleton_at_every_order": True})
    require(len(rows) == 155 and
            collections.Counter(row["lifted_family"] for row in rows) ==
            EXPECTED_LIFTED_FAMILY_COUNTS, rows)
    return rows


def unit_replay(n: int, F: tuple[int, int, int, int], check_strict_inverse: bool,
                optimized: bool = True) -> dict:
    require(type(check_strict_inverse) is bool and type(optimized) is bool and
            is_quadruple_padding_cell(n, F), (n, F, check_strict_inverse, optimized))
    k = n - 13
    certificates = []
    family_counts = collections.Counter()
    for code, base_family, parameters, base_signature, base_word in BASE_INPUT:
        reading = mapped_reading(n, F, base_family, parameters)
        mapped = area_seven_record(n, reading, check_strict_inverse)
        constructed = generalized_word(n, base_word, F)
        base_partition = root_filter_partition(13, base_word)
        partition = generalized_partition(n, base_partition, F)
        signature = generalized_signature(k, base_signature, F)
        actual = path_record(constructed)
        require(mapped["word"] == constructed and
                mapped["area"] == actual["area"] == 7 and
                tuple(mapped["descent_positions"]) ==
                tuple(actual["descent_positions"]) == signature and
                tuple(mapped["strict_partition"]) == partition,
                (n, F, code, reading))
        decoder = (decode_area_seven_high_even_signature if optimized else
                   decode_area_seven_high_even_signature_slow)
        require(decoder(n, list(signature)) == [reading],
                (n, F, code, reading, decoder(n, list(signature))))
        if check_strict_inverse:
            require(root_filter_partition(n, constructed) == partition and
                    path_from_partition(n, partition) == constructed, (n, F, code))
        require(low_even_rows(k, signature) == F, (n, F, code, signature))
        family, lifted_parameters = reading
        family_counts[family] += 1
        certificates.append({"source_key_code": code, "base_family": base_family,
                             "base_parameters": list(parameters),
                             "lifted_family": family,
                             "lifted_parameters": list(lifted_parameters),
                             "descent_positions": list(signature),
                             "actual_words": [constructed],
                             "actual_global_fiber_size": 1, "actual_key_deficit": 0,
                             "is_actual_collision_key": False,
                             "additional_actual_source_words": [],
                             "additional_actual_source_word_count": 0,
                             "strict_inverse_checked": check_strict_inverse,
                             "complete_area_seven_high_even_decoder_checked": True,
                             "optimized_odd_zero_screen_used": optimized,
                             "exact_singleton_at_this_unit": True})
    require(dict(family_counts) == EXPECTED_LIFTED_FAMILY_COUNTS and
            len({tuple(row["descent_positions"]) for row in certificates}) == 155 and
            len({row["actual_words"][0] for row in certificates}) == 155,
            (n, F, family_counts))
    return {"order": n, "k": k, "padding_rows": list(F), "padding_size": 4,
            "source_area": 7, "selected_source_key_count": 155,
            "selected_source_path_count": 155,
            "source_family_counts": dict(family_counts),
            "actual_collision_key_count": 0, "actual_key_deficit": 0,
            "additional_actual_source_word_count": 0,
            "all_155_fibers_exact_singletons": True,
            "all_strict_inverses_checked": check_strict_inverse,
            "optimized_odd_zero_screen_used": optimized,
            "low_even_rows": list(F),
            "low_even_descents": [2 * row + 2 for row in F],
            "inherited_ten_family_separation_from_round213": True,
            "fiber_certificates": certificates}


def check_cross_unit_replays(rows: list[dict]) -> None:
    for n in sorted({row["order"] for row in rows}):
        selected = [row for row in rows if row["order"] == n]
        signatures = [tuple(certificate["descent_positions"])
                      for row in selected for certificate in row["fiber_certificates"]]
        words = [certificate["actual_words"][0]
                 for row in selected for certificate in row["fiber_certificates"]]
        require(len(signatures) == len(set(signatures)) == 155 * len(selected),
                (n, "cross-unit signatures"))
        require(len(words) == len(set(words)) == 155 * len(selected),
                (n, "cross-unit words"))
        for row in selected:
            require(tuple(row["low_even_rows"]) == tuple(row["padding_rows"]), row)


def finite_replays() -> list[dict]:
    rows = [unit_replay(n, F, True) for n in FULL_REPLAY_ORDERS
            for F in quadruple_padding_cells(n)]
    require(len(rows) == 56 and
            sum(row["selected_source_key_count"] for row in rows) == 8680,
            len(rows))
    check_cross_unit_replays(rows)
    return rows


def high_order_replays() -> list[dict]:
    rows = []
    for n in HIGH_ORDER_REPLAY_ORDERS:
        count = quadruple_padding_cell_count(n)
        selected = {quadruple_padding_cell_by_index(n, index)
                    for index in (0, count // 2, count - 1)}
        for F in sorted(selected):
            rows.append(unit_replay(n, F, False))
    require(len(rows) == 9 and
            sum(row["selected_source_key_count"] for row in rows) == 1395,
            len(rows))
    check_cross_unit_replays(rows)
    return rows


def area_seven_loss_partitions(n: int):
    """Stream every fitted strict partition of area seven by staircase losses.

    At a positive part, loss=s_i-lambda_i.  Strictness is exactly
    loss_i<=loss_(i+1)+1 while both parts exist.  Trimming to a zero tail is
    legal precisely when the omitted staircase size (n-row)^2 equals the
    remaining area.  The recursion branches on at most seven unit losses.
    """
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


def loss_type(losses: tuple[int, ...]) -> str:
    values = sorted((loss for loss in losses if loss), reverse=True)
    labels = {1: "1", 2: "2", 3: "3"}
    require(values and set(values) <= set(labels) and sum(values) == 7, losses)
    return "^".join(labels[value] for value in values)


def reading_from_area_seven_losses(
        n: int, losses: tuple[int, ...]) -> tuple[str, tuple[int, ...]] | None:
    """Recognize Q and H; every other loss vector is handled by strict inversion."""
    require(len(losses) == n and sum(losses) == 7, (n, losses))
    nonzero = [(row, loss) for row, loss in enumerate(losses) if loss]
    values = tuple(sorted((loss for _row, loss in nonzero), reverse=True))
    if values == (1,) * 7:
        return "seven_corners", tuple(row for row, _loss in nonzero)
    if values == (2, 1, 1, 1, 1, 1):
        heavy = [row for row, loss in nonzero if loss == 2]
        require(len(heavy) == 1, (n, losses))
        h = heavy[0]
        require(h + 1 < n and losses[h + 1] == 1, (n, losses))
        singles = tuple(row for row, loss in nonzero
                        if loss == 1 and row != h + 1)
        require(len(singles) == 4, (n, losses))
        return "two_one_four_singles", (h, *singles)
    return None


@functools.lru_cache(maxsize=None)
def complete_area_seven_census(n: int) -> dict:
    """Exact selected fibers from all area-seven strict partitions at one small order."""
    require(n in COMPLETE_CENSUS_ORDERS, n)
    units = [unit_replay(n, F, True) for F in quadruple_padding_cells(n)]
    check_cross_unit_replays(units)
    selected = {}
    for unit in units:
        F = tuple(unit["padding_rows"])
        for certificate in unit["fiber_certificates"]:
            signature = tuple(certificate["descent_positions"])
            require(signature not in selected, (n, signature))
            reading = (certificate["lifted_family"],
                       tuple(certificate["lifted_parameters"]))
            selected[signature] = (F, certificate["source_key_code"], reading,
                                   certificate["actual_words"][0])
    require(len(selected) == 155 * len(units), (n, len(selected)))
    actual_fibers = collections.defaultdict(list)
    family_counts = collections.Counter()
    parity_histograms = collections.defaultdict(collections.Counter)
    staircase_rows = staircase(n)
    path_count = 0
    for partition in area_seven_loss_partitions(n):
        path_count += 1
        losses = tuple(staircase_rows[row] -
                       (partition[row] if row < len(partition) else 0)
                       for row in range(n))
        require(sum(losses) == 7, (n, partition, losses))
        kind = loss_type(losses)
        family_counts[kind] += 1
        reading = reading_from_area_seven_losses(n, losses)
        if reading is not None:
            signature = area_seven_signature_fast(n, reading)
            word = (area_seven_record(n, reading, False)["word"]
                    if signature in selected else None)
        else:
            word = path_from_partition(n, partition)
            actual = path_record(word)
            require(actual["area"] == 7, (n, partition, actual))
            signature = tuple(actual["descent_positions"])
        even_count = sum(position % 2 == 0 for position in signature)
        parity_histograms[kind][even_count] += 1
        if reading is None:
            require(even_count <= 3, (n, partition, signature))
        if signature in selected:
            require(word is not None and root_filter_partition(n, word) == partition,
                    (n, signature, partition))
            actual_fibers[signature].append(word)
    require(path_count == EXPECTED_COMPLETE_CENSUS_COUNTS[n],
            (n, path_count, EXPECTED_COMPLETE_CENSUS_COUNTS[n]))
    fibers = []
    for signature, (F, code, reading, constructed) in sorted(
            selected.items(), key=lambda item: (item[1][0], item[1][1])):
        words = sorted(actual_fibers[signature])
        additional = sorted(set(words) - {constructed})
        require(words == [constructed] and not additional and
                decode_area_seven_high_even_signature(n, list(signature)) == [reading],
                (n, F, code, words, constructed))
        fibers.append({"padding_rows": list(F), "source_key_code": code,
                       "lifted_family": reading[0], "lifted_parameters": list(reading[1]),
                       "descent_positions": list(signature), "actual_words": words,
                       "actual_global_fiber_size": 1,
                       "additional_actual_source_words": additional,
                       "additional_actual_source_word_count": 0,
                       "actual_key_deficit": 0, "is_actual_collision_key": False})
    other_maximum = max((even_count for kind, histogram in parity_histograms.items()
                         if kind not in ("1^1^1^1^1^1^1", "2^1^1^1^1^1")
                         for even_count in histogram), default=0)
    require(other_maximum == 3, (n, other_maximum, parity_histograms))
    return {"order": n, "legal_quadruple_padding_unit_count": len(units),
            "complete_area_seven_strict_partition_count": path_count,
            "complete_area_seven_actual_path_count": path_count,
            "strict_partition_path_bijection_used": True,
            "full_ballot_path_set_enumerated": False,
            "loss_family_path_counts": dict(sorted(family_counts.items())),
            "loss_family_even_descent_histograms": {
                kind: {str(even_count): histogram[even_count]
                       for even_count in sorted(histogram)}
                for kind, histogram in sorted(parity_histograms.items())},
            "non_Q_H_maximum_even_descent_count": other_maximum,
            "selected_key_count": len(selected),
            "selected_fiber_size_histogram": {"1": len(selected)},
            "selected_additional_actual_word_count": 0,
            "selected_actual_collision_key_count": 0,
            "selected_actual_key_deficit": 0,
            "finite_evidence_not_the_arbitrary_order_proof": True,
            "selected_fibers": fibers}


@functools.lru_cache(maxsize=1)
def complete_area_seven_censuses() -> list[dict]:
    rows = [complete_area_seven_census(n) for n in COMPLETE_CENSUS_ORDERS]
    require(sum(row["complete_area_seven_actual_path_count"] for row in rows) == 481687 and
            sum(row["selected_key_count"] for row in rows) == 930, rows)
    return rows


def lower_bound_pair(n: int, area: int) -> tuple[int, int]:
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1,
            (n, area))
    def term(base_area: int, minimum_order: int, top: int) -> int:
        return safe_binomial(top, area - base_area) if area >= base_area and n >= minimum_order else 0
    b = term(4, 2 * area - 3, n - area - 1)
    t = term(6, 2 * area - 3, n - area - 3)
    q = term(8, 2 * area - 6, n - area - 2)
    u = term(9, 2 * area - 7, n - area - 2)
    v = term(10, 2 * area - 7, n - area - 3)
    w = safe_binomial(n - area - 4, area - 9) if area >= 9 and n >= 2 * area - 5 else 0
    if area >= 10 and n >= 13:
        k, m = n - 13, area - 10
        d = k - m
        N = (m * safe_binomial(d - 1, m) +
             (m - 1) * safe_binomial(d - 1, m - 1) +
             (1 if k > 0 else 0) * safe_binomial(d, m))
    else:
        N = 0
    r = safe_binomial(n - area - 5, area - 8) if area >= 8 and n >= 2 * area - 3 else 0
    s = safe_binomial(n - area - 6, area - 7) if area >= 7 and n >= 2 * area - 1 else 0
    z210 = safe_binomial(n - area - 7, area - 6) if area >= 6 and n >= 2 * area + 1 else 0
    z211 = safe_binomial(n - area - 8, area - 5) if area >= 5 and n >= 2 * area + 3 else 0
    collision = (b + t + q + u + 17 * v + 35 * w + 2 * N +
                 15 * r + 28 * s + 19 * z210 + 5 * z211)
    deficit = (b + 2 * t + 3 * q + 4 * u + 39 * v + 60 * w + 4 * N +
               16 * r + 28 * s + 19 * z210 + 5 * z211)
    return collision, deficit


def lower_bound_replays() -> list[dict]:
    rows = []
    for n in range(13, 22):
        for area in range(3, 14):
            collision, deficit = lower_bound_pair(n, area)
            z213 = (safe_binomial(n - area - 10, area - 3)
                    if area >= 3 and n >= 2 * area + 7 else 0)
            if area == 7:
                require(z213 == quadruple_padding_cell_count(n),
                        (n, area, z213, quadruple_padding_cell_count(n)))
            rows.append({"order": n, "area": area,
                         "round216_collision_key_lower_bound": collision,
                         "round216_cardinality_weighted_deficit_lower_bound": deficit,
                         "round217_collision_key_increment": 0,
                         "round217_deficit_increment": 0,
                         "round217_collision_key_lower_bound": collision,
                         "round217_cardinality_weighted_deficit_lower_bound": deficit,
                         "round213_z": z213,
                         "quadruple_padding_cell_count_at_area_seven":
                             quadruple_padding_cell_count(n) if area == 7 else 0})
    require(len(rows) == 99, len(rows))
    examples = {(13, 3): (0, 0), (13, 4): (1, 1), (13, 5): (12, 12),
                (15, 6): (53, 54), (16, 6): (66, 67), (17, 7): (181, 188),
                (13, 7): (41, 44), (14, 7): (52, 56), (16, 7): (128, 134),
                (13, 9): (38, 70), (13, 10): (18, 43), (14, 10): (22, 54)}
    for (n, area), expected in examples.items():
        require(lower_bound_pair(n, area) == expected,
                (n, area, lower_bound_pair(n, area), expected))
    require(lower_bound_pair(13, 5) == (12, 12) and (12, 12) != (18, 18),
            "the exact 18/18 census remains separate from the 12/12 lower bound")
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "range": "n>=21, k=n-13, F={r,s,t,u} is nonadjacent with 0<=r and u<=k-2=n-15; source area is seven",
        "legal_unit_count": "binomial(n-17,4), with the empty range giving zero",
        "Q_lift": "each triple-corner (i,j,h) maps to seven_corners(r,s,t,u,k+i,k+j,k+h)",
        "H_lift": "each selected adjacent-(2,1) parameter i maps to two_one_four_singles(k+i,r,s,t,u), with k+i>=n-10",
        "word_and_partition_identification": "both sides have the same strict loss partition; the strict root-filter bijection identifies their actual words",
        "loss_exhaustiveness": "if q=n-len(lambda), the omitted staircase tail has size q^2, so q is 0,1,2. For q=0 or 1, losses above two are impossible except for a contiguous (3,2,1); all remaining losses at most two are covered by the general decoration theorem. For q=2 the existing loss total is three, leaving three singles, a (2,1) pair, an earlier single with terminal loss two, or one terminal loss three",
        "high_even_classification": "Q has six or seven even descents and H has three or four. Other decorated loss types have at most two; a (3,2,1) block plus one single has at most two; the four q=2 terminal shapes have respectively three, zero, one and one. Hence every area-seven signature with at least four even descents is decoded completely by Q in size six or seven, or H in size four",
        "Q_inverse": "the six or seven even positions recover the nonterminal corner rows; append n-1 in the six-even case. The complete Q signature check leaves exactly one strict partition and actual word",
        "H_zero_rows": "for ordinary singles S and heavy start h, Z(S,h)=S union {h} union run_successors(S union {h,h+1}); the even positions recover S whenever there are four even descents",
        "H_isolated_high_block": "for selected S=F and target h0>=n-10, max S<=n-15. If an alternative h'<=n-14, every element of Z(S,h') is at most n-12, so it cannot contain h0. Thus h'>=n-13, the heavy block is isolated from S, and Z differs from the common low baseline only by A(h)={h} if h=n-2 and {h,h+2} otherwise. Equality A(h')=A(h0) forces h'=h0",
        "complete_fiber_conclusion": "the complete high-even area-seven decoder returns only the mapped reading; all 155 selected actual fibers are exact singletons in every legal quadruple-padding unit",
        "unit_and_cross_unit_separation": "each unit has 147 Q keys and eight H keys; the four low even descents 2r+2,2s+2,2t+2,2u+2 recover F and separate distinct units",
        "old_family_separation": "the keys are exactly the Round-213 m=4 core keys. T377 is an arbitrary-n,m,F theorem: its nine structured groups have fewer than m low even descents and all seventeen old output/seed families use at most m-1 paddings, so the ten-group separation applies unchanged",
        "lower_bound": "extra actual words, collision keys and key deficit are all zero in these selected fibers; deletion-of-padding sources remain old and the Round-216 lower bounds remain unchanged",
        "finite_census_scope": "orders 21 and 22 stream all 200980 and 280707 area-seven fitted strict partitions and invert the root-filter bijection; they do not enumerate the full ballot sets. These finite censuses check but do not replace the arbitrary-order proof",
        "scope_boundary": "only the high-even area-seven scope and the 155 selected m=4 fibers are classified. No complete area-seven path/collision classification, m>=5 saturation, target-fiber saturation, natural area partner, actual individual second exponent, saved-target identity, complete target decomposition, or solution of the original problem is asserted"
    }


def metadata() -> dict:
    return {"round": 217, "section": 223, "date": "2026-12-09",
            "title": "面积三源纤维四填充饱和与零新增下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": "the strict-partition/path bijection, the arbitrary-area decorated Z/E formula, a new arbitrary-order coarse area-seven loss classification in the high-even scope, and the isolated-heavy-block zero-row lemma",
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round216_witness_sha256": "ea10bc6c48e451a6b904886da1c0efdd118de769416c7a8135c4a39d89d24c0f",
            "round213_witness_sha256": "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00",
            "round197_witness_sha256": "e77e0ca58edc3babfb0d89872c32880a92b1def5cbfc9b6d8c37b9b417438f25",
            "independent_replay_scope": "independent paths, area, complete descents, strict diagrams, fixed area-three inputs, loss-constrained partition streaming, Q/H signatures and the complete high-even decoder; old-family separation is inherited symbolically, not re-enumerated"}


def build_analysis() -> dict:
    base = base_census()
    certificates = symbolic_certificates()
    full = finite_replays()
    high = high_order_replays()
    censuses = complete_area_seven_censuses()
    bounds = lower_bound_replays()
    all_units = full + high
    return {"metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
            "order_thirteen_fixed_base_census": base,
            "symbolic_quadruple_padding_certificates": certificates,
            "full_strict_inverse_replays": full, "high_order_formula_replays": high,
            "complete_area_seven_strict_partition_censuses": censuses,
            "unchanged_lower_bound_replays": bounds,
            "summary": {"legal_quadruple_padding_unit_count_at_order_n": "binomial(n-17,4)",
                        "exact_keys_per_unit": 155, "exact_paths_per_unit": 155,
                        "Q_keys_per_unit": 147, "H_keys_per_unit": 8,
                        "additional_actual_words_per_unit": 0,
                        "actual_collision_keys_per_unit": 0,
                        "actual_key_deficit_per_unit": 0,
                        "full_strict_inverse_unit_count": len(full),
                        "full_strict_inverse_fiber_count": 8680,
                        "high_order_unit_count": len(high),
                        "high_order_fiber_count": 1395,
                        "total_replayed_unit_count": len(all_units),
                        "total_replayed_fiber_count":
                            sum(row["selected_source_key_count"] for row in all_units),
                        "complete_census_order_count": len(censuses),
                        "complete_census_area_seven_path_count": 481687,
                        "complete_census_selected_fiber_count": 930,
                        "complete_census_additional_actual_word_count": 0,
                        "lower_bound_replay_count": len(bounds),
                        "new_collision_key_increment": 0,
                        "new_deficit_increment": 0,
                        "lower_bound_formula_changed": False,
                        "quadruple_padding_arbitrary_order_saturation_proved": True,
                        "area_seven_high_even_decoder_proved": True,
                        "complete_area_seven_classification_claimed": False,
                        "complete_area_seven_collision_classification_claimed": False,
                        "all_positive_padding_saturation_claimed": False,
                        "m_at_least_five_classified": False,
                        "natural_area_partner_constructed": False,
                        "actual_individual_second_exponent_constructed": False,
                        "arbitrary_order_actual_saved_target_constructed": False,
                        "complete_target_decomposition_constructed": False,
                        "original_problem_solved": False}}


if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
