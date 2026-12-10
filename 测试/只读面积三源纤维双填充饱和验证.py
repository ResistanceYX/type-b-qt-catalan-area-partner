#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 215 formal witness.

No project module or repository file is imported or read. Paths, area, complete
tableau descents, strict diagrams, the fixed area-three inputs and the complete
area-five decoder are rebuilt independently. Old-family separation is inherited
symbolically from Round 213 rather than re-enumerated. Normal and optimized
runs emit identical canonical JSON bytes.
"""
from __future__ import annotations

import collections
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


def partition_from_losses(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n and
                type(loss) is int and loss >= 0
                for row, loss in losses.items()), (n, losses))
    partition = list(staircase(n))
    for row, loss in losses.items():
        partition[row] -= loss
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition), (n, losses, partition))
    require(all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)), (n, losses, partition))
    require(sum(partition) == n * n - 5, (n, losses, partition))
    return tuple(partition)



def validate_rows(n: int, rows: tuple[int, ...], size: int) -> tuple[int, ...]:
    validate_order(n)
    require(type(rows) is tuple and len(rows) == size, (n, rows, size))
    require(all(type(row) is int for row in rows), (n, rows))
    require(list(rows) == sorted(set(rows)) and
            (not rows or 0 <= rows[0] <= rows[-1] < n), (n, rows))
    return rows


def five_corner_partition(n: int, rows: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n, 5)
    rows = validate_rows(n, rows, 5)
    return partition_from_losses(n, {row: 1 for row in rows})


def validate_heavy_parameters(n: int, h: int, singles: tuple[int, int]) -> tuple[int, int]:
    validate_order(n, 4)
    singles = validate_rows(n, singles, 2)
    require(type(h) is int and 0 <= h <= n - 2, (n, h, singles))
    require(not {h, h + 1} & set(singles), (n, h, singles))
    return singles


def heavy_partition(n: int, h: int, singles: tuple[int, int]) -> tuple[int, ...]:
    singles = validate_heavy_parameters(n, h, singles)
    return partition_from_losses(n, {h: 2, h + 1: 1,
                                    singles[0]: 1, singles[1]: 1})


def double_partition(n: int, i: int) -> tuple[int, ...]:
    validate_order(n, 3)
    require(type(i) is int and 0 <= i <= n - 3, (n, i))
    return partition_from_losses(n, {i: 2, i + 1: 2, i + 2: 1})


def terminal_partition(n: int, k: int) -> tuple[int, ...]:
    validate_order(n, 3)
    require(type(k) is int and 0 <= k <= n - 3, (n, k))
    return partition_from_losses(n, {k: 1, n - 2: 3, n - 1: 1})


def replace_en_with_ne(word: str, heavy_row: int) -> str:
    position = 2 * heavy_row + 2
    require(word[position:position + 2] == "EN",
            (heavy_row, position, word, word[position:position + 2]))
    return word[:position] + "NE" + word[position + 2:]


def five_corner_word(n: int, rows: tuple[int, ...]) -> str:
    five_corner_partition(n, rows)
    return corner_word(n, rows)


def heavy_support(h: int, singles: tuple[int, int]) -> tuple[int, ...]:
    return tuple(sorted((h, h + 1, *singles)))


def heavy_word(n: int, h: int, singles: tuple[int, int]) -> str:
    heavy_partition(n, h, singles)
    return replace_en_with_ne(corner_word(n, heavy_support(h, singles)), h)


def double_word(n: int, i: int) -> str:
    double_partition(n, i)
    word = corner_word(n, (i, i + 1, i + 2))
    return replace_en_with_ne(replace_en_with_ne(word, i), i + 1)


def terminal_word(n: int, k: int) -> str:
    terminal_partition(n, k)
    word = corner_word(n, tuple(sorted((k, n - 2, n - 1))))
    require(word[-2:] == "EN", (n, k, word))
    return word[:-2] + "NN"


def corner_components(n: int, rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    rows = validate_rows(n, rows, len(rows))
    require(rows, (n, rows))
    odd = set(range(1, 2 * n, 2))
    even = {2 * row + 2 for row in rows if row < n - 1}
    missing = {2 * row + 1 for row in rows}
    for start, length in maximal_runs(rows):
        end = start + length - 1
        if end < n - 1:
            missing.add(2 * end + 3)
    return odd - missing, even


def heavy_components(n: int, h: int, singles: tuple[int, int]) -> tuple[set[int], set[int]]:
    singles = validate_heavy_parameters(n, h, singles)
    odd, even = corner_components(n, heavy_support(h, singles))
    even -= {2 * h + 2, 2 * h + 4}
    odd.add(2 * h + 3)
    return odd, even


def double_components(n: int, i: int) -> tuple[set[int], set[int]]:
    double_partition(n, i)
    odd, even = corner_components(n, (i, i + 1, i + 2))
    even -= {2 * i + 2, 2 * i + 4, 2 * i + 6}
    odd |= {2 * i + 3, 2 * i + 5}
    require(not even, (n, i, even))
    return odd, even


def terminal_components(n: int, k: int) -> tuple[set[int], set[int]]:
    terminal_partition(n, k)
    odd, even = corner_components(n, tuple(sorted((k, n - 2, n - 1))))
    even.remove(2 * n - 2)
    require(even == {2 * k + 2}, (n, k, even))
    return odd, even


def signature_from_components(components: tuple[set[int], set[int]]) -> list[int]:
    odd, even = components
    return sorted(odd | even)


def five_corner_signature(n: int, rows: tuple[int, ...]) -> list[int]:
    five_corner_partition(n, rows)
    return signature_from_components(corner_components(n, rows))


def heavy_signature(n: int, h: int, singles: tuple[int, int]) -> list[int]:
    return signature_from_components(heavy_components(n, h, singles))


def double_signature(n: int, i: int) -> list[int]:
    return signature_from_components(double_components(n, i))


def terminal_signature(n: int, k: int) -> list[int]:
    return signature_from_components(terminal_components(n, k))


def odd_zero_rows(n: int, signature: list[int]) -> list[int]:
    odd = {position for position in signature if position % 2 == 1}
    return sorted((position - 1) // 2
                  for position in set(range(1, 2 * n, 2)) - odd)


def expected_collision_specs(n: int) -> list[dict]:
    validate_order(n)
    specs = []
    if n >= 5:
        specs.append({"kind": "mixed", "parameter": None,
                      "left": ("terminal_three_one_one", (n - 5,)),
                      "right": ("two_one_one_one", (n - 4, n - 5, n - 1))})
    if n >= 6:
        for a in range(1, n - 4):
            specs.append({"kind": "moving_pair", "parameter": a,
                          "left": ("two_one_one_one", (a, a - 1, a + 4)),
                          "right": ("two_one_one_one", (a + 2, a - 1, a + 4))})
        for b in range(n - 5):
            specs.append({"kind": "terminal_sweep", "parameter": b,
                          "left": ("two_one_one_one", (n - 4, b, n - 5)),
                          "right": ("two_one_one_one", (n - 2, b, n - 5))})
        specs.append({"kind": "terminal_exception", "parameter": None,
                      "left": ("two_one_one_one", (n - 5, n - 6, n - 3)),
                      "right": ("two_one_one_one", (n - 2, n - 6, n - 3))})
    return specs


def decode_area_five_signature(n: int, signature: list[int]) -> list[tuple[str, tuple[int, ...]]]:
    validate_order(n, 3)
    require(type(signature) is list and
            all(type(position) is int for position in signature), (n, signature))
    require(signature == sorted(set(signature)), (n, signature))
    require(all(1 <= position < 2 * n for position in signature), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    candidates = []
    if len(even) in (4, 5):
        rows = [(position - 2) // 2 for position in even]
        if len(rows) == 4:
            rows.append(n - 1)
        if (len(rows) == 5 and rows == sorted(set(rows)) and
                0 <= rows[0] <= rows[-1] < n):
            rows_tuple = tuple(rows)
            if signature == five_corner_signature(n, rows_tuple):
                candidates.append(("five_corners", rows_tuple))
    if len(even) == 1:
        single = (even[0] - 2) // 2
        if 0 <= single <= n - 2:
            terminal_single = (single, n - 1)
            for h in range(n - 1):
                if {h, h + 1} & set(terminal_single):
                    continue
                parameters = (h, single, n - 1)
                if signature == heavy_signature(n, h, terminal_single):
                    candidates.append(("two_one_one_one", parameters))
        if 0 <= single <= n - 3 and signature == terminal_signature(n, single):
            candidates.append(("terminal_three_one_one", (single,)))
    if len(even) == 2:
        rows = [(position - 2) // 2 for position in even]
        if 0 <= rows[0] < rows[1] <= n - 2:
            singles = (rows[0], rows[1])
            for h in range(n - 1):
                if {h, h + 1} & set(singles):
                    continue
                parameters = (h, *singles)
                if signature == heavy_signature(n, h, singles):
                    candidates.append(("two_one_one_one", parameters))
    if not even:
        zeros = odd_zero_rows(n, signature)
        possible = set()
        if zeros == [n - 3]:
            possible.add(n - 3)
        if len(zeros) == 2 and zeros[1] == zeros[0] + 3:
            possible.add(zeros[0])
        for i in sorted(possible):
            if 0 <= i <= n - 3 and signature == double_signature(n, i):
                candidates.append(("two_two_one", (i,)))
    candidates = sorted(set(candidates))
    require(candidates, (n, signature, "not an area-five signature"))
    require(len(candidates) <= 2, (n, signature, candidates))
    if len(candidates) == 2:
        actual = frozenset(candidates)
        allowed = {frozenset((spec["left"], spec["right"]))
                   for spec in expected_collision_specs(n)}
        require(actual in allowed, (n, signature, candidates, "unregistered collision"))
    return candidates


def checked_strict_inverse(n: int, partition: tuple[int, ...], word: str,
                           enabled: bool) -> None:
    if enabled:
        require(path_from_partition(n, partition) == word, (n, partition, word))
        require(root_filter_partition(n, word) == partition, (n, partition, word))


def area_five_base_record(n: int, family: str, parameters: tuple[int, ...],
                          losses: dict[int, int], partition: tuple[int, ...],
                          word: str, signature: list[int],
                          check_strict_inverse: bool) -> dict:
    actual = path_record(word)
    require(actual["area"] == 5 and actual["descent_positions"] == signature,
            (n, family, parameters, actual, signature))
    require(partition_from_losses(n, losses) == partition, (n, family, parameters))
    checked_strict_inverse(n, partition, word, check_strict_inverse)
    decoded = decode_area_five_signature(n, signature)
    require((family, parameters) in decoded, (n, family, parameters, decoded))
    return {"family": family, "parameters": list(parameters),
            "strict_partition": list(partition),
            "strict_inverse_checked": check_strict_inverse, **actual}


def five_corner_record(n: int, rows: tuple[int, ...],
                       check_strict_inverse: bool = True) -> dict:
    rows = validate_rows(n, rows, 5)
    return area_five_base_record(n, "five_corners", rows, {row: 1 for row in rows},
                                 five_corner_partition(n, rows), five_corner_word(n, rows),
                                 five_corner_signature(n, rows), check_strict_inverse)


def heavy_record(n: int, h: int, singles: tuple[int, int],
                 check_strict_inverse: bool = True) -> dict:
    singles = validate_heavy_parameters(n, h, singles)
    return area_five_base_record(n, "two_one_one_one", (h, *singles),
                                 {h: 2, h + 1: 1, singles[0]: 1, singles[1]: 1},
                                 heavy_partition(n, h, singles), heavy_word(n, h, singles),
                                 heavy_signature(n, h, singles), check_strict_inverse)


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





def area_five_record(n: int, reading: tuple[str, tuple[int, ...]], check: bool) -> dict:
    family, parameters = reading
    if family == "five_corners":
        return five_corner_record(n, parameters, check)
    require(family == "two_one_one_one", reading)
    return heavy_record(n, parameters[0], (parameters[1], parameters[2]), check)


# Shared theorem body; all primitives above are independent.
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

FULL_REPLAY_ORDERS = tuple(range(17, 21))
HIGH_ORDER_REPLAY_ORDERS = (50, 100, 1000)
EXPECTED_BASE_FAMILY_COUNTS = {"triple_corner": 147, "adjacent_two_one": 8}
EXPECTED_LIFTED_FAMILY_COUNTS = {"five_corners": 147, "two_one_one_one": 8}
BASE_HEAVY_OFFSETS = (3, 4, 5, 6, 7, 8, 10, 11)


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and n >= 0 and 0 <= r <= n else 0


def double_padding_cells(n: int) -> tuple[tuple[int, int], ...]:
    require(type(n) is int and n >= 1, n)
    if n < 17:
        return ()
    k = n - 13
    result = tuple((r, s) for r in range(k - 1)
                   for s in range(r + 2, k - 1))
    require(len(result) == safe_binomial(n - 15, 2), (n, len(result)))
    return result


def double_padding_cell_count(n: int) -> int:
    return len(double_padding_cells(n))


def low_even_rows(k: int, signature: tuple[int, ...]) -> tuple[int, ...]:
    require(type(k) is int and k >= 0 and type(signature) is tuple, (k, signature))
    return tuple((position - 2) // 2 for position in signature
                 if position % 2 == 0 and 2 <= position <= 2 * k)


def mapped_reading(n: int, F: tuple[int, int], family: str,
                   parameters: tuple[int, ...]) -> tuple[str, tuple[int, ...]]:
    require(type(n) is int and n >= 17 and F in double_padding_cells(n), (n, F))
    r, s = F
    k = n - 13
    require(0 <= r and r + 2 <= s <= n - 15, (n, F))
    if family == "triple_corner":
        require(len(parameters) == 3, parameters)
        i, j, h = parameters
        require(0 <= i < j < h < 13, parameters)
        rows = (r, s, k + i, k + j, k + h)
        require(0 <= rows[0] < rows[1] < rows[2] < rows[3] < rows[4] < n,
                (n, F, rows))
        return "five_corners", rows
    require(family == "adjacent_two_one" and len(parameters) == 1,
            (family, parameters))
    i = parameters[0]
    require(i in BASE_HEAVY_OFFSETS, i)
    h = k + i
    require(n - 10 <= h <= n - 2 and not {h, h + 1} & {r, s},
            (n, F, i, h))
    return "two_one_one_one", (h, r, s)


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
                     "base_word": word, "base_area": 3, "base_fiber_size": 1})
    require(len(rows) == 155 and dict(counts) == EXPECTED_BASE_FAMILY_COUNTS, counts)
    require(len({row["source_key_code"] for row in rows}) == 155 and
            len({row["base_word"] for row in rows}) == 155 and
            len({tuple(row["base_descent_positions"]) for row in rows}) == 155, rows)
    require([row["source_key_code"] for row in rows] ==
            [f"ts{index:03d}" for index in range(1, 156)], rows)
    return {"order": 13, "source_key_count": 155, "source_path_count": 155,
            "source_family_counts": dict(counts), "fixed_input_used": True,
            "complete_area_three_decoder_checked": True, "source_keys": rows}


def symbolic_collision_exclusions() -> list[dict]:
    return [
        {"collision_kind": "Q_internal_or_Q_cross_family",
         "possible_for_selected_Q": False,
         "reason": "five-corner Q is internally injective and its four or five even descents separate it from H, D and T"},
        {"collision_kind": "moving_pair",
         "possible_for_selected_H": False,
         "shared_single_rows": "{a-1,a+4}",
         "reason": "if these rows equal F, then a-1<=n-15, hence both heavy rows a,a+2 are at most n-12; every selected heavy row is at least n-10"},
        {"collision_kind": "terminal_sweep",
         "possible_for_selected_H": False,
         "required_single_row": "n-5",
         "reason": "every selected ordinary single row is at most n-15"},
        {"collision_kind": "terminal_exception",
         "possible_for_selected_H": False,
         "required_single_rows": "{n-6,n-3}",
         "reason": "every selected ordinary single row is at most n-15"},
        {"collision_kind": "mixed_H_T",
         "possible_for_selected_H": False,
         "required_single_rows": "{n-5,n-1}",
         "reason": "the unique mixed collision needs high ordinary singles, whereas both selected singles lie in F"},
    ]


def symbolic_certificates() -> list[dict]:
    rows = []
    for code, family, parameters, _signature, _word in BASE_INPUT:
        if family == "triple_corner":
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "five_corners",
                         "lifted_parameter_formula": "(r,s,k+i,k+j,k+h)",
                         "double_padding_count": 2,
                         "possible_area_five_collision_kinds": [],
                         "collision_exclusion": "Q internal injectivity and even-descent cross-family separation",
                         "exact_singleton_at_every_order": True})
        else:
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "two_one_one_one",
                         "lifted_parameter_formula": "(k+i,r,s)",
                         "heavy_row_formula": "n-13+i",
                         "heavy_row_minimum": "n-10",
                         "ordinary_single_rows": "F={r,s}",
                         "double_padding_count": 2,
                         "possible_area_five_collision_kinds": [],
                         "collision_exclusion": "moving pairs force h<=n-12; sweep, exception and mixed collisions require a single row at least n-6",
                         "exact_singleton_at_every_order": True})
    require(len(rows) == 155 and
            sum(row["lifted_family"] == "five_corners" for row in rows) == 147 and
            sum(row["lifted_family"] == "two_one_one_one" for row in rows) == 8,
            rows)
    return rows


def unit_replay(n: int, F: tuple[int, int], check_strict_inverse: bool) -> dict:
    require(type(check_strict_inverse) is bool and F in double_padding_cells(n),
            (n, F, check_strict_inverse))
    k = n - 13
    certificates = []
    family_counts = collections.Counter()
    for code, base_family, parameters, base_signature, base_word in BASE_INPUT:
        reading = mapped_reading(n, F, base_family, parameters)
        mapped = area_five_record(n, reading, check_strict_inverse)
        constructed = generalized_word(n, base_word, F)
        base_record = area_three_record(13, base_family, parameters, False)
        partition = generalized_partition(n, tuple(base_record["strict_partition"]), F)
        signature = generalized_signature(k, base_signature, F)
        actual = path_record(constructed)
        require(mapped["word"] == constructed and
                mapped["area"] == actual["area"] == 5 and
                tuple(mapped["descent_positions"]) ==
                tuple(actual["descent_positions"]) == signature and
                tuple(mapped["strict_partition"]) == partition,
                (n, F, code, reading))
        require(decode_area_five_signature(n, list(signature)) == [reading],
                (n, F, code, reading))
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
                             "complete_area_five_decoder_checked": True,
                             "exact_singleton_at_this_unit": True})
    require(dict(family_counts) == EXPECTED_LIFTED_FAMILY_COUNTS and
            len({tuple(row["descent_positions"]) for row in certificates}) == 155 and
            len({row["actual_words"][0] for row in certificates}) == 155,
            (n, F, family_counts))
    return {"order": n, "k": k, "padding_rows": list(F), "padding_size": 2,
            "source_area": 5, "selected_source_key_count": 155,
            "selected_source_path_count": 155,
            "source_family_counts": dict(family_counts),
            "actual_collision_key_count": 0, "actual_key_deficit": 0,
            "additional_actual_source_word_count": 0,
            "all_155_fibers_exact_singletons": True,
            "all_strict_inverses_checked": check_strict_inverse,
            "low_even_rows": list(F),
            "low_even_descents": [2 * F[0] + 2, 2 * F[1] + 2],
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
            for F in double_padding_cells(n)]
    require(len(rows) == 20 and
            sum(row["selected_source_key_count"] for row in rows) == 3100,
            len(rows))
    check_cross_unit_replays(rows)
    return rows


def high_order_replays() -> list[dict]:
    rows = []
    for n in HIGH_ORDER_REPLAY_ORDERS:
        cells = double_padding_cells(n)
        for F in sorted({cells[0], cells[len(cells) // 2], cells[-1]}):
            rows.append(unit_replay(n, F, False))
    require(len(rows) == 9 and
            sum(row["selected_source_key_count"] for row in rows) == 1395,
            len(rows))
    check_cross_unit_replays(rows)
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
            if area == 5:
                require(z213 == double_padding_cell_count(n),
                        (n, area, z213, double_padding_cell_count(n)))
            rows.append({"order": n, "area": area,
                         "round214_collision_key_lower_bound": collision,
                         "round214_cardinality_weighted_deficit_lower_bound": deficit,
                         "round215_collision_key_increment": 0,
                         "round215_deficit_increment": 0,
                         "round215_collision_key_lower_bound": collision,
                         "round215_cardinality_weighted_deficit_lower_bound": deficit,
                         "round213_z": z213,
                         "double_padding_cell_count_at_area_five":
                             double_padding_cell_count(n) if area == 5 else 0})
    require(len(rows) == 99, len(rows))
    examples = {(13, 3): (0, 0), (13, 4): (1, 1), (13, 5): (12, 12),
                (15, 6): (53, 54), (16, 6): (66, 67), (17, 7): (181, 188),
                (13, 9): (38, 70), (13, 10): (18, 43), (14, 10): (22, 54)}
    for (n, area), expected in examples.items():
        require(lower_bound_pair(n, area) == expected,
                (n, area, lower_bound_pair(n, area), expected))
    require(lower_bound_pair(13, 5) == (12, 12) and (12, 12) != (18, 18),
            "the exact 18/18 census remains separate from the 12/12 lower bound")
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "range": "n>=17, k=n-13, F={r,s}, 0<=r, r+2<=s<=k-2=n-15; source area is five",
        "legal_unit_count": "binomial(n-15,2), with the empty range giving zero",
        "Q_lift": "each triple-corner (i,j,h) maps to five_corners(r,s,k+i,k+j,k+h)",
        "H_lift": "each selected adjacent-(2,1) parameter i maps to two_one_one_one(k+i,r,s), with k+i>=n-10",
        "word_and_partition_identification": "both sides have the same strict loss partition; the strict root-filter bijection identifies their words",
        "complete_fiber_conclusion": "the complete area-five decoder returns only the mapped reading; all 155 selected fibers are exact singletons in every legal double-padding unit",
        "moving_pair_exclusion": "if {a-1,a+4}=F, then a<=n-14 and both possible heavy rows are at most n-12, below the selected minimum n-10",
        "other_collision_exclusion": "terminal sweep, terminal exception and the unique H-T mixed collision respectively require ordinary single rows n-5, {n-6,n-3}, and {n-5,n-1}, none compatible with max F<=n-15",
        "Q_separation": "Q is internally injective and has four or five even descents; H has one or two, D none and T one",
        "unit_and_cross_unit_separation": "each unit has 147 Q keys and eight H keys; the two low even descents 2r+2,2s+2 recover F and separate distinct units",
        "old_family_separation": "the keys are exactly the Round-213 m=2 core keys, so its ten-family symbolic separation applies unchanged",
        "lower_bound": "extra actual words, collision keys and key deficit are all zero in these selected fibers; the Round-214 lower bounds remain unchanged",
        "scope_boundary": "m>=3, other area-five fibers, target-fiber saturation, multi-row sources and the original area-partner problem are not classified"
    }


def metadata() -> dict:
    return {"round": 215, "section": 221, "date": "2026-12-09",
            "title": "面积三源纤维双填充饱和与零新增下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": "the arbitrary-order complete area-five Q/H/D/T decoder and its exhaustive moving-pair, terminal-sweep, terminal-exception and mixed collision list",
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round214_witness_sha256": "7559c528d181ce64a5a518f57acba2d577397bacc0bc1307a72d63c996d9a7a8",
            "round213_witness_sha256": "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00",
            "round194_witness_sha256": "7f1e660783fe247841c09dc166429549786678d50b871f0d2f950c05ea1519bd",
            "independent_replay_scope": "independent paths, area, descents, strict diagrams, area-three records and the full area-five decoder; old-family separation is inherited symbolically, not re-enumerated"}


def build_analysis() -> dict:
    base = base_census()
    exclusions = symbolic_collision_exclusions()
    certificates = symbolic_certificates()
    full = finite_replays()
    high = high_order_replays()
    bounds = lower_bound_replays()
    all_units = full + high
    return {"metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
            "order_thirteen_fixed_base_census": base,
            "symbolic_area_five_collision_exclusions": exclusions,
            "symbolic_double_padding_certificates": certificates,
            "full_strict_inverse_replays": full, "high_order_formula_replays": high,
            "unchanged_lower_bound_replays": bounds,
            "summary": {"legal_double_padding_unit_count_at_order_n": "binomial(n-15,2)",
                        "exact_keys_per_unit": 155, "exact_paths_per_unit": 155,
                        "Q_keys_per_unit": 147, "H_keys_per_unit": 8,
                        "additional_actual_words_per_unit": 0,
                        "actual_collision_keys_per_unit": 0,
                        "actual_key_deficit_per_unit": 0,
                        "full_strict_inverse_unit_count": len(full),
                        "full_strict_inverse_fiber_count": 3100,
                        "high_order_unit_count": len(high),
                        "high_order_fiber_count": 1395,
                        "total_replayed_unit_count": len(all_units),
                        "total_replayed_fiber_count":
                            sum(row["selected_source_key_count"] for row in all_units),
                        "lower_bound_replay_count": len(bounds),
                        "new_collision_key_increment": 0,
                        "new_deficit_increment": 0,
                        "lower_bound_formula_changed": False,
                        "double_padding_arbitrary_order_saturation_proved": True,
                        "all_positive_padding_saturation_claimed": False,
                        "m_at_least_three_classified": False,
                        "natural_area_partner_constructed": False,
                        "actual_individual_second_exponent_constructed": False,
                        "arbitrary_order_actual_saved_target_constructed": False,
                        "complete_target_decomposition_constructed": False,
                        "original_problem_solved": False}}


if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
