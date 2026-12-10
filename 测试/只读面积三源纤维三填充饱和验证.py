#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 216 formal witness.

No project module or repository file is imported or read. Paths, area, complete
tableau descents, strict diagrams, the fixed area-three inputs and the complete
seven-family area-six decoder are rebuilt independently. The three-even decoder
uses the equivalent even-set/odd-zero-row comparison and checks every accepted
candidate against the complete H signature. Old-family separation is inherited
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



def run_successors(n: int, rows: tuple[int, ...]) -> set[int]:
    """Rows immediately after nonterminal maximal runs of the support."""
    validate_order(n)
    validate_rows(n, rows, len(rows))
    result = set()
    for start, length in maximal_runs(rows):
        end = start + length - 1
        require(end < n, (n, rows))
        if end < n - 1:
            result.add(end + 1)
    return result

def loss_vector(n: int, losses: dict[int, int]) -> list[int]:
    return [losses.get(row, 0) for row in range(n)]


def partition_from_losses(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    """Subtract a total-loss-six vector and trim its zero tail."""
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n and
                type(loss) is int and loss >= 0 for row, loss in losses.items()),
            (n, losses))
    require(sum(losses.values()) == 6, (n, losses))
    partition = list(staircase(n))
    for row, loss in losses.items():
        partition[row] -= loss
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition), (n, losses, partition))
    require(all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)), (n, losses, partition))
    require(sum(partition) == n * n - 6, (n, losses, partition))
    return tuple(partition)


def validate_rows(n: int, rows: tuple[int, ...], size: int) -> tuple[int, ...]:
    validate_order(n)
    require(type(rows) is tuple and len(rows) == size, (n, rows, size))
    require(all(type(row) is int for row in rows), (n, rows))
    require(list(rows) == sorted(set(rows)) and
            (not rows or 0 <= rows[0] <= rows[-1] < n), (n, rows))
    return rows


def six_corner_partition(n: int, rows: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n, 6)
    rows = validate_rows(n, rows, 6)
    return partition_from_losses(n, {row: 1 for row in rows})


def validate_heavy_parameters(
        n: int, h: int, singles: tuple[int, int, int]) -> tuple[int, int, int]:
    validate_order(n, 5)
    singles = validate_rows(n, singles, 3)
    require(type(h) is int and 0 <= h <= n - 2, (n, h, singles))
    require(not {h, h + 1} & set(singles), (n, h, singles))
    return singles


def heavy_partition(n: int, h: int, singles: tuple[int, int, int]) -> tuple[int, ...]:
    singles = validate_heavy_parameters(n, h, singles)
    losses = {h: 2, h + 1: 1, **{row: 1 for row in singles}}
    return partition_from_losses(n, losses)


def validate_double_parameters(n: int, i: int, k: int) -> None:
    validate_order(n, 4)
    require(type(i) is int and 0 <= i <= n - 3, (n, i, k))
    require(type(k) is int and 0 <= k < n and k not in (i, i + 1, i + 2),
            (n, i, k))


def double_partition(n: int, i: int, k: int) -> tuple[int, ...]:
    validate_double_parameters(n, i, k)
    return partition_from_losses(n, {i: 2, i + 1: 2, i + 2: 1, k: 1})


def validate_separated_parameters(n: int, h: int, k: int) -> None:
    validate_order(n, 4)
    require(type(h) is int and type(k) is int and
            0 <= h and h + 2 <= k <= n - 2, (n, h, k))


def separated_partition(n: int, h: int, k: int) -> tuple[int, ...]:
    validate_separated_parameters(n, h, k)
    return partition_from_losses(n, {h: 2, h + 1: 1, k: 2, k + 1: 1})


def triple_partition(n: int, i: int) -> tuple[int, ...]:
    validate_order(n, 3)
    require(type(i) is int and 0 <= i <= n - 3, (n, i))
    return partition_from_losses(n, {i: 3, i + 1: 2, i + 2: 1})


def validate_terminal_parameters(n: int, k: int, l: int) -> None:
    validate_order(n, 4)
    require(type(k) is int and type(l) is int and 0 <= k < l <= n - 3,
            (n, k, l))


def terminal_partition(n: int, k: int, l: int) -> tuple[int, ...]:
    validate_terminal_parameters(n, k, l)
    return partition_from_losses(n, {k: 1, l: 1, n - 2: 3, n - 1: 1})


def exceptional_partition(n: int) -> tuple[int, ...]:
    validate_order(n, 3)
    return partition_from_losses(n, {n - 3: 2, n - 2: 3, n - 1: 1})


def corner_word(n: int, rows: tuple[int, ...]) -> str:
    """Uniform maximal-run word for one deleted corner on each row of rows."""
    validate_order(n)
    rows = validate_rows(n, rows, len(rows))
    require(rows, (n, rows))
    pieces = []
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


def replace_en_with_ne_at(word: str, position: int) -> str:
    require(type(position) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN",
            (position, word, word[position:position + 2]))
    return word[:position] + "NE" + word[position + 2:]


def replace_en_with_ne(word: str, heavy_row: int) -> str:
    return replace_en_with_ne_at(word, 2 * heavy_row + 2)


def replace_terminal_en_with_nn(word: str) -> str:
    require(word[-2:] == "EN", word)
    return word[:-2] + "NN"


def six_corner_word(n: int, rows: tuple[int, ...]) -> str:
    six_corner_partition(n, rows)
    return corner_word(n, rows)


def heavy_support(h: int, singles: tuple[int, int, int]) -> tuple[int, ...]:
    return tuple(sorted((h, h + 1, *singles)))


def heavy_word(n: int, h: int, singles: tuple[int, int, int]) -> str:
    heavy_partition(n, h, singles)
    return replace_en_with_ne(corner_word(n, heavy_support(h, singles)), h)


def double_word(n: int, i: int, k: int) -> str:
    double_partition(n, i, k)
    rows = tuple(sorted((i, i + 1, i + 2, k)))
    word = corner_word(n, rows)
    return replace_en_with_ne(replace_en_with_ne(word, i), i + 1)


def separated_word(n: int, h: int, k: int) -> str:
    separated_partition(n, h, k)
    rows = tuple(sorted((h, h + 1, k, k + 1)))
    word = corner_word(n, rows)
    return replace_en_with_ne(replace_en_with_ne(word, h), k)


def triple_word(n: int, i: int) -> str:
    triple_partition(n, i)
    word = corner_word(n, (i, i + 1, i + 2))
    word = replace_en_with_ne(replace_en_with_ne(word, i), i + 1)
    return replace_en_with_ne_at(word, 2 * i + 3)


def terminal_word(n: int, k: int, l: int) -> str:
    terminal_partition(n, k, l)
    rows = tuple(sorted((k, l, n - 2, n - 1)))
    return replace_terminal_en_with_nn(corner_word(n, rows))


def exceptional_word(n: int) -> str:
    exceptional_partition(n)
    word = corner_word(n, (n - 3, n - 2, n - 1))
    word = replace_en_with_ne(word, n - 3)
    return replace_terminal_en_with_nn(word)


def components_from_zero_rows(
        n: int, zero_rows: set[int], even: set[int]) -> tuple[set[int], set[int]]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n for row in zero_rows),
            (n, zero_rows))
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero_rows}
    return odd, set(even)


def signature_from_components(components: tuple[set[int], set[int]]) -> list[int]:
    odd, even = components
    return sorted(odd | even)


def odd_zero_rows(n: int, signature: list[int]) -> list[int]:
    odd = {position for position in signature if position % 2 == 1}
    return sorted((position - 1) // 2
                  for position in set(range(1, 2 * n, 2)) - odd)


def six_corner_components(n: int, rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    six_corner_partition(n, rows)
    even = {2 * row + 2 for row in rows if row < n - 1}
    zero = set(rows) | run_successors(n, rows)
    return components_from_zero_rows(n, zero, even)


def heavy_components(
        n: int, h: int, singles: tuple[int, int, int]) -> tuple[set[int], set[int]]:
    heavy_partition(n, h, singles)
    support = heavy_support(h, singles)
    even = {2 * row + 2 for row in singles if row < n - 1}
    zero = set(singles) | {h} | run_successors(n, support)
    return components_from_zero_rows(n, zero, even)


def double_components(n: int, i: int, k: int) -> tuple[set[int], set[int]]:
    double_partition(n, i, k)
    support = tuple(sorted((i, i + 1, i + 2, k)))
    even = {2 * k + 2} if k < n - 1 else set()
    zero = {i, k} | run_successors(n, support)
    return components_from_zero_rows(n, zero, even)


def separated_components(n: int, h: int, k: int) -> tuple[set[int], set[int]]:
    separated_partition(n, h, k)
    support = tuple(sorted((h, h + 1, k, k + 1)))
    zero = {h, k} | run_successors(n, support)
    return components_from_zero_rows(n, zero, set())


def triple_components(n: int, i: int) -> tuple[set[int], set[int]]:
    triple_partition(n, i)
    zero = set(range(i, min(i + 3, n - 1) + 1))
    return components_from_zero_rows(n, zero, {2 * i + 4})


def terminal_components(n: int, k: int, l: int) -> tuple[set[int], set[int]]:
    terminal_partition(n, k, l)
    support = tuple(sorted((k, l, n - 2, n - 1)))
    zero = {k, l, n - 2, n - 1} | run_successors(n, support)
    return components_from_zero_rows(n, zero, {2 * k + 2, 2 * l + 2})


def exceptional_components(n: int) -> tuple[set[int], set[int]]:
    exceptional_partition(n)
    return components_from_zero_rows(n, {n - 3, n - 1}, set())


def six_corner_signature(n: int, rows: tuple[int, ...]) -> list[int]:
    return signature_from_components(six_corner_components(n, rows))


def heavy_signature(n: int, h: int, singles: tuple[int, int, int]) -> list[int]:
    return signature_from_components(heavy_components(n, h, singles))


def double_signature(n: int, i: int, k: int) -> list[int]:
    return signature_from_components(double_components(n, i, k))


def separated_signature(n: int, h: int, k: int) -> list[int]:
    return signature_from_components(separated_components(n, h, k))


def triple_signature(n: int, i: int) -> list[int]:
    return signature_from_components(triple_components(n, i))


def terminal_signature(n: int, k: int, l: int) -> list[int]:
    return signature_from_components(terminal_components(n, k, l))


def exceptional_signature(n: int) -> list[int]:
    return signature_from_components(exceptional_components(n))


def unique_triple_readings(n: int) -> list[tuple[str, tuple[int, ...]]]:
    """The unique HHH reading set, nonempty exactly when n is at least nine."""
    validate_order(n)
    if n < 9:
        return []
    singles = (n - 9, n - 6, n - 3)
    return [("two_one_three_singles", (h, *singles))
            for h in (n - 8, n - 5, n - 2)]


def decode_area_six_signature_slow(
        n: int, signature: list[int]) -> list[tuple[str, tuple[int, ...]]]:
    """Return all seven-family readings; reject every non-area-six signature.

    Even descents isolate Q, recover H's ordinary singles and T's parameters,
    and leave only D/A in size one.  With no even descent, only terminal D,
    separated S, and U remain.  Candidate verification uses complete signatures.
    """
    validate_order(n, 3)
    require(type(signature) is list and
            all(type(position) is int for position in signature), (n, signature))
    require(signature == sorted(set(signature)), (n, signature))
    require(all(1 <= position < 2 * n for position in signature), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    candidates: list[tuple[str, tuple[int, ...]]] = []

    if len(even) in (5, 6) and n >= 6:
        rows = [(position - 2) // 2 for position in even]
        if len(rows) == 5:
            rows.append(n - 1)
        if (len(rows) == 6 and rows == sorted(set(rows)) and
                0 <= rows[0] <= rows[-1] < n):
            parameters = tuple(rows)
            if signature == six_corner_signature(n, parameters):
                candidates.append(("six_corners", parameters))

    if len(even) in (2, 3) and n >= 5:
        singles = [(position - 2) // 2 for position in even]
        if len(singles) == 2:
            singles.append(n - 1)
        if (len(singles) == 3 and singles == sorted(set(singles)) and
                0 <= singles[0] <= singles[-1] < n):
            ordinary = tuple(singles)
            for h in range(n - 1):
                if {h, h + 1} & set(ordinary):
                    continue
                parameters = (h, *ordinary)
                if signature == heavy_signature(n, h, ordinary):
                    candidates.append(("two_one_three_singles", parameters))

    if len(even) == 2 and n >= 4:
        rows = [(position - 2) // 2 for position in even]
        if 0 <= rows[0] < rows[1] <= n - 3:
            parameters = (rows[0], rows[1])
            if signature == terminal_signature(n, *parameters):
                candidates.append(("terminal_three_one_two_singles", parameters))

    if len(even) == 1:
        position = even[0]
        if n >= 4:
            k = (position - 2) // 2
            if 0 <= k < n:
                for i in range(n - 2):
                    if k in (i, i + 1, i + 2):
                        continue
                    if signature == double_signature(n, i, k):
                        candidates.append(("two_two_one_one", (i, k)))
        if n >= 3:
            i = (position - 4) // 2
            if 0 <= i <= n - 3 and signature == triple_signature(n, i):
                candidates.append(("three_two_one", (i,)))

    if not even:
        if n >= 4:
            k = n - 1
            for i in range(n - 2):
                if k in (i, i + 1, i + 2):
                    continue
                if signature == double_signature(n, i, k):
                    candidates.append(("two_two_one_one", (i, k)))
            zeros = odd_zero_rows(n, signature)
            if zeros:
                h = zeros[0]
                if 0 <= h <= n - 4:
                    for k in range(h + 2, n - 1):
                        if signature == separated_signature(n, h, k):
                            candidates.append(("separated_two_one_blocks", (h, k)))
        if signature == exceptional_signature(n):
            candidates.append(("terminal_two_three_one", ()))

    candidates = sorted(set(candidates))
    require(candidates, (n, signature, "not an area-six signature"))
    require(len(candidates) <= 3, (n, signature, candidates, "fiber larger than three"))
    if len(candidates) == 3:
        require(candidates == unique_triple_readings(n),
                (n, signature, candidates, "unregistered three-reading fiber"))
    return candidates


def checked_strict_inverse(n: int, partition: tuple[int, ...], word: str,
                           enabled: bool) -> None:
    if enabled:
        require(path_from_partition(n, partition) == word, (n, partition, word))
        require(root_filter_partition(n, word) == partition, (n, partition, word))


def base_record(n: int, family: str, parameters: tuple[int, ...],
                losses: dict[int, int], partition: tuple[int, ...], word: str,
                signature: list[int], check_strict_inverse: bool) -> dict:
    actual = path_record(word)
    require(actual["area"] == 6, (n, family, parameters, actual))
    require(actual["descent_positions"] == signature,
            (n, family, parameters, actual, signature))
    require(partition_from_losses(n, losses) == partition, (n, family, parameters))
    checked_strict_inverse(n, partition, word, check_strict_inverse)
    decoded = decode_area_six_signature(n, signature)
    require((family, parameters) in decoded, (n, family, parameters, decoded))
    return {
        "family": family, "parameters": list(parameters),
        "strict_partition": list(partition),
        "strict_inverse_checked": check_strict_inverse,
        "loss_vector": loss_vector(n, losses),
        "support_rows": sorted(losses),
        "even_descent_positions": [p for p in signature if p % 2 == 0],
        "odd_zero_rows": odd_zero_rows(n, signature),
        **actual,
    }


def six_corner_record(n: int, rows: tuple[int, ...],
                      check_strict_inverse: bool = True) -> dict:
    rows = validate_rows(n, rows, 6)
    partition = six_corner_partition(n, rows)
    return base_record(n, "six_corners", rows, {row: 1 for row in rows},
                       partition, six_corner_word(n, rows),
                       six_corner_signature(n, rows), check_strict_inverse)


def heavy_record(n: int, h: int, singles: tuple[int, int, int],
                 check_strict_inverse: bool = True) -> dict:
    singles = validate_heavy_parameters(n, h, singles)
    partition = heavy_partition(n, h, singles)
    losses = {h: 2, h + 1: 1, **{row: 1 for row in singles}}
    row = base_record(n, "two_one_three_singles", (h, *singles), losses,
                      partition, heavy_word(n, h, singles),
                      heavy_signature(n, h, singles), check_strict_inverse)
    row.update({"heavy_row": h, "ordinary_single_rows": list(singles),
                "forced_successor_row": h + 1,
                "terminal_ordinary_single": singles[-1] == n - 1,
                "terminal_heavy_pair": h == n - 2})
    return row


def double_record(n: int, i: int, k: int,
                  check_strict_inverse: bool = True) -> dict:
    partition = double_partition(n, i, k)
    return base_record(n, "two_two_one_one", (i, k),
                       {i: 2, i + 1: 2, i + 2: 1, k: 1}, partition,
                       double_word(n, i, k), double_signature(n, i, k),
                       check_strict_inverse)


def separated_record(n: int, h: int, k: int,
                     check_strict_inverse: bool = True) -> dict:
    partition = separated_partition(n, h, k)
    return base_record(n, "separated_two_one_blocks", (h, k),
                       {h: 2, h + 1: 1, k: 2, k + 1: 1}, partition,
                       separated_word(n, h, k), separated_signature(n, h, k),
                       check_strict_inverse)


def triple_record(n: int, i: int, check_strict_inverse: bool = True) -> dict:
    partition = triple_partition(n, i)
    return base_record(n, "three_two_one", (i,), {i: 3, i + 1: 2, i + 2: 1},
                       partition, triple_word(n, i), triple_signature(n, i),
                       check_strict_inverse)


def terminal_record(n: int, k: int, l: int,
                    check_strict_inverse: bool = True) -> dict:
    partition = terminal_partition(n, k, l)
    return base_record(n, "terminal_three_one_two_singles", (k, l),
                       {k: 1, l: 1, n - 2: 3, n - 1: 1}, partition,
                       terminal_word(n, k, l), terminal_signature(n, k, l),
                       check_strict_inverse)


def exceptional_record(n: int, check_strict_inverse: bool = True) -> dict:
    partition = exceptional_partition(n)
    return base_record(n, "terminal_two_three_one", (),
                       {n - 3: 2, n - 2: 3, n - 1: 1}, partition,
                       exceptional_word(n), exceptional_signature(n),
                       check_strict_inverse)


def record_from_family(n: int, reading: tuple[str, tuple[int, ...]],
                       check_strict_inverse: bool = False) -> dict:
    family, parameters = reading
    if family == "six_corners":
        return six_corner_record(n, parameters, check_strict_inverse)
    if family == "two_one_three_singles":
        return heavy_record(n, parameters[0], parameters[1:], check_strict_inverse)
    if family == "two_two_one_one":
        return double_record(n, *parameters, check_strict_inverse)
    if family == "separated_two_one_blocks":
        return separated_record(n, *parameters, check_strict_inverse)
    if family == "three_two_one":
        return triple_record(n, *parameters, check_strict_inverse)
    if family == "terminal_three_one_two_singles":
        return terminal_record(n, *parameters, check_strict_inverse)
    if family == "terminal_two_three_one":
        return exceptional_record(n, check_strict_inverse)
    raise VerificationError((n, reading))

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

def area_six_record(n: int, reading: tuple[str, tuple[int, ...]], check: bool) -> dict:
    """Build a selected Q/H record without invoking the old quadratic H scan."""
    family, parameters = reading
    if family == "six_corners":
        partition = six_corner_partition(n, parameters)
        word = six_corner_word(n, parameters)
        signature = six_corner_signature(n, parameters)
        losses = {row: 1 for row in parameters}
    else:
        require(family == "two_one_three_singles", reading)
        h, singles = parameters[0], parameters[1:]
        partition = heavy_partition(n, h, singles)
        word = heavy_word(n, h, singles)
        signature = heavy_signature(n, h, singles)
        losses = {h: 2, h + 1: 1, **{row: 1 for row in singles}}
    actual = path_record(word)
    require(actual["area"] == 6 and actual["descent_positions"] == signature,
            (n, reading, actual, signature))
    require(partition_from_losses(n, losses) == partition, (n, reading))
    if check:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word, (n, reading))
    require(reading in decode_area_six_signature(n, signature), (n, reading))
    return {"family": family, "parameters": list(parameters),
            "strict_partition": list(partition), "strict_inverse_checked": check,
            "loss_vector": loss_vector(n, losses),
            "support_rows": sorted(losses),
            "even_descent_positions": [p for p in signature if p % 2 == 0],
            "odd_zero_rows": odd_zero_rows(n, signature), **actual}


# Shared theorem body; all primitives above are independent.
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
FULL_REPLAY_ORDERS = tuple(range(19, 23))
HIGH_ORDER_REPLAY_ORDERS = (50, 100, 1000)
EXPECTED_BASE_FAMILY_COUNTS = {"triple_corner": 147, "adjacent_two_one": 8}
EXPECTED_LIFTED_FAMILY_COUNTS = {"six_corners": 147, "two_one_three_singles": 8}
BASE_HEAVY_OFFSETS = (3, 4, 5, 6, 7, 8, 10, 11)


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and n >= 0 and 0 <= r <= n else 0


def decode_area_six_signature(n: int, signature: list[int]) -> list[tuple[str, tuple[int, ...]]]:
    """Complete decoder, with an equivalent linear scan in the three-even case.

    The old seven-family decoder is retained for every other parity class.  With
    three even descents, only H can occur.  Equality of a signature is equality
    of its even set and odd-zero rows; checking those rows avoids rebuilding an
    order-n strict partition for every rejected heavy row.  Every accepted
    candidate is still checked against the original complete H signature.
    """
    validate_order(n, 3)
    require(type(signature) is list and
            all(type(position) is int for position in signature), (n, signature))
    require(signature == sorted(set(signature)), (n, signature))
    require(all(1 <= position < 2 * n for position in signature), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    if len(even) != 3:
        return decode_area_six_signature_slow(n, signature)
    ordinary = tuple((position - 2) // 2 for position in even)
    require(ordinary == tuple(sorted(set(ordinary))) and
            0 <= ordinary[0] <= ordinary[-1] < n, (n, signature))
    target_zeros = set(odd_zero_rows(n, signature))
    candidates = []
    for h in range(n - 1):
        if {h, h + 1} & set(ordinary):
            continue
        support = heavy_support(h, ordinary)
        zero = set(ordinary) | {h} | run_successors(n, support)
        if zero != target_zeros:
            continue
        parameters = (h, *ordinary)
        if signature == heavy_signature(n, h, ordinary):
            candidates.append(("two_one_three_singles", parameters))
    candidates = sorted(set(candidates))
    require(candidates, (n, signature, "not an area-six signature"))
    require(len(candidates) <= 3, (n, signature, candidates, "fiber larger than three"))
    if len(candidates) == 3:
        require(candidates == unique_triple_readings(n),
                (n, signature, candidates, "unregistered three-reading fiber"))
    return candidates


def triple_padding_cell_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return safe_binomial(n - 16, 3)


def is_triple_padding_cell(n: int, F: tuple[int, int, int]) -> bool:
    return (type(n) is int and n >= 19 and type(F) is tuple and len(F) == 3 and
            all(type(row) is int for row in F) and
            0 <= F[0] and F[0] + 2 <= F[1] and F[1] + 2 <= F[2] <= n - 15)


def triple_padding_cell_by_index(n: int, index: int) -> tuple[int, int, int]:
    """Lexicographic unranking through (r,s,t) |-> (r,s-1,t-2)."""
    require(type(index) is int and 0 <= index < triple_padding_cell_count(n),
            (n, index))
    size = n - 16  # k-3 ordinary rows after the gap-removing transform.
    ordinary = []
    start = 0
    for position in range(3):
        remaining = 3 - position
        for value in range(start, size - remaining + 1):
            count = safe_binomial(size - value - 1, remaining - 1)
            if index < count:
                ordinary.append(value)
                start = value + 1
                break
            index -= count
        else:
            require(False, (n, index, ordinary))
    r, s, t = ordinary
    result = (r, s + 1, t + 2)
    require(is_triple_padding_cell(n, result), (n, index, result))
    return result


def triple_padding_cells(n: int) -> tuple[tuple[int, int, int], ...]:
    """Materialize cells only for the small full-replay orders."""
    require(type(n) is int and n >= 1, n)
    if n < 19:
        return ()
    result = tuple(triple_padding_cell_by_index(n, index)
                   for index in range(triple_padding_cell_count(n)))
    require(len(result) == triple_padding_cell_count(n), (n, len(result)))
    return result


def low_even_rows(k: int, signature: tuple[int, ...]) -> tuple[int, ...]:
    require(type(k) is int and k >= 0 and type(signature) is tuple, (k, signature))
    return tuple((position - 2) // 2 for position in signature
                 if position % 2 == 0 and 2 <= position <= 2 * k)


def mapped_reading(n: int, F: tuple[int, int, int], family: str,
                   parameters: tuple[int, ...]) -> tuple[str, tuple[int, ...]]:
    require(is_triple_padding_cell(n, F), (n, F))
    r, s, t = F
    k = n - 13
    require(0 <= r and r + 2 <= s and s + 2 <= t <= n - 15, (n, F))
    if family == "triple_corner":
        require(len(parameters) == 3, parameters)
        i, j, h = parameters
        require(0 <= i < j < h < 13, parameters)
        rows = (r, s, t, k + i, k + j, k + h)
        require(0 <= rows[0] < rows[1] < rows[2] < rows[3] < rows[4] < rows[5] < n,
                (n, F, rows))
        return "six_corners", rows
    require(family == "adjacent_two_one" and len(parameters) == 1,
            (family, parameters))
    i = parameters[0]
    require(i in BASE_HEAVY_OFFSETS, i)
    h = k + i
    require(n - 10 <= h <= n - 2 and not {h, h + 1} & {r, s, t},
            (n, F, i, h))
    return "two_one_three_singles", (h, r, s, t)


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
         "reason": "six-corner Q is internally injective and its five or six even descents separate it from every other area-six family"},
        {"collision_kind": "H_non_T_cross_family",
         "possible_for_selected_H": False,
         "reason": "the fixed parity and zero-row classification leaves H--T as the only possible cross-family collision involving H"},
        {"collision_kind": "H1_immediate_continuation",
         "possible_for_selected_H": False,
         "required_single_rows": "{a,a+5,e}",
         "reason": "if the ordinary singles equal F, then a+5<=n-15 and both heavy rows a+1,a+3 are at most n-17, below the selected minimum n-10"},
        {"collision_kind": "H2_terminal_second_block",
         "possible_for_selected_H": False,
         "required_single_row": "n-5",
         "reason": "every selected ordinary single row is at most n-15"},
        {"collision_kind": "H3_chain_immediate_continuation",
         "possible_for_selected_H": False,
         "required_single_rows": "{a,a+3,a+6}",
         "reason": "if these rows equal F, then a+6<=n-15 and both heavy rows a+1,a+4 are at most n-17, below the selected minimum n-10"},
        {"collision_kind": "H4_chain_terminal_absorption",
         "possible_for_selected_H": False,
         "required_single_rows": "{n-6,n-3,d}",
         "reason": "the collision needs high ordinary singles, whereas every selected single lies in F"},
        {"collision_kind": "H5_third_single_terminal_trigger",
         "possible_for_selected_H": False,
         "required_single_rows": "{a,a+3,n-3}",
         "reason": "the required row n-3 cannot belong to F"},
        {"collision_kind": "unique_HHH_nonbinary",
         "possible_for_selected_H": False,
         "required_single_rows": "{n-9,n-6,n-3}",
         "reason": "all three ordinary singles are above the selected maximum n-15"},
        {"collision_kind": "HT_terminal_bridge",
         "possible_for_selected_H": False,
         "required_single_rows": "{n-6,n-3,n-1}",
         "reason": "the unique bridge needs high ordinary singles; independently, selected H has three even descents while T has two"},
        {"collision_kind": "HT_terminal_sweep",
         "possible_for_selected_H": False,
         "required_single_rows": "{k,n-5,n-1}",
         "reason": "every sweep needs high ordinary singles; independently, selected H has three even descents while T has two"},
    ]


def symbolic_certificates() -> list[dict]:
    rows = []
    for code, family, parameters, _signature, _word in BASE_INPUT:
        if family == "triple_corner":
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "six_corners",
                         "lifted_parameter_formula": "(r,s,t,k+i,k+j,k+h)",
                         "triple_padding_count": 3,
                         "possible_area_six_collision_kinds": [],
                         "collision_exclusion": "Q internal injectivity and five-or-six-even-descent cross-family separation",
                         "exact_singleton_at_every_order": True})
        else:
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "two_one_three_singles",
                         "lifted_parameter_formula": "(k+i,r,s,t)",
                         "heavy_row_formula": "n-13+i",
                         "heavy_row_minimum": "n-10",
                         "ordinary_single_rows": "F={r,s,t}",
                         "triple_padding_count": 3,
                         "possible_area_six_collision_kinds": [],
                         "collision_exclusion": "H1/H3 force heavy rows at most n-17; H2/H4/H5, the unique triple and both H--T types require high ordinary singles",
                         "exact_singleton_at_every_order": True})
    require(len(rows) == 155 and
            sum(row["lifted_family"] == "six_corners" for row in rows) == 147 and
            sum(row["lifted_family"] == "two_one_three_singles" for row in rows) == 8,
            rows)
    return rows


def unit_replay(n: int, F: tuple[int, int, int], check_strict_inverse: bool) -> dict:
    require(type(check_strict_inverse) is bool and is_triple_padding_cell(n, F),
            (n, F, check_strict_inverse))
    k = n - 13
    certificates = []
    family_counts = collections.Counter()
    for code, base_family, parameters, base_signature, base_word in BASE_INPUT:
        reading = mapped_reading(n, F, base_family, parameters)
        mapped = area_six_record(n, reading, check_strict_inverse)
        constructed = generalized_word(n, base_word, F)
        base_record = area_three_record(13, base_family, parameters, False)
        partition = generalized_partition(n, tuple(base_record["strict_partition"]), F)
        signature = generalized_signature(k, base_signature, F)
        actual = path_record(constructed)
        require(mapped["word"] == constructed and
                mapped["area"] == actual["area"] == 6 and
                tuple(mapped["descent_positions"]) ==
                tuple(actual["descent_positions"]) == signature and
                tuple(mapped["strict_partition"]) == partition,
                (n, F, code, reading))
        require(decode_area_six_signature(n, list(signature)) == [reading],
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
                             "complete_area_six_decoder_checked": True,
                             "exact_singleton_at_this_unit": True})
    require(dict(family_counts) == EXPECTED_LIFTED_FAMILY_COUNTS and
            len({tuple(row["descent_positions"]) for row in certificates}) == 155 and
            len({row["actual_words"][0] for row in certificates}) == 155,
            (n, F, family_counts))
    return {"order": n, "k": k, "padding_rows": list(F), "padding_size": 3,
            "source_area": 6, "selected_source_key_count": 155,
            "selected_source_path_count": 155,
            "source_family_counts": dict(family_counts),
            "actual_collision_key_count": 0, "actual_key_deficit": 0,
            "additional_actual_source_word_count": 0,
            "all_155_fibers_exact_singletons": True,
            "all_strict_inverses_checked": check_strict_inverse,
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
            for F in triple_padding_cells(n)]
    require(len(rows) == 35 and
            sum(row["selected_source_key_count"] for row in rows) == 5425,
            len(rows))
    check_cross_unit_replays(rows)
    return rows


def high_order_replays() -> list[dict]:
    rows = []
    for n in HIGH_ORDER_REPLAY_ORDERS:
        count = triple_padding_cell_count(n)
        selected = {triple_padding_cell_by_index(n, index)
                    for index in (0, count // 2, count - 1)}
        for F in sorted(selected):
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
            if area == 6:
                require(z213 == triple_padding_cell_count(n),
                        (n, area, z213, triple_padding_cell_count(n)))
            rows.append({"order": n, "area": area,
                         "round215_collision_key_lower_bound": collision,
                         "round215_cardinality_weighted_deficit_lower_bound": deficit,
                         "round216_collision_key_increment": 0,
                         "round216_deficit_increment": 0,
                         "round216_collision_key_lower_bound": collision,
                         "round216_cardinality_weighted_deficit_lower_bound": deficit,
                         "round213_z": z213,
                         "triple_padding_cell_count_at_area_six":
                             triple_padding_cell_count(n) if area == 6 else 0})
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
        "range": "n>=19, k=n-13, F={r,s,t}, 0<=r, r+2<=s, s+2<=t<=k-2=n-15; source area is six",
        "legal_unit_count": "binomial(n-16,3), with the empty range giving zero",
        "Q_lift": "each triple-corner (i,j,h) maps to six_corners(r,s,t,k+i,k+j,k+h)",
        "H_lift": "each selected adjacent-(2,1) parameter i maps to two_one_three_singles(k+i,r,s,t), with k+i>=n-10",
        "word_and_partition_identification": "both sides have the same strict loss partition; the strict root-filter bijection identifies their words",
        "complete_fiber_conclusion": "the complete seven-family area-six decoder returns only the mapped reading; all 155 selected fibers are exact singletons in every legal triple-padding unit",
        "Q_separation": "Q is internally injective and has five or six even descents; H has two or three, T two, D and A at most one, and S and U none",
        "low_heavy_alternative": "in H1 and H3, equality of the ordinary singles with F forces both heavy rows to be at most n-17, below the selected minimum n-10",
        "high_single_alternative": "H2, H4, H5, the unique HHH triple and both H--T types require an ordinary single at least n-9, whereas max F<=n-15",
        "H_other_cross_family_exclusion": "the fixed parity and zero-row classification leaves only H--T as a possible H cross-family collision; selected H also has three even descents while T has two",
        "unit_and_cross_unit_separation": "each unit has 147 Q keys and eight H keys; the three low even descents 2r+2,2s+2,2t+2 recover F and separate distinct units",
        "old_family_separation": "the keys are exactly the Round-213 m=3 core keys, so its ten-family symbolic separation applies unchanged",
        "lower_bound": "extra actual words, collision keys and key deficit are all zero in these selected fibers; the Round-215 lower bounds remain unchanged",
        "scope_boundary": "m>=4, other area-six fibers, target-fiber saturation, multi-row sources and the original area-partner problem are not classified"
    }


def metadata() -> dict:
    return {"round": 216, "section": 222, "date": "2026-12-09",
            "title": "面积三源纤维三填充饱和与零新增下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": "the arbitrary-order complete seven-family area-six decoder, its five H--H types, unique HHH triple, H--T list, D--D and S--S classes, and parity separation",
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round215_witness_sha256": "c7e79000bf9ca85df7f4f117f2b7d88600a7ed045b7e383e2718250b9137c43c",
            "round213_witness_sha256": "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00",
            "round196_witness_sha256": "1f61479f28e024384e25d46364dbc8b620a6d3f9e3a012787fbb25d56d61be6b",
            "independent_replay_scope": "independent paths, area, descents, strict diagrams, area-three records and the full seven-family area-six decoder; old-family separation is inherited symbolically, not re-enumerated"}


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
            "symbolic_area_six_collision_exclusions": exclusions,
            "symbolic_triple_padding_certificates": certificates,
            "full_strict_inverse_replays": full, "high_order_formula_replays": high,
            "unchanged_lower_bound_replays": bounds,
            "summary": {"legal_triple_padding_unit_count_at_order_n": "binomial(n-16,3)",
                        "exact_keys_per_unit": 155, "exact_paths_per_unit": 155,
                        "Q_keys_per_unit": 147, "H_keys_per_unit": 8,
                        "additional_actual_words_per_unit": 0,
                        "actual_collision_keys_per_unit": 0,
                        "actual_key_deficit_per_unit": 0,
                        "full_strict_inverse_unit_count": len(full),
                        "full_strict_inverse_fiber_count": 5425,
                        "high_order_unit_count": len(high),
                        "high_order_fiber_count": 1395,
                        "total_replayed_unit_count": len(all_units),
                        "total_replayed_fiber_count":
                            sum(row["selected_source_key_count"] for row in all_units),
                        "lower_bound_replay_count": len(bounds),
                        "new_collision_key_increment": 0,
                        "new_deficit_increment": 0,
                        "lower_bound_formula_changed": False,
                        "triple_padding_arbitrary_order_saturation_proved": True,
                        "all_positive_padding_saturation_claimed": False,
                        "m_at_least_four_classified": False,
                        "natural_area_partner_constructed": False,
                        "actual_individual_second_exponent_constructed": False,
                        "arbitrary_order_actual_saved_target_constructed": False,
                        "complete_target_decomposition_constructed": False,
                        "original_problem_solved": False}}

if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
