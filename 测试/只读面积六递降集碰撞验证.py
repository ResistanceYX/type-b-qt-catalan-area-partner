#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 196 formal witness.

No project module or repository file is imported or read.  Shifted-ballot
enumeration, area, tableau descents, central closure, strict diagrams, inverse
words, all seven area-six families, every binary collision family, the fixed
unique triple, censuses, count formulas, and every JSON field are rebuilt here.
Normal and optimized bytes coincide.
"""
from __future__ import annotations

from collections import defaultdict
import itertools
import json
import math
import sys

# REPLAY CONSTANTS START
EXHAUSTIVE_MAX_ORDER = 9
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (16,)
HIGH_ORDER_REPLAY_ORDERS = (50, 1000)
EXPECTED_AREA_SIX_COUNTS = {
    1: 0, 2: 0, 3: 2, 4: 7, 5: 20, 6: 50, 7: 113, 8: 235, 9: 456,
}
EXPECTED_FINITE_COLLISION_COUNTS = {
    1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 3, 7: 11, 8: 21, 9: 32,
}
FAMILIES = (
    "six_corners",
    "two_one_three_singles",
    "two_two_one_one",
    "separated_two_one_blocks",
    "three_two_one",
    "terminal_three_one_two_singles",
    "terminal_two_three_one",
)
# REPLAY CONSTANTS END


def shifted_ballot_words(n: int) -> list[str]:
    """Independently enumerate N-subsets and test every ballot prefix."""
    validate_order(n)
    result = []
    for north_count in range(n, 2 * n + 1):
        for positions in itertools.combinations(range(2 * n), north_count):
            selected = set(positions)
            word = "".join("N" if i in selected else "E" for i in range(2 * n))
            height = 0
            legal = True
            for step in word:
                height += 1 if step == "N" else -1
                if height < 0:
                    legal = False
                    break
            if legal:
                result.append(word)
    result.sort()
    require(len(result) == math.comb(2 * n, n), n)
    return result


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


def independent_path_record(word: str) -> dict:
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






class VerificationError(ValueError):
    """A loss vector, word, signature, inverse, census, or witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def binomial(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def maximal_runs(rows: tuple[int, ...]) -> list[tuple[int, int]]:
    require(rows and list(rows) == sorted(set(rows)) and
            all(type(row) is int and row >= 0 for row in rows), rows)
    result: list[tuple[int, int]] = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result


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


def path_record(word: str) -> dict:
    return independent_path_record(word)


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


def decode_area_six_signature(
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


def coordinate_record(row: dict) -> dict:
    return {key: row[key] for key in
            ("word", "area", "descent_positions", "strict_partition", "loss_vector")}


def collision_classes(records: list[dict]) -> list[dict]:
    fibers: dict[tuple[int, ...], list[str]] = defaultdict(list)
    for row in records:
        fibers[tuple(row["descent_positions"])].append(row["word"])
    return [
        {"descent_positions": list(signature), "words": sorted(words),
         "fiber_size": len(words)}
        for signature, words in sorted(fibers.items()) if len(words) > 1
    ]


def nonbinary_collision_classes(records: list[dict]) -> list[dict]:
    return [row for row in collision_classes(records) if row["fiber_size"] >= 3]


def mixed_h_t_collision_classes(records: list[dict]) -> list[dict]:
    fibers: dict[tuple[int, ...], list[dict]] = defaultdict(list)
    for row in records:
        fibers[tuple(row["descent_positions"])].append(row)
    result = []
    for signature, rows in sorted(fibers.items()):
        families = {row["family"] for row in rows}
        if "two_one_three_singles" in families and "terminal_three_one_two_singles" in families:
            result.append({"descent_positions": list(signature),
                           "words": sorted(row["word"] for row in rows),
                           "fiber_size": len(rows)})
    return result


def unique_nonbinary_collision_record(
        n: int, check_strict_inverse: bool = False) -> dict:
    validate_order(n, 9)
    readings = unique_triple_readings(n)
    members = [record_from_family(n, reading, check_strict_inverse)
               for reading in readings]
    classes = collision_classes(members)
    require(len(classes) == 1 and classes[0]["fiber_size"] == 3,
            (n, classes))
    signature = members[0]["descent_positions"]
    require(decode_area_six_signature(n, signature) == readings, (n, signature))
    require(all(member["descent_positions"] == signature for member in members), n)
    base_words = [heavy_word(9, h, (0, 3, 6)) for h in (1, 4, 7)]
    require([member["word"] for member in members] ==
            ["NE" * (n - 9) + word for word in base_words], n)
    return {
        "order": n, "collision_kind": "unique_HHH_nonbinary",
        "ordinary_single_rows": [n - 9, n - 6, n - 3],
        "heavy_rows": [n - 8, n - 5, n - 2],
        "common_odd_zero_rows": odd_zero_rows(n, signature),
        "members": members, "collision_class": classes[0],
        "suspension_of_the_order_nine_area_six_triple": True,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def expected_nonbinary_collision_classes(n: int) -> list[dict]:
    validate_order(n)
    return ([] if n < 9 else
            [unique_nonbinary_collision_record(n)["collision_class"]])


def expected_mixed_specs(n: int) -> list[dict]:
    """The proved H–T cross-family list; no other binary list is implied."""
    validate_order(n)
    if n < 6:
        return []
    specs = [{
        "kind": "terminal_bridge", "parameter": None,
        "terminal": ("terminal_three_one_two_singles", (n - 6, n - 3)),
        "heavy": ("two_one_three_singles",
                  (n - 5, n - 6, n - 3, n - 1)),
    }]
    for k in range(n - 5):
        specs.append({
            "kind": "terminal_sweep", "parameter": k,
            "terminal": ("terminal_three_one_two_singles", (k, n - 5)),
            "heavy": ("two_one_three_singles", (n - 4, k, n - 5, n - 1)),
        })
    return specs


def mixed_h_t_pair_record(n: int, kind: str, parameter: int | None = None,
                          check_strict_inverse: bool = False) -> dict:
    matches = [spec for spec in expected_mixed_specs(n)
               if spec["kind"] == kind and spec["parameter"] == parameter]
    require(len(matches) == 1, (n, kind, parameter))
    spec = matches[0]
    first = record_from_family(n, spec["terminal"], check_strict_inverse)
    second = record_from_family(n, spec["heavy"], check_strict_inverse)
    require(first["word"] != second["word"] and
            first["descent_positions"] == second["descent_positions"], (n, spec))
    classes = collision_classes([first, second])
    require(len(classes) == 1 and classes[0]["fiber_size"] == 2, (n, classes))
    require(set(decode_area_six_signature(n, first["descent_positions"])) ==
            {spec["terminal"], spec["heavy"]}, (n, spec))
    return {
        "order": n, "collision_kind": kind, "family_parameter": parameter,
        "terminal": first, "heavy": second, "collision_class": classes[0],
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def expected_mixed_h_t_pairs(n: int,
                             check_strict_inverse: bool = False) -> list[dict]:
    pairs = [mixed_h_t_pair_record(n, spec["kind"], spec["parameter"],
                                   check_strict_inverse)
             for spec in expected_mixed_specs(n)]
    pairs.sort(key=lambda row: row["collision_class"]["descent_positions"])
    require(len({tuple(row["collision_class"]["descent_positions"])
                 for row in pairs}) == len(pairs), n)
    return pairs


def expected_family_counts(n: int) -> dict:
    validate_order(n)
    return {
        "six_corners": binomial(n, 6),
        "two_one_three_singles": (n - 1) * binomial(n - 2, 3) if n >= 5 else 0,
        "two_two_one_one": max(0, n - 2) * max(0, n - 3),
        "separated_two_one_blocks": binomial(n - 2, 2),
        "three_two_one": max(0, n - 2),
        "terminal_three_one_two_singles": binomial(n - 2, 2),
        "terminal_two_three_one": int(n >= 3),
    }


def area_six_path_count(n: int) -> int:
    return sum(expected_family_counts(n).values())


def family_counts(records: list[dict]) -> dict:
    return {family: sum(row["family"] == family for row in records)
            for family in FAMILIES}


def area_six_records(n: int, check_strict_inverse: bool = True) -> list[dict]:
    """The complete seven-family area-six fiber, built from proved formulas."""
    validate_order(n)
    records: list[dict] = []
    if n >= 6:
        records.extend(six_corner_record(n, rows, check_strict_inverse)
                       for rows in itertools.combinations(range(n), 6))
    if n >= 5:
        for h in range(n - 1):
            remaining = [row for row in range(n) if row not in (h, h + 1)]
            records.extend(heavy_record(n, h, singles, check_strict_inverse)
                           for singles in itertools.combinations(remaining, 3))
    if n >= 4:
        for i in range(n - 2):
            for k in range(n):
                if k not in (i, i + 1, i + 2):
                    records.append(double_record(n, i, k, check_strict_inverse))
        for h in range(n - 1):
            for k in range(h + 2, n - 1):
                records.append(separated_record(n, h, k, check_strict_inverse))
        records.extend(terminal_record(n, k, l, check_strict_inverse)
                       for k, l in itertools.combinations(range(n - 2), 2))
    records.extend(triple_record(n, i, check_strict_inverse)
                   for i in range(max(0, n - 2)))
    if n >= 3:
        records.append(exceptional_record(n, check_strict_inverse))
    records.sort(key=lambda row: row["word"])
    expected_count = area_six_path_count(n)
    require(len(records) == expected_count, (n, len(records), expected_count))
    require(len({row["word"] for row in records}) == expected_count, n)
    require(family_counts(records) == expected_family_counts(n), n)
    collisions = collision_classes(records)
    require(all(row["fiber_size"] <= 3 for row in collisions), (n, collisions))
    require(nonbinary_collision_classes(records) ==
            expected_nonbinary_collision_classes(n), n)
    require(mixed_h_t_collision_classes(records) ==
            [pair["collision_class"] for pair in expected_mixed_h_t_pairs(n)], n)
    return records


def replay_statistics(records: list[dict]) -> dict:
    collisions = collision_classes(records)
    key_count = len({tuple(row["descent_positions"]) for row in records})
    return {
        "area_six_path_count": len(records),
        "area_six_key_count_in_this_replay": key_count,
        "collision_class_count": len(collisions),
        "binary_collision_class_count": sum(row["fiber_size"] == 2 for row in collisions),
        "nonbinary_collision_class_count": sum(row["fiber_size"] >= 3 for row in collisions),
        "singleton_key_count": key_count - len(collisions),
        "maximum_collision_fiber_size": max([1] + [row["fiber_size"] for row in collisions]),
        "no_arbitrary_order_total_key_count_formula_claimed": True,
    }


def formula_replay(n: int) -> dict:
    records = area_six_records(n)
    collisions = collision_classes(records)
    return {
        "order": n, "family_counts": family_counts(records),
        **replay_statistics(records),
        "nonbinary_collision_classes": nonbinary_collision_classes(records),
        "mixed_h_t_collision_classes": mixed_h_t_collision_classes(records),
        "records": records,
        "all_collision_classes_retained_in_this_replay": len(collisions),
        "binary_collision_classifications_claimed": False,
        "closed_form_replay_not_full_path_enumeration": True,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def census_order(n: int) -> dict:
    """Exhaust the whole order, then compare its area-six fiber to the formulas."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    paths = [path_record(word) for word in shifted_ballot_words(n)]
    require(len(paths) == math.comb(2 * n, n), n)
    actual = [row for row in paths if row["area"] == 6]
    for row in actual:
        partition = root_filter_partition(n, row["word"])
        row["strict_partition"] = list(partition)
        delta = staircase(n)
        row["loss_vector"] = [delta[i] - (partition[i] if i < len(partition) else 0)
                              for i in range(n)]
    expected = area_six_records(n)
    require([coordinate_record(row) for row in actual] ==
            [coordinate_record(row) for row in expected], (n, actual, expected))
    collisions = collision_classes(actual)
    require(nonbinary_collision_classes(actual) ==
            expected_nonbinary_collision_classes(n), n)
    require(len(actual) == EXPECTED_AREA_SIX_COUNTS[n] == area_six_path_count(n), n)
    require(len(collisions) == EXPECTED_FINITE_COLLISION_COUNTS[n], (n, collisions))
    return {
        "order": n, "all_paths_checked": len(paths),
        **replay_statistics(actual),
        "nonbinary_collision_classes": nonbinary_collision_classes(actual),
        "mixed_h_t_collision_classes": mixed_h_t_collision_classes(expected),
        "area_six_collision_classes": collisions, "area_six_records": actual,
        "matches_complete_closed_form_classification": True,
        "exhaustive_for_this_order_only": True,
    }


def high_order_boundary_replay(n: int) -> dict:
    """Explicit representatives only; never materialize the full area-six fiber."""
    validate_order(n, 9)
    records = [
        six_corner_record(n, (0, 1, 2, 3, 4, 5), False),
        six_corner_record(n, (0, 1, 2, 3, 4, n - 1), False),
        heavy_record(n, 0, (2, 3, 4), False),
        heavy_record(n, n - 2, (0, 1, 2), False),
        double_record(n, 0, 4, False),
        double_record(n, n - 3, 0, False),
        double_record(n, 0, n - 1, False),
        separated_record(n, 0, 2, False),
        separated_record(n, n - 4, n - 2, False),
        triple_record(n, 0, False), triple_record(n, n - 3, False),
        terminal_record(n, 0, 1, False),
        terminal_record(n, 0, n - 5, False),
        terminal_record(n, n - 6, n - 3, False),
        exceptional_record(n, False),
    ]
    triple = unique_nonbinary_collision_record(n)
    records.extend(triple["members"])
    selected_pairs = [
        mixed_h_t_pair_record(n, "terminal_bridge"),
        mixed_h_t_pair_record(n, "terminal_sweep", 0),
        mixed_h_t_pair_record(n, "terminal_sweep", n - 6),
    ]
    for pair in selected_pairs:
        records.extend((pair["terminal"], pair["heavy"]))
    by_word = {row["word"]: row for row in records}
    records = [by_word[word] for word in sorted(by_word)]
    require(set(family_counts(records)) == set(FAMILIES) and
            all(family_counts(records)[family] >= 1 for family in FAMILIES), n)
    require(all(row["area"] == 6 and not row["strict_inverse_checked"]
                for row in records), n)
    require(nonbinary_collision_classes(records) == [triple["collision_class"]], n)
    require(mixed_h_t_collision_classes(records) ==
            [pair["collision_class"] for pair in
             sorted(selected_pairs,
                    key=lambda row: row["collision_class"]["descent_positions"])], n)
    return {
        "order": n,
        "arithmetic_area_six_path_count": area_six_path_count(n),
        "arithmetic_nonbinary_collision_class_count": 1,
        "representatives": records,
        "representative_nonbinary_collision_classes": [triple["collision_class"]],
        "selected_mixed_h_t_pairs": selected_pairs,
        "full_fiber_enumerated": False,
        "strict_partition_bijection_replayed_at_this_order": False,
        "arbitrary_order_total_key_count_computed": False,
    }


def metadata() -> dict:
    return {
        "round": 195, "section": 201, "date": "2026-12-07",
        "title": "Area-six nonbinary full-descent-set fibers at arbitrary order",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=6",
        "independent_structure_source": (
            "seven shifted-staircase loss compositions, maximal-run successor sets, "
            "odd-zero and even-descent formulas, and finite local run comparisons; "
            "independently replayed using only the standard library"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "complete_strict_diagram_classification": (
            "With beta_i=delta_(n,i)-mu_i and sum(beta_i)=6, strictness before the "
            "zero tail is beta_i<=beta_(i+1)+1.  The legal types are exactly: six "
            "single corners Q; one loss 2 at h followed by 1 at h+1 and three other "
            "single corners H; a contiguous (2,2,1) block plus one external single "
            "corner D; two separated (2,1) heavy blocks S; a contiguous (3,2,1) "
            "block A; terminal (3,1) together with two earlier singles T; and the "
            "unique terminal (2,3,1) object U.  In particular separated heavy blocks "
            "and the terminal (2,3,1) tail cannot be omitted."
        ),
        "area_six_path_count": (
            "C(n,6)+4C(n-1,4)+(n-2)^2+2C(n-2,2)+1_(n>=3), with unsafe "
            "low-order terms interpreted by the seven individual family counts"
        ),
        "uniform_signature_formulas": (
            "For a corner support R, Q(R) denotes its nonterminal run successors.  "
            "Even descents are 2r+2 for nonterminal ordinary single corners.  Odd "
            "zero rows are respectively R union Q(R) for Q; S union {h} union "
            "Q({h,h+1} union S) for H; {i,k} union Q({i,i+1,i+2,k}) for D; "
            "{h,k} union Q({h,h+1,k,k+1}) for S; the interval from i through "
            "min(i+3,n-1) for A; {k,l,n-2,n-1} union Q({k,l,n-2,n-1}) for T; "
            "and {n-3,n-1} for U.  A always has even descent 2i+4, D has 2k+2 "
            "exactly when k<n-1, T has 2k+2 and 2l+2, and S and U have none."
        ),
        "nonheavy_family_multiplicity_bounds": (
            "Q and T are decoded by even descents, A by its unique even descent, and "
            "U is a single object isolated by its two zero rows.  In D, a common "
            "signature fixes k, including k=n-1 when no even descent exists.  If "
            "i<j share a signature, the smaller i must lie in Q({j,j+1,j+2,k}); "
            "since i<j+3, this forces i=k+1.  Three D starts would therefore give "
            "two different smaller starts equal to k+1.  In S, h=min Z is fixed.  "
            "For two colliding second starts j<j', membership of j in the other zero "
            "set forces j=h+2, so three starts are impossible.  Explicit parity and "
            "zero comparisons exclude every D/S/A/U cross-family equality."
        ),
        "heavy_gap_lemma_and_unique_triple": (
            "Even descents recover the three ordinary singles S, including terminal "
            "membership.  Fix S and compare U(h)={h} union Q({h,h+1} union S).  "
            "If h<h' share U and h=s+1 for s in S, then s+3 belongs to U_h.  If "
            "h' is not s+3 and s+3 is not in S, it cannot belong to U_h'; the legal "
            "heavy pair at h excludes the potentially exceptional single s+2.  For "
            "three starts h1<h2<h3, membership of each smaller start in every later "
            "U makes h1-1 and h2-1 ordinary singles.  Legality and the gap lemma "
            "give h1=a+1, h2=a+4 and a,a+3 in S: a larger second predecessor would "
            "make the nonterminal heavy successor h2+2 an extra element of U(h2).  "
            "Applying the same membership and successor comparison to h3, and "
            "separately rejecting the terminal subcase h3=a+6, leaves S="
            "{a,a+3,a+6} and starts a+1,a+4,a+7.  The first two common U are "
            "{a+1,a+4,a+7}; the third has an additional a+9 unless its last run "
            "is terminal.  Hence a+8=n-1, giving exactly S={n-9,n-6,n-3} and "
            "h=n-8,n-5,n-2.  Any four starts contain triples with two different "
            "maxima, impossible because each triple's maximum is n-2."
        ),
        "H_T_cross_family_uniqueness": (
            "A T(k,l) signature can meet H only with ordinary singles "
            "{k,l,n-1}.  After cancelling these fixed zero rows, the target is "
            "V={n-2} union Q({k,l,n-2,n-1}).  Since h=n-2 is illegal for such "
            "H, its start must be a member of Q_T, hence k+1 or l+1.  The four "
            "adjacency/terminal cases compare run successors explicitly.  The "
            "h=k+1 case has only (k,l)=(n-6,n-3), h=n-5; the h=l+1 case has "
            "only l=n-5, h=n-4, with 0<=k<=n-6.  Thus each T meets at most one "
            "H, and there are exactly n-4 such binary classes for n>=6."
        ),
        "nonbinary_conclusion": (
            "Parity counts isolate Q and leave H–T as the only possible cross-family "
            "collision involving size-two even-descent classes.  All other fibers "
            "have at most two paths; H has at most three; and each T admits at most "
            "one H.  Therefore every nonbinary area-six fiber is the unique HHH "
            "family above.  It exists exactly for n>=9, and no fiber has four or "
            "more paths.  Binary area-six fibers are not completely listed."
        ),
        "areas_proved_complete_at_every_order": [0, 1, 2, 3],
        "area_four_and_five_exactly_classified_at_every_order": True,
        "area_six_nonbinary_fibers_exactly_classified_at_every_order": True,
        "area_six_all_binary_fibers_classified": False,
        "area_six_complete_at_every_order": False,
        "global_key_injective_claimed": False,
        "global_collision_classification_claimed": False,
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "partner_excluded": False, "partner_constructed": False,
        "saved_target_used": False, "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [census_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    triples = [unique_nonbinary_collision_record(n)
               for n in tuple(range(9, 13)) + (16,)]
    mixed = [pair for n in tuple(range(6, 13)) + (16,)
             for pair in expected_mixed_h_t_pairs(n)]
    high = [high_order_boundary_replay(n) for n in HIGH_ORDER_REPLAY_ORDERS]
    require(sum(row["all_paths_checked"] for row in finite) == 66196, finite)
    require(sum(row["area_six_path_count"] for row in finite) == 883, finite)
    require(sum(row["collision_class_count"] for row in finite) == 67, finite)
    require(sum(row["nonbinary_collision_class_count"] for row in finite) == 1, finite)
    require([row["area_six_path_count"] for row in finite] ==
            [EXPECTED_AREA_SIX_COUNTS[n] for n in range(1, 10)], finite)
    require(sum(row["area_six_path_count"] for row in formulas) == 19456, formulas)
    require(sum(row["collision_class_count"] for row in formulas) == 478, formulas)
    require(sum(row["nonbinary_collision_class_count"] for row in formulas) == 5, formulas)
    require(sum(row["mixed_h_t_collision_classes"] != [] for row in formulas) == 8,
            formulas)
    require(len(triples) == 5 and len(mixed) == 47, (triples, mixed))
    require(sum(len(row["representatives"]) for row in high) == 44, high)
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_area_six_censuses": finite,
        "closed_form_area_six_replays": formulas,
        "unique_nonbinary_collision_replays": triples,
        "mixed_h_t_collision_replays": mixed,
        "high_order_boundary_replays": high,
        "summary": {
            "areas_with_arbitrary_order_descent_set_completeness": [0, 1, 2, 3],
            "area_six_count_formula": (
                "C(n,6)+4C(n-1,4)+(n-2)^2+2C(n-2,2)+1_(n>=3), "
                "with safe familywise low-order interpretation"
            ),
            "area_six_nonbinary_classes_for_n_at_most_eight": 0,
            "area_six_nonbinary_classes_for_each_n_at_least_nine": 1,
            "area_six_nonbinary_fiber_sizes": [3],
            "area_six_four_or_larger_fibers": 0,
            "unique_nonbinary_family": (
                "H(n,n-8;{n-9,n-6,n-3}), H(n,n-5;{n-9,n-6,n-3}), "
                "H(n,n-2;{n-9,n-6,n-3})"
            ),
            "mixed_h_t_classes_for_each_n_at_least_six": "n-4",
            "all_area_six_binary_collisions_classified": False,
            "arbitrary_order_area_six_total_key_count_formula_claimed": False,
            "global_key_injective_claimed": False,
            "global_collision_classification_claimed": False,
            "area_six_collision_is_partner_nonexistence_proof": False,
            "other_area_six_paths_are_partner_existence_proof": False,
            "partner_constructed": False, "partner_excluded": False,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "all_paths_checked_per_order_sum": 66196,
            "finite_area_six_records": 883,
            "finite_area_six_collision_classes": 67,
            "finite_area_six_nonbinary_classes": 1,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_area_six_records": 19456,
            "closed_form_collision_classes": 478,
            "closed_form_nonbinary_classes": 5,
            "closed_form_mixed_h_t_classes": 47,
            "high_order_replay_orders": list(HIGH_ORDER_REPLAY_ORDERS),
            "high_order_explicit_representatives": 44,
            "high_order_nonbinary_classes": 2,
            "high_order_full_fibers_enumerated": False,
            "saved_target_coefficients_used": False, "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_proof": (
                "The seven-family loss classification, parity and zero-run formulas, "
                "D/S multiplicity arguments, H gap lemma, and four-case H–T run "
                "comparison prove the nonbinary classification at every order.  No "
                "finite enumeration is a logical premise."
            ),
            "finite_census": (
                "Orders one through nine enumerate 66196 paths in total and 883 "
                "area-six paths.  Collision counts by order are 0,0,0,0,0,3,11,21,32.  "
                "Only order nine has a nonbinary class, of size three.  These are "
                "finite facts."
            ),
            "closed_form_and_high_order_replay": (
                "The 19456 closed-form records, 478 replayed collision classes, five "
                "unique triples, and 47 H–T pairs replay proved formulas.  Orders 50 "
                "and 1000 use 22 explicit representatives each; their full area-six "
                "fibers and total key sets are not enumerated."
            ),
            "scope_boundary": (
                "This theorem classifies all area-six fibers of size at least three "
                "and all H–T mixed fibers, but does not list every binary area-six "
                "collision.  It gives no arbitrary-order total area-six key-count "
                "formula and classifies no area-seven fiber."
            ),
            "partner_meaning": (
                "The unique triple identifies precise information loss in this one "
                "key; it neither excludes every natural area partner nor constructs "
                "one.  Bounds on other fibers likewise do not prove preservation of "
                "the saved target."
            ),
            "original_problem": (
                "No natural area partner, actual individual second exponent, "
                "arbitrary-order saved target, or complete target decomposition is "
                "obtained.  The original problem remains unsolved."
            ),
        },
    }



# The old definitions remain reachable while the Round 196 layer is added.
base = sys.modules[__name__]

EXHAUSTIVE_MAX_ORDER = 9
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (16,)
BINARY_REPLAY_ORDERS = tuple(range(6, 13)) + (16,)
HIGH_ORDER_REPLAY_ORDERS = (50, 1000)
EXPECTED_AREA_SIX_COUNTS = {
    1: 0, 2: 0, 3: 2, 4: 7, 5: 20, 6: 50, 7: 113, 8: 235, 9: 456,
}
EXPECTED_BINARY_COLLISION_COUNTS = {
    1: 0, 2: 0, 3: 0, 4: 0, 5: 0, 6: 3, 7: 11, 8: 21, 9: 31,
}
HEAVY_FAMILY = "two_one_three_singles"
DOUBLE_FAMILY = "two_two_one_one"
SEPARATED_FAMILY = "separated_two_one_blocks"


def area_six_heavy_binary_class_count(n: int) -> int:
    """Number of binary H--H classes, excluding all pairs inside the HHH triple."""
    validate_order(n)
    if n <= 6:
        return 0
    if n in (7, 8):
        return 3 * (n - 6) * (n - 3) // 2
    return (3 * n * n - 27 * n + 48) // 2


def area_six_binary_collision_class_count(n: int) -> int:
    validate_order(n)
    if n <= 5:
        return 0
    if n == 6:
        return 3
    if n == 7:
        return 11
    if n == 8:
        return 21
    return (3 * n * n - 25 * n + 44) // 2


def area_six_collision_class_count(n: int) -> int:
    return area_six_binary_collision_class_count(n) + int(n >= 9)


def area_six_key_count(n: int) -> int:
    """Each binary class loses one key; the unique triple loses two."""
    validate_order(n)
    return (base.area_six_path_count(n) - area_six_binary_collision_class_count(n)
            - 2 * int(n >= 9))


def _spec(kind: str, parameters: tuple[int, ...],
          left: tuple[str, tuple[int, ...]],
          right: tuple[str, tuple[int, ...]]) -> dict:
    require(left != right, (kind, left))
    return {"kind": kind, "parameters": list(parameters),
            "left": left, "right": right}


def expected_binary_specs(n: int) -> list[dict]:
    """The proved exhaustive binary list, without constructing any path.

    F3, F4, and F5 each lose one raw parameter from order nine: those three
    parameters are the three two-member subsets of the unique HHH triple.
    """
    validate_order(n)
    specs: list[dict] = []

    # F1: adjacent heavy blocks with immediate continuation by a+5.
    for a in range(max(0, n - 5)):
        for e in list(range(a)) + list(range(a + 6, n)):
            singles = tuple(sorted((a, a + 5, e)))
            specs.append(_spec(
                "H1_immediate_continuation", (a, e),
                (HEAVY_FAMILY, (a + 1, *singles)),
                (HEAVY_FAMILY, (a + 3, *singles)),
            ))

    # F2: the second heavy block is terminal; two earlier singles are free.
    a = n - 5
    for earlier in itertools.combinations(range(max(0, n - 5)), 2):
        singles = tuple(sorted((a, *earlier)))
        specs.append(_spec(
            "H2_terminal_second_block", earlier,
            (HEAVY_FAMILY, (a + 1, *singles)),
            (HEAVY_FAMILY, (a + 3, *singles)),
        ))

    # F3: three-block chain with immediate continuation.
    for a in range(max(0, n - 6)):
        if n >= 9 and a == n - 9:
            continue
        singles = (a, a + 3, a + 6)
        specs.append(_spec(
            "H3_chain_immediate_continuation", (a,),
            (HEAVY_FAMILY, (a + 1, *singles)),
            (HEAVY_FAMILY, (a + 4, *singles)),
        ))

    # F4: three-block chain whose second heavy run is absorbed at the terminal.
    a = n - 6
    for d in range(max(0, n - 6)):
        if n >= 9 and d == n - 9:
            continue
        singles = tuple(sorted((a, a + 3, d)))
        specs.append(_spec(
            "H4_chain_terminal_absorption", (d,),
            (HEAVY_FAMILY, (a + 1, *singles)),
            (HEAVY_FAMILY, (a + 4, *singles)),
        ))

    # F5: the third single triggers equality with the terminal heavy block.
    for a in range(max(0, n - 6)):
        if n >= 9 and a == n - 9:
            continue
        singles = (a, a + 3, n - 3)
        specs.append(_spec(
            "H5_third_single_terminal_trigger", (a,),
            (HEAVY_FAMILY, (a + 1, *singles)),
            (HEAVY_FAMILY, (n - 2, *singles)),
        ))

    # The H--T list was completely proved in Round 195 and is unchanged.
    for old in base.expected_mixed_specs(n):
        specs.append(_spec(
            "HT_" + old["kind"],
            () if old["parameter"] is None else (old["parameter"],),
            old["terminal"], old["heavy"],
        ))

    # Unique D--D and S--S terminal-absorption suspensions.
    if n >= 7:
        specs.append(_spec(
            "D_terminal_absorption", (),
            (DOUBLE_FAMILY, (n - 6, n - 7)),
            (DOUBLE_FAMILY, (n - 3, n - 7)),
        ))
    if n >= 6:
        specs.append(_spec(
            "S_terminal_absorption", (),
            (SEPARATED_FAMILY, (n - 6, n - 4)),
            (SEPARATED_FAMILY, (n - 6, n - 2)),
        ))

    require(len(specs) == area_six_binary_collision_class_count(n),
            (n, len(specs), area_six_binary_collision_class_count(n)))
    reading_pairs = [frozenset((row["left"], row["right"])) for row in specs]
    require(len(set(reading_pairs)) == len(reading_pairs), (n, "duplicate reading pair"))
    return specs


def binary_pair_from_spec(n: int, spec: dict,
                          check_strict_inverse: bool = False) -> dict:
    first = base.record_from_family(n, spec["left"], check_strict_inverse)
    second = base.record_from_family(n, spec["right"], check_strict_inverse)
    require(first["word"] != second["word"] and
            first["descent_positions"] == second["descent_positions"], (n, spec))
    classes = base.collision_classes([first, second])
    require(len(classes) == 1 and classes[0]["fiber_size"] == 2, (n, spec, classes))
    decoded = base.decode_area_six_signature(n, first["descent_positions"])
    require(set(decoded) == {spec["left"], spec["right"]}, (n, spec, decoded))
    return {
        "order": n, "collision_kind": spec["kind"],
        "family_parameters": spec["parameters"],
        "first": first, "second": second, "collision_class": classes[0],
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def binary_pair_record(n: int, kind: str, parameters: tuple[int, ...] = (),
                       check_strict_inverse: bool = False) -> dict:
    matches = [spec for spec in expected_binary_specs(n)
               if spec["kind"] == kind and tuple(spec["parameters"]) == parameters]
    require(len(matches) == 1, (n, kind, parameters))
    return binary_pair_from_spec(n, matches[0], check_strict_inverse)


def expected_binary_pairs(n: int, check_strict_inverse: bool = False) -> list[dict]:
    pairs = [binary_pair_from_spec(n, spec, check_strict_inverse)
             for spec in expected_binary_specs(n)]
    pairs.sort(key=lambda row: row["collision_class"]["descent_positions"])
    require(len(pairs) == area_six_binary_collision_class_count(n), n)
    signatures = [tuple(row["collision_class"]["descent_positions"]) for row in pairs]
    require(len(set(signatures)) == len(signatures), (n, "duplicate binary signature"))
    return pairs


def expected_binary_collision_classes(n: int) -> list[dict]:
    return [pair["collision_class"] for pair in expected_binary_pairs(n)]


def expected_all_collision_classes(n: int) -> list[dict]:
    classes = expected_binary_collision_classes(n) + base.expected_nonbinary_collision_classes(n)
    classes.sort(key=lambda row: row["descent_positions"])
    require(len(classes) == area_six_collision_class_count(n), n)
    signatures = [tuple(row["descent_positions"]) for row in classes]
    require(len(set(signatures)) == len(signatures), (n, "binary/nonbinary overlap"))
    return classes


def area_six_collision_checked_records(n: int, check_strict_inverse: bool = True) -> list[dict]:
    """Complete seven-family records, now checked against every collision class."""
    records = base.area_six_records(n, check_strict_inverse)
    collisions = base.collision_classes(records)
    require(collisions == expected_all_collision_classes(n),
            (n, "unregistered or missing collision", collisions))
    key_count = len({tuple(row["descent_positions"]) for row in records})
    require(key_count == area_six_key_count(n), (n, key_count, area_six_key_count(n)))
    return records


def collision_replay_statistics(records: list[dict]) -> dict:
    collisions = base.collision_classes(records)
    binary = sum(row["fiber_size"] == 2 for row in collisions)
    nonbinary = sum(row["fiber_size"] >= 3 for row in collisions)
    key_count = len({tuple(row["descent_positions"]) for row in records})
    require(binary + nonbinary == len(collisions), "unexpected fiber size")
    return {
        "area_six_path_count": len(records),
        "area_six_key_count": key_count,
        "collision_class_count": len(collisions),
        "binary_collision_class_count": binary,
        "nonbinary_collision_class_count": nonbinary,
        "singleton_key_count": key_count - len(collisions),
        "maximum_collision_fiber_size": max([1] + [row["fiber_size"] for row in collisions]),
    }


def collision_formula_replay(n: int) -> dict:
    records = area_six_collision_checked_records(n)
    collisions = base.collision_classes(records)
    counts = base.family_counts(records)
    require(counts == base.expected_family_counts(n), (n, counts))
    return {
        "order": n, "family_counts": counts, **collision_replay_statistics(records),
        "collision_classes": collisions, "records": records,
        "all_binary_collision_classes_match_the_proved_list": True,
        "closed_form_replay_not_full_path_enumeration": True,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def collision_census_order(n: int) -> dict:
    """Exhaust the whole order and compare every area-six collision class."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    row = base.census_order(n)
    collisions = row["area_six_collision_classes"]
    require(collisions == expected_all_collision_classes(n), (n, collisions))
    require(row["area_six_path_count"] == EXPECTED_AREA_SIX_COUNTS[n] ==
            base.area_six_path_count(n), n)
    require(row["area_six_key_count_in_this_replay"] == area_six_key_count(n), n)
    require(row["binary_collision_class_count"] ==
            EXPECTED_BINARY_COLLISION_COUNTS[n] ==
            area_six_binary_collision_class_count(n), n)
    row.pop("no_arbitrary_order_total_key_count_formula_claimed")
    row["area_six_key_count"] = area_six_key_count(n)
    row["all_binary_collision_classes_match_the_proved_list"] = True
    row["arbitrary_order_key_formula_checked_for_this_order_only"] = True
    return row


def high_order_selected_specs(n: int) -> list[dict]:
    """One representative of each new binary mechanism; never the full quadratic list."""
    validate_order(n, 10)
    first_singles = tuple(sorted((0, 5, n - 1)))
    second_singles = tuple(sorted((0, 1, n - 5)))
    fourth_singles = tuple(sorted((0, n - 6, n - 3)))
    return [
        _spec("D_terminal_absorption", (),
              (DOUBLE_FAMILY, (n - 6, n - 7)),
              (DOUBLE_FAMILY, (n - 3, n - 7))),
        _spec("S_terminal_absorption", (),
              (SEPARATED_FAMILY, (n - 6, n - 4)),
              (SEPARATED_FAMILY, (n - 6, n - 2))),
        _spec("H1_immediate_continuation", (0, n - 1),
              (HEAVY_FAMILY, (1, *first_singles)),
              (HEAVY_FAMILY, (3, *first_singles))),
        _spec("H2_terminal_second_block", (0, 1),
              (HEAVY_FAMILY, (n - 4, *second_singles)),
              (HEAVY_FAMILY, (n - 2, *second_singles))),
        _spec("H3_chain_immediate_continuation", (0,),
              (HEAVY_FAMILY, (1, 0, 3, 6)),
              (HEAVY_FAMILY, (4, 0, 3, 6))),
        _spec("H4_chain_terminal_absorption", (0,),
              (HEAVY_FAMILY, (n - 5, *fourth_singles)),
              (HEAVY_FAMILY, (n - 2, *fourth_singles))),
        _spec("H5_third_single_terminal_trigger", (0,),
              (HEAVY_FAMILY, (1, 0, 3, n - 3)),
              (HEAVY_FAMILY, (n - 2, 0, 3, n - 3))),
    ]


def collision_high_order_boundary_replay(n: int) -> dict:
    """Explicit representatives only, including every binary mechanism."""
    old = base.high_order_boundary_replay(n)
    selected = [binary_pair_from_spec(n, spec, False)
                for spec in high_order_selected_specs(n)]
    by_word = {row["word"]: row for row in old["representatives"]}
    for pair in selected:
        by_word[pair["first"]["word"]] = pair["first"]
        by_word[pair["second"]["word"]] = pair["second"]
    records = [by_word[word] for word in sorted(by_word)]
    require(len(records) == 36, (n, len(records)))
    collisions = base.collision_classes(records)
    expected = (old["representative_nonbinary_collision_classes"] +
                [pair["collision_class"] for pair in old["selected_mixed_h_t_pairs"]] +
                [pair["collision_class"] for pair in selected])
    expected.sort(key=lambda row: row["descent_positions"])
    require(collisions == expected, (n, collisions, expected))
    require(sum(row["fiber_size"] == 2 for row in collisions) == 10 and
            sum(row["fiber_size"] == 3 for row in collisions) == 1, (n, collisions))
    return {
        "order": n,
        "arithmetic_area_six_path_count": base.area_six_path_count(n),
        "arithmetic_binary_collision_class_count": area_six_binary_collision_class_count(n),
        "arithmetic_collision_class_count": area_six_collision_class_count(n),
        "arithmetic_area_six_key_count": area_six_key_count(n),
        "representatives": records,
        "representative_collision_classes": collisions,
        "selected_new_binary_pairs": selected,
        "selected_mixed_h_t_pairs": old["selected_mixed_h_t_pairs"],
        "representative_nonbinary_collision_classes":
            old["representative_nonbinary_collision_classes"],
        "full_fiber_enumerated": False,
        "strict_partition_bijection_replayed_at_this_order": False,
        "complete_binary_list_constructed_at_this_order": False,
        "arithmetic_formulas_evaluated_without_full_fiber_enumeration": True,
    }


def metadata() -> dict:
    return {
        "round": 196, "section": 202, "date": "2026-12-08",
        "title": "Exact arbitrary-order area-six full-descent-set collisions and key count",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=6",
        "independent_structure_source": (
            "the fixed seven-family loss classification, maximal-run successor equations, "
            "terminal absorption, the H gap lemma, and explicit finite-set comparisons; "
            "independently replayed using only the standard library"
        ),
        "round_195_nonbinary_classification_modified": False,
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "fixed_round_195_inputs": (
            "The seven families, their parity signatures, the exclusion of all cross-family "
            "collisions other than H--T, the n-4 H--T classes, and the unique HHH triple "
            "from order nine are used unchanged.  No four-path fiber exists."
        ),
        "D_binary_uniqueness": (
            "A common D signature fixes the external single k.  If i<j are the two starts, "
            "Round 195 gives i=k+1.  The first support is the run k,...,k+3, so j, being a "
            "larger fixed zero of the second path, must be its successor k+4.  The second "
            "path has no further zero exactly when its triple k+4,k+5,k+6 is terminal.  "
            "Thus k=n-7 and the only pair is D(n-6,n-7)=D(n-3,n-7), for n>=7.  Its zero "
            "rows are {n-7,n-6,n-3} and its even descent is 2n-12."
        ),
        "S_binary_uniqueness": (
            "The first start h=min Z is fixed.  If j<j' are second starts, Round 195 gives "
            "j=h+2.  The first support is the run h,...,h+3; membership of the larger fixed "
            "zero j' forces j'=h+4.  Avoiding one further successor forces the second block "
            "h+4,h+5 to be terminal.  Hence h=n-6 and the only pair is "
            "S(n-6,n-4)=S(n-6,n-2), for n>=6, with zero rows {n-6,n-4,n-2} and no even descent."
        ),
        "H_binary_case_split": (
            "Fix the ordinary singles S and compare h<h'.  Membership of h in U(h') gives "
            "a=h-1 in S.  The gap lemma leaves h'=a+3 or a+3 in S.  In the first case, the "
            "second heavy run must either join an immediate single a+5 or be terminal; these "
            "are H1 and H2.  In the second case write S={a,a+3,d}.  Membership of h' in U(a+1) "
            "leaves h'=a+4 or h'=d+1.  The first alternative requires d=a+6 or terminal "
            "absorption, giving H3 and H4; the second requires d=n-3 and a terminal heavy "
            "block, giving H5.  Adjacent runs are included rather than treated as separated."
        ),
        "five_H_binary_families": (
            "H1: S={a,a+5,e}, starts a+1,a+3, with 0<=a<=n-6 and e<a or e>=a+6; "
            "H2: a=n-5, starts n-4,n-2, and the two other singles are chosen from 0,...,n-6; "
            "H3: S={a,a+3,a+6}, starts a+1,a+4, with 0<=a<=n-7; "
            "H4: S={n-6,n-3,d}, starts n-5,n-2, with 0<=d<=n-7; "
            "H5: S={a,a+3,n-3}, starts a+1,n-2, with 0<=a<=n-7.  H3/H4/H5 respectively "
            "exclude a=n-9, d=n-9, a=n-9 when n>=9, because those are the three pairs inside "
            "the unique HHH triple.  All other signatures are distinct."
        ),
        "H_raw_and_binary_counts": (
            "H1 contributes (n-5)(n-6), H2 contributes C(n-5,2), and H3/H4/H5 have n-6 raw "
            "parameters each.  For n>=9, one raw parameter in each of H3/H4/H5 is nonbinary, "
            "so their combined binary contribution is 3(n-7).  Thus H--H has 0 classes for "
            "n<=6, 6 at n=7, 15 at n=8, and (3n^2-27n+48)/2 for n>=9."
        ),
        "complete_binary_conclusion": (
            "All binary classes are exactly the five H--H types, the previously proved H--T "
            "types, the unique D--D type, and the unique S--S type.  There are 0 for n<=5, "
            "3 at n=6, 11 at n=7, 21 at n=8, and (3n^2-25n+44)/2 for n>=9."
        ),
        "all_collision_and_key_counts": (
            "The total collision-class count is B6(n)+1_(n>=9).  If P6(n) is the fixed "
            "seven-family path count with its safe low-order convention, the distinct-key "
            "count is K6(n)=P6(n)-B6(n)-2*1_(n>=9): every binary class reduces the path "
            "count by one and the unique triple reduces it by two."
        ),
        "areas_proved_complete_at_every_order": [0, 1, 2, 3],
        "area_four_and_five_exactly_classified_at_every_order": True,
        "area_six_all_binary_fibers_classified": True,
        "area_six_exactly_classified_at_every_order": True,
        "area_six_complete_at_every_order": False,
        "area_seven_classified": False,
        "global_key_injective_claimed": False,
        "global_collision_classification_claimed": False,
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "partner_excluded": False, "partner_constructed": False,
        "saved_target_used": False, "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [collision_census_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [collision_formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    binary = [pair for n in BINARY_REPLAY_ORDERS for pair in expected_binary_pairs(n)]
    high = [collision_high_order_boundary_replay(n) for n in HIGH_ORDER_REPLAY_ORDERS]
    require(sum(row["all_paths_checked"] for row in finite) == 66196, finite)
    require(sum(row["area_six_path_count"] for row in finite) == 883, finite)
    require(sum(row["binary_collision_class_count"] for row in finite) == 66, finite)
    require(sum(row["collision_class_count"] for row in finite) == 67, finite)
    require(sum(row["nonbinary_collision_class_count"] for row in finite) == 1, finite)
    require([row["area_six_path_count"] for row in finite] ==
            [EXPECTED_AREA_SIX_COUNTS[n] for n in range(1, 10)], finite)
    require([row["binary_collision_class_count"] for row in finite] ==
            [EXPECTED_BINARY_COLLISION_COUNTS[n] for n in range(1, 10)], finite)
    require(sum(row["area_six_path_count"] for row in formulas) == 19456, formulas)
    require(sum(row["binary_collision_class_count"] for row in formulas) == 473, formulas)
    require(sum(row["collision_class_count"] for row in formulas) == 478, formulas)
    require(sum(row["nonbinary_collision_class_count"] for row in formulas) == 5, formulas)
    require(len(binary) == 473 and
            sum(len((pair["first"], pair["second"])) for pair in binary) == 946, binary)
    require(sum(len(row["representatives"]) for row in high) == 72, high)
    require([row["arithmetic_area_six_path_count"] for row in high] ==
            [16742765, 1368338306807515], high)
    require([row["arithmetic_binary_collision_class_count"] for row in high] ==
            [3147, 1487522], high)
    require([row["arithmetic_area_six_key_count"] for row in high] ==
            [16739616, 1368338305319991], high)
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_area_six_censuses": finite,
        "closed_form_area_six_replays": formulas,
        "closed_form_binary_collision_replays": binary,
        "high_order_boundary_replays": high,
        "summary": {
            "areas_with_arbitrary_order_descent_set_completeness": [0, 1, 2, 3],
            "area_six_count_formula": (
                "the fixed seven-family P6(n), with safe low-order family counts"
            ),
            "area_six_H_H_binary_class_formula": (
                "0 for n<=6; 6 at n=7; 15 at n=8; (3n^2-27n+48)/2 for n>=9"
            ),
            "area_six_binary_collision_class_formula": (
                "0 for n<=5; 3 at n=6; 11 at n=7; 21 at n=8; "
                "(3n^2-25n+44)/2 for n>=9"
            ),
            "area_six_all_collision_class_formula": "B6(n)+1_(n>=9)",
            "area_six_key_formula": "P6(n)-B6(n)-2*1_(n>=9)",
            "area_six_collision_fiber_sizes": [2, 3],
            "area_six_nonbinary_classes_for_each_n_at_least_nine": 1,
            "area_six_four_or_larger_fibers": 0,
            "area_six_all_binary_collisions_classified": True,
            "area_seven_classified": False,
            "global_key_injective_claimed": False,
            "global_collision_classification_claimed": False,
            "area_six_collision_is_partner_nonexistence_proof": False,
            "other_area_six_paths_are_partner_existence_proof": False,
            "partner_constructed": False, "partner_excluded": False,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "all_paths_checked_per_order_sum": 66196,
            "finite_area_six_records": 883,
            "finite_area_six_binary_collision_classes": 66,
            "finite_area_six_collision_classes": 67,
            "finite_area_six_nonbinary_classes": 1,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_area_six_records": 19456,
            "closed_form_binary_collision_classes": 473,
            "closed_form_collision_classes": 478,
            "closed_form_nonbinary_classes": 5,
            "binary_collision_replay_orders": list(BINARY_REPLAY_ORDERS),
            "closed_form_binary_collision_member_records": 946,
            "high_order_replay_orders": list(HIGH_ORDER_REPLAY_ORDERS),
            "high_order_explicit_representatives": 72,
            "high_order_representative_binary_classes": 20,
            "high_order_representative_nonbinary_classes": 2,
            "high_order_full_fibers_enumerated": False,
            "saved_target_coefficients_used": False, "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_proof": (
                "The D/S successor equations, the H gap-lemma case split, terminal-run "
                "absorption, and direct comparison of the five H parameter types prove the "
                "classification and count formulas at every order.  Round 195 supplies the "
                "fixed unique triple and H--T list.  No finite enumeration is a premise."
            ),
            "finite_census": (
                "Orders one through nine enumerate 66196 paths and 883 area-six paths.  "
                "Binary class counts by order are 0,0,0,0,0,3,11,21,31; adding the unique "
                "order-nine triple gives total collision counts 0,0,0,0,0,3,11,21,32.  "
                "These are finite facts."
            ),
            "closed_form_and_high_order_replay": (
                "The 19456 closed-form records replay 473 binary classes and five triples.  "
                "All 473 binary pairs are also stored with 946 member records.  Orders 50 "
                "and 1000 use 36 representatives each and evaluate only arithmetic count "
                "formulas; neither the quadratic binary list nor the full fiber is built."
            ),
            "scope_boundary": (
                "This completes area six only.  It does not classify area seven, prove global "
                "injectivity or global collision classification, or change the exact meaning "
                "of completeness: area six is noninjective from order six and has a triple "
                "from order nine."
            ),
            "partner_meaning": (
                "The exact collision list describes information loss in this one key.  It "
                "neither excludes every natural area partner nor constructs one, and unique "
                "decoding elsewhere does not prove preservation of the saved target."
            ),
            "original_problem": (
                "No natural area partner, actual individual second exponent, arbitrary-order "
                "saved target, or complete target decomposition is obtained.  The original "
                "problem remains unsolved."
            ),
        },
    }

if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
