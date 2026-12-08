"""Read-only standard-library replay of the Round 202 formal witness.

No project module or repository file is imported or read. Ballot words, area,
tableau descents, strict diagrams, inverse words, three-heavy and loss-three
cores, both residual confluences, all seven constructed output families, the
complete order-thirteen area-ten census, and every JSON field are rebuilt here.
Normal and optimized bytes coincide. Finite saturation remains separate from
arbitrary-order constructed lower bounds.
"""
from __future__ import annotations

import collections
import functools
import itertools
import json
import math
import sys

CONFLUENCE_REPLAY_ORDERS = tuple(range(13, 21))
CONFLUENCE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(10, 21))
HIGH_ORDER_CASES = (
    (50, (10, 11, 12, 13, 25)),
    (1000, (10, 11, 12, 13, 25, 100)),
)
EXPECTED_CONFLUENCE_REPLAY_COUNT = 54
EXPECTED_MIXED_CELL_COUNT = 20
EXPECTED_ORDER_THIRTEEN_PATH_COUNT = 10400600
EXPECTED_AREA_TEN_PATH_COUNT = 24147
EXPECTED_AREA_TEN_KEY_COUNT = 19892
EXPECTED_AREA_TEN_HISTOGRAM = ((1, 16390), (2, 2906), (3, 474),
                               (4, 90), (5, 29), (6, 3))
FAMILY_NAMES = (
    "binary", "ternary", "quadruple", "quintuple", "two_heavy_sextuple",
    "three_heavy_sextuple", "terminal_compression_sextuple",
)
FAMILY_WEIGHTS = (1, 2, 3, 4, 5, 5, 5)
RESIDUAL_FAMILIES = ("three_heavy", "terminal_compression")


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order_at_least(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def shifted_ballot_words(n: int) -> list[str]:
    """Independently generate every ballot word by N-first recursive prefix extension."""
    validate_order_at_least(n)
    result = []
    def visit(x: int, y: int, prefix: str) -> None:
        if len(prefix) == 2 * n:
            result.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")
    visit(0, 0, "")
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
    validate_order_at_least(n)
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
    validate_order_at_least(n)
    return tuple(range(2 * n - 1, 0, -2))


def validate_support(n: int, support: tuple[int, ...]) -> tuple[int, ...]:
    validate_order_at_least(n)
    require(type(support) is tuple and support and
            list(support) == sorted(set(support)) and
            all(type(row) is int and 0 <= row < n for row in support),
            (n, support))
    return support


def maximal_runs(rows: tuple[int, ...]) -> list[tuple[int, int]]:
    rows = tuple(rows)
    require(rows and list(rows) == sorted(set(rows)) and
            all(type(row) is int and row >= 0 for row in rows), rows)
    result: list[tuple[int, int]] = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result


def run_successors(n: int, support: tuple[int, ...]) -> set[int]:
    """Rows immediately after nonterminal maximal runs of the support."""
    support = validate_support(n, support)
    result = set()
    for start, length in maximal_runs(support):
        end = start + length - 1
        if end < n - 1:
            result.add(end + 1)
    return result


def corner_word(n: int, support: tuple[int, ...]) -> str:
    """The one-corner loss word, uniformly written by maximal runs."""
    support = validate_support(n, support)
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
            word[position:position + 2] == "EN",
            (heavy_row, word, position, word[position:position + 2]))
    return word[:position] + "NE" + word[position + 2:]


def validate_decoration(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    support = validate_support(n, support)
    require(type(heavy_rows) is tuple and
            list(heavy_rows) == sorted(set(heavy_rows)) and
            set(heavy_rows) <= set(support), (n, support, heavy_rows))
    return support, heavy_rows


def decoration_losses(
        support: tuple[int, ...], heavy_rows: tuple[int, ...]) -> dict[int, int]:
    losses = {row: 1 for row in support}
    for row in heavy_rows:
        losses[row] += 1
    return losses


def decorated_partition(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]
) -> tuple[int, ...]:
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    losses = decoration_losses(support, heavy_rows)
    partition = list(staircase(n))
    for row, loss in losses.items():
        partition[row] -= loss
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition), (n, support, heavy_rows, partition))
    require(all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)),
            (n, support, heavy_rows, partition))
    area = len(support) + len(heavy_rows)
    require(sum(partition) == n * n - area, (n, support, heavy_rows, partition))
    return tuple(partition)


def decorated_word(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]) -> str:
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    decorated_partition(n, support, heavy_rows)
    word = corner_word(n, support)
    for row in heavy_rows:
        word = replace_en_with_ne(word, row)
    return word


def decorated_components(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]
) -> tuple[set[int], set[int]]:
    """Odd-zero rows Z and even descent positions E of a decoration."""
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    decorated_partition(n, support, heavy_rows)
    heavy = set(heavy_rows)
    zero = (set(support) - {row + 1 for row in heavy}) | run_successors(n, support)
    even = {2 * row + 2 for row in support
            if row < n - 1 and row not in heavy and row - 1 not in heavy}
    return zero, even


def signature_from_components(n: int, zero: set[int], even: set[int]) -> list[int]:
    validate_order_at_least(n)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return sorted(odd | set(even))


def decorated_signature(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]) -> list[int]:
    zero, even = decorated_components(n, support, heavy_rows)
    return signature_from_components(n, zero, even)


def binary_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    validate_order_at_least(n, 5)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    return [choice for choice in itertools.combinations(range(max(0, n - 6)), added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def binary_bound(n: int, area: int) -> int:
    validate_order_at_least(n)
    require(type(area) is int and area >= 4, (n, area))
    if n < 2 * area - 3:
        return 0
    return math.comb(n - area - 1, area - 4)


def binary_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {n - 5, n - 4, n - 2})
    even = {2 * row + 2 for row in padding_rows} | {2 * n - 8}
    return zero, even


def ternary_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    validate_order_at_least(n, 9)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    return [choice for choice in itertools.combinations(range(max(0, n - 10)), added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def ternary_bound(n: int, area: int) -> int:
    validate_order_at_least(n)
    require(type(area) is int and area >= 6, (n, area))
    if n < 2 * area - 3:
        return 0
    return math.comb(n - area - 3, area - 6)


def ternary_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    validate_order_at_least(n, 9)
    padding = set(padding_rows)
    zero = (padding | {row + 1 for row in padding} |
            {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2})
    even = ({2 * row + 2 for row in padding} |
            {2 * n - 16, 2 * n - 10, 2 * n - 4})
    return zero, even


def quadruple_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    validate_order_at_least(n, 10)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    return [choice for choice in itertools.combinations(range(max(0, n - 11)), added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def quadruple_bound(n: int, area: int) -> int:
    validate_order_at_least(n)
    require(type(area) is int and area >= 8, (n, area))
    if n < 2 * area - 6:
        return 0
    return math.comb(n - area - 2, area - 8)


def quadruple_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    validate_order_at_least(n, 10)
    k = n - 10
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8})
    even = {2 * row + 2 for row in padding_rows} | {2 * k + 2, 2 * k + 12}
    return zero, even


def quintuple_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    validate_order_at_least(n, 11)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    return [choice for choice in itertools.combinations(range(max(0, n - 12)), added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def quintuple_bound(n: int, area: int) -> int:
    validate_order_at_least(n)
    require(type(area) is int and area >= 9, (n, area))
    if n < 2 * area - 7:
        return 0
    return math.comb(n - area - 2, area - 9)


def quintuple_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    validate_order_at_least(n, 11)
    k = n - 11
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8, k + 9})
    even = ({2 * row + 2 for row in padding_rows} |
            {2 * k + 2, 2 * k + 12, 2 * k + 18})
    return zero, even




def two_heavy_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    k = n - 13
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + 1, k + 2, k + 4, k + 5, k + 7, k + 8, k + 10, k + 11})
    even = ({2 * row + 2 for row in padding_rows} |
            {2 * k + 4, 2 * k + 10, 2 * k + 16, 2 * k + 22})
    return zero, even


def two_heavy_output_core() -> dict:
    words = []
    for x, y in itertools.combinations((2, 5, 8, 11), 2):
        support = tuple(sorted((1, 4, 7, 10, x, x + 1, y, y + 1)))
        word = decorated_word(13, support, (x, y))
        require(path_record(word)["area"] == 10, (x, y, word))
        words.append(word)
    zero, even = two_heavy_components(13, ())
    signature = signature_from_components(13, zero, even)
    require(all(path_record(word)["descent_positions"] == signature for word in words),
            words)
    return {
        "merged_area": 10,
        "merged_constructed_key": {
            "descent_positions": signature, "words": sorted(words),
            "common_odd_zero_rows": sorted(zero),
            "common_even_descent_positions": sorted(even),
            "constructed_family_size": 6,
        },
    }

SIMPLE_NEAR_TRIPLES = ((3, 5, 9), (3, 7, 9), (3, 7, 11))
SIMPLE_FAR_TRIPLES = ((5, 7, 9), (5, 7, 11), (5, 9, 11))
COMPLEX_NEAR_LOSSES = (
    ((2, 1), (3, 2), (4, 1), (5, 1), (8, 2), (9, 1), (10, 1), (12, 1)),
    ((2, 1), (3, 2), (4, 1), (5, 1), (6, 2), (7, 1), (10, 1), (12, 1)),
)
COMPLEX_FAR_LOSSES = (
    ((2, 1), (5, 1), (8, 2), (9, 1), (10, 1), (11, 3), (12, 1)),
    ((2, 1), (5, 1), (8, 2), (9, 3), (10, 2), (11, 1)),
    ((2, 1), (5, 1), (6, 2), (7, 1), (10, 1), (11, 3), (12, 1)),
    ((2, 1), (5, 1), (6, 2), (7, 1), (8, 2), (9, 1), (10, 1), (12, 1)),
)


def simple_losses(triple: tuple[int, int, int]) -> tuple[tuple[int, int], ...]:
    require(triple in SIMPLE_NEAR_TRIPLES + SIMPLE_FAR_TRIPLES, triple)
    losses = {2: 1}
    for row in triple:
        losses[row] = 2
        losses[row + 1] = 1
    require(sum(losses.values()) == 10, (triple, losses))
    return tuple(sorted(losses.items()))


def member_specs(family: str) -> tuple[tuple[str, str, tuple[tuple[int, int], ...]], ...]:
    """Return (seed group, member code, base strict losses) for one six-member core."""
    require(family in RESIDUAL_FAMILIES, family)
    if family == "three_heavy":
        return tuple(
            (group, "triple_" + "_".join(map(str, triple)), simple_losses(triple))
            for group, triples in (("near", SIMPLE_NEAR_TRIPLES),
                                   ("far", SIMPLE_FAR_TRIPLES))
            for triple in triples
        )
    return tuple(
        (group, f"loss_core_{index}", losses)
        for group, rows in (("near", COMPLEX_NEAR_LOSSES),
                            ("far", COMPLEX_FAR_LOSSES))
        for index, losses in enumerate(rows)
    )


def validate_order(n: int) -> None:
    validate_order_at_least(n, 13)


def validate_padding(n: int, padding_rows: tuple[int, ...]) -> None:
    validate_order(n)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 15 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))


def confluence_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-15}; identical to the Round-201 padding."""
    validate_order(n)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    return [choice for choice in itertools.combinations(range(max(0, n - 14)), added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def residual_bound(n: int, area: int) -> int:
    """The number of padding keys in each of the two new sextuple families."""
    validate_order_at_least(n, 1)
    require(type(area) is int and area >= 10, (n, area))
    if n < 2 * area - 7:
        return 0
    return math.comb(n - area - 3, area - 10)


def canonical_padding_rows(area: int) -> tuple[int, ...]:
    require(type(area) is int and area >= 10, area)
    return tuple(range(0, 2 * (area - 10), 2))


def seed_losses(losses: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    """Delete the common ordinary row 2; every merged core has exactly loss one there."""
    require(dict(losses).get(2) == 1, losses)
    result = tuple((row, loss) for row, loss in losses if row != 2)
    require(sum(dict(losses).values()) == 10 and sum(dict(result).values()) == 9,
            (losses, result))
    return result


def strict_partition_from_losses(
        n: int, losses: tuple[tuple[int, int], ...], padding_rows: tuple[int, ...]
) -> tuple[int, ...]:
    """Shift the order-thirteen core by k=n-13 and subtract isolated padding losses."""
    validate_order(n)
    validate_padding(n, padding_rows)
    require(type(losses) is tuple and losses and
            list(losses) == sorted(losses) and
            all(type(row) is int and type(loss) is int and
                0 <= row <= 12 and 1 <= loss <= 3 for row, loss in losses),
            losses)
    k = n - 13
    partition = list(staircase(n))
    for row, loss in losses:
        partition[k + row] -= loss
    for row in padding_rows:
        partition[row] -= 1
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition) and
            all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)),
            (n, losses, padding_rows, partition))
    require(sum(partition) == n * n - sum(dict(losses).values()) - len(padding_rows),
            (n, losses, padding_rows))
    return tuple(partition)


@functools.lru_cache(maxsize=None)
def base_core_word(
        losses: tuple[tuple[int, int], ...]) -> str:
    """Certify each base word once by the strict-partition inverse at order thirteen."""
    partition = strict_partition_from_losses(13, losses, ())
    return path_from_partition(13, partition)


def suspended_padded_word(
        n: int, losses: tuple[tuple[int, int], ...], padding_rows: tuple[int, ...]
) -> str:
    """Use NE-suspension and disjoint NENE->NNEE prefix padding, without large diagrams."""
    validate_order(n)
    validate_padding(n, padding_rows)
    k = n - 13
    word = "NE" * k + base_core_word(losses)
    for row in padding_rows:
        position = 2 * row
        require(word[position:position + 4] == "NENE",
                (n, losses, padding_rows, row, word))
        word = word[:position] + "NNEE" + word[position + 4:]
    require(len(word) == 2 * n, (n, losses, padding_rows))
    return word


def actual_components(n: int, signature: list[int]) -> tuple[set[int], set[int]]:
    validate_order(n)
    even = {position for position in signature if position % 2 == 0}
    zero = {row for row in range(n) if 2 * row + 1 not in signature}
    require(signature_from_components(n, zero, even) == signature,
            (n, signature, zero, even))
    return zero, even


def loss_record(
        n: int, losses: tuple[tuple[int, int], ...], padding_rows: tuple[int, ...],
        check_strict_inverse: bool, include_partition: bool) -> dict:
    partition = strict_partition_from_losses(n, losses, padding_rows)
    word = suspended_padded_word(n, losses, padding_rows)
    actual = path_record(word)
    expected_area = sum(dict(losses).values()) + len(padding_rows)
    require(actual["area"] == expected_area, (n, losses, padding_rows, actual))
    if check_strict_inverse:
        require(path_from_partition(n, partition) == word and
                root_filter_partition(n, word) == partition,
                (n, losses, padding_rows, partition, word))
    zero, even = actual_components(n, actual["descent_positions"])
    result = {
        "order": n, "base_losses": [list(row) for row in losses],
        "shifted_losses": [[n - 13 + row, loss] for row, loss in losses],
        "padding_rows": list(padding_rows), "area": expected_area, "word": word,
        "descent_positions": actual["descent_positions"],
        "odd_zero_rows": sorted(zero), "even_descent_positions": sorted(even),
        "maximum_loss": max(dict(losses).values()),
        "strict_vector_validated": True,
        "strict_inverse_checked": check_strict_inverse,
        "word_construction": "NE-suspension plus disjoint prefix NENE-to-NNEE padding",
    }
    if include_partition:
        result["strict_partition"] = list(partition)
    else:
        result["strict_partition_length"] = len(partition)
        result["strict_partition_size"] = sum(partition)
    return result


def expected_components(
        family: str, n: int, padding_rows: tuple[int, ...], key_code: str
) -> tuple[set[int], set[int]]:
    """The proved near-seed, far-seed, or merged signature components."""
    require(family in RESIDUAL_FAMILIES and
            key_code in ("near_seed", "far_seed", "merged"),
            (family, key_code))
    validate_padding(n, padding_rows)
    k = n - 13
    zero = set(padding_rows) | {row + 1 for row in padding_rows}
    even = {2 * row + 2 for row in padding_rows}
    if family == "three_heavy":
        if key_code == "near_seed":
            zero |= {k + 3, k + 5, k + 7, k + 9, k + 11}
        elif key_code == "far_seed":
            zero |= {k + 5, k + 7, k + 9, k + 11}
        else:
            zero |= {k + 2, k + 3, k + 5, k + 7, k + 9, k + 11}
            even.add(2 * k + 6)
    else:
        if key_code == "near_seed":
            zero |= {k + 3, k + 5, k + 6, k + 8, k + 10, k + 11, k + 12}
        elif key_code == "far_seed":
            zero |= {k + 5, k + 6, k + 8, k + 10, k + 11, k + 12}
        else:
            zero |= {k + 2, k + 3, k + 5, k + 6, k + 8, k + 10, k + 11, k + 12}
            even.add(2 * k + 6)
        if key_code != "merged":
            even |= {2 * k + 12, 2 * k + 22}
        else:
            even |= {2 * k + 12, 2 * k + 22}
    return zero, even


def core_record(
        family: str, n: int, padding_rows: tuple[int, ...],
        check_strict_inverse: bool = True, include_partition: bool = True) -> dict:
    """Replay one new two-seed, six-member noninert confluence."""
    require(family in RESIDUAL_FAMILIES, family)
    validate_padding(n, padding_rows)
    k = n - 13
    seed_members = []
    merged_members = []
    for group, member_code, merged_losses in member_specs(family):
        initial_losses = seed_losses(merged_losses)
        seed = loss_record(n, initial_losses, padding_rows,
                           check_strict_inverse, include_partition)
        merged = loss_record(n, merged_losses, padding_rows,
                             check_strict_inverse, include_partition)
        seed_zero, seed_even = expected_components(
            family, n, padding_rows, group + "_seed")
        merged_zero, merged_even = expected_components(family, n, padding_rows, "merged")
        for record, zero, even, area in (
                (seed, seed_zero, seed_even, 9 + len(padding_rows)),
                (merged, merged_zero, merged_even, 10 + len(padding_rows))):
            require(record["area"] == area and
                    set(record["odd_zero_rows"]) == zero and
                    set(record["even_descent_positions"]) == even and
                    record["descent_positions"] ==
                    signature_from_components(n, zero, even),
                    (family, n, padding_rows, member_code, record, zero, even))
        require(set(merged["even_descent_positions"]) -
                set(seed["even_descent_positions"]) == {2 * k + 6} and
                not set(seed["even_descent_positions"]) -
                set(merged["even_descent_positions"]),
                (family, n, padding_rows, member_code, "even gate"))
        expected_zero_increment = {k + 2} if group == "near" else {k + 2, k + 3}
        require(set(merged["odd_zero_rows"]) -
                set(seed["odd_zero_rows"]) == expected_zero_increment and
                not set(seed["odd_zero_rows"]) -
                set(merged["odd_zero_rows"]),
                (family, n, padding_rows, member_code, "odd zero increment"))
        for record in (seed, merged):
            record["family"] = family
            record["seed_key_code"] = group + "_seed"
            record["member_code"] = member_code
        merged["odd_zero_rows_added_by_merge"] = sorted(expected_zero_increment)
        merged["even_descents_added_by_merge"] = [2 * k + 6]
        seed_members.append(seed)
        merged_members.append(merged)

    expected_sizes = (3, 3) if family == "three_heavy" else (2, 4)
    seed_groups = []
    for group, expected_size in zip(("near", "far"), expected_sizes):
        members = [row for row in seed_members if row["seed_key_code"] == group + "_seed"]
        zero, even = expected_components(family, n, padding_rows, group + "_seed")
        signature = signature_from_components(n, zero, even)
        require(len(members) == expected_size and
                len({row["word"] for row in members}) == expected_size and
                all(row["descent_positions"] == signature for row in members),
                (family, n, padding_rows, group, members))
        seed_groups.append({
            "seed_key_code": group + "_seed", "descent_positions": signature,
            "words": sorted(row["word"] for row in members),
            "common_odd_zero_rows": sorted(zero),
            "common_even_descent_positions": sorted(even),
            "constructed_family_size": expected_size,
            "actual_global_fiber_size_claimed": False,
        })
    merged_zero, merged_even = expected_components(family, n, padding_rows, "merged")
    merged_signature = signature_from_components(n, merged_zero, merged_even)
    require(len({row["word"] for row in seed_members}) == 6 and
            len({row["word"] for row in merged_members}) == 6 and
            len({tuple(row["descent_positions"]) for row in seed_members}) == 2 and
            len({tuple(row["descent_positions"]) for row in merged_members}) == 1 and
            all(row["descent_positions"] == merged_signature for row in merged_members),
            (family, n, padding_rows))
    require(seed_groups[0]["descent_positions"] != seed_groups[1]["descent_positions"] and
            seed_groups[0]["common_even_descent_positions"] ==
            seed_groups[1]["common_even_descent_positions"] and
            k + 3 in seed_groups[0]["common_odd_zero_rows"] and
            k + 3 not in seed_groups[1]["common_odd_zero_rows"],
            (family, n, padding_rows, seed_groups))
    return {
        "family": family, "order": n, "seed_area": 9 + len(padding_rows),
        "merged_area": 10 + len(padding_rows),
        "added_corner_count": len(padding_rows), "padding_rows": list(padding_rows),
        "shift_k": k, "shared_noninert_row": k + 2,
        "near_seed_distance_from_shared_row_to_support": 1,
        "far_seed_distance_from_shared_row_to_support": 3,
        "is_round197_common_inert_propagation": False,
        "seed_members": seed_members, "merged_members": merged_members,
        "seed_constructed_keys": seed_groups,
        "merged_constructed_key": {
            "descent_positions": merged_signature,
            "words": sorted(row["word"] for row in merged_members),
            "common_odd_zero_rows": sorted(merged_zero),
            "common_even_descent_positions": sorted(merged_even),
            "constructed_family_size": 6,
            "proved_actual_global_fiber_size_at_least": 6,
            "actual_global_fiber_size_claimed": False,
        },
        "near_seed_constructed_size": expected_sizes[0],
        "far_seed_constructed_size": expected_sizes[1],
        "constructed_seed_path_count": 6, "constructed_seed_key_count": 2,
        "constructed_merged_path_count": 6, "constructed_merged_key_count": 1,
        "constructed_seed_deficit": 4, "constructed_merged_deficit": 5,
        "confluence_deficit_gain": 1,
        "seed_keys_pass_common_row_even_gate": True,
        "contains_genuine_loss_three_member": any(
            row["maximum_loss"] == 3 for row in merged_members),
        "general_fiber_claimed_exactly_sextuple": False,
    }


def dual_confluence_record(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    validate_padding(n, padding_rows)
    cores = {family: core_record(family, n, padding_rows,
                                 check_strict_inverse, include_partition)
             for family in RESIDUAL_FAMILIES}
    simple_even = set(cores["three_heavy"]["merged_constructed_key"]
                      ["common_even_descent_positions"])
    complex_even = set(cores["terminal_compression"]["merged_constructed_key"]
                       ["common_even_descent_positions"])
    require(len(simple_even) == len(padding_rows) + 1 and
            len(complex_even) == len(padding_rows) + 3 and
            simple_even != complex_even,
            (n, padding_rows, simple_even, complex_even))
    return {
        "order": n, "seed_area": 9 + len(padding_rows),
        "merged_area": 10 + len(padding_rows),
        "added_corner_count": len(padding_rows), "padding_rows": list(padding_rows),
        "shift_k": n - 13, "shared_noninert_row": n - 11,
        "three_heavy": cores["three_heavy"],
        "terminal_compression": cores["terminal_compression"],
        "new_output_key_count": 2,
        "new_output_weighted_deficit_lower_bound": 10,
        "different_even_descent_cardinalities": True,
    }


def confluence_replays() -> list[dict]:
    records = []
    for n in CONFLUENCE_REPLAY_ORDERS:
        for added in range(CONFLUENCE_REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in confluence_padding_choices(n, added):
                records.append(dual_confluence_record(n, choice, True, True))
    require(len(records) == EXPECTED_CONFLUENCE_REPLAY_COUNT, len(records))
    cells = {(row["order"], row["merged_area"]) for row in records}
    require(len(cells) == EXPECTED_MIXED_CELL_COUNT, len(cells))
    for n, area in cells:
        cell = [row for row in records if (row["order"], row["merged_area"]) == (n, area)]
        require(len(cell) == residual_bound(n, area), (n, area, len(cell)))
        for family in RESIDUAL_FAMILIES:
            even_sets = {tuple(row[family]["merged_constructed_key"]
                               ["common_even_descent_positions"]) for row in cell}
            full_keys = {tuple(row[family]["merged_constructed_key"]["descent_positions"])
                         for row in cell}
            require(len(even_sets) == len(full_keys) == len(cell),
                    (n, area, family, len(even_sets), len(full_keys), len(cell)))
    return records


def minimal_area_replays() -> list[dict]:
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 7
        record = dual_confluence_record(n, canonical_padding_rows(area), True, True)
        require(record["padding_rows"] == list(canonical_padding_rows(area)) and
                len(confluence_padding_choices(n, area - 10)) == 1 and
                residual_bound(n, area) == 1, (n, area))
        record["minimal_order_for_this_general_construction"] = True
        result.append(record)
    return result


def high_order_replays() -> list[dict]:
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = dual_confluence_record(n, canonical_padding_rows(area), False, False)
            record["arithmetic_residual_bound_per_family"] = residual_bound(n, area)
            record["full_area_fiber_enumerated"] = False
            record["strict_partition_inverse_replayed"] = False
            result.append(record)
    return result


def seven_family_cell_separation(records: list[dict]) -> list[dict]:
    """Replay all seven output families in every saved area cell."""
    cells: dict[tuple[int, int], list[dict]] = {}
    for record in records:
        cells.setdefault((record["order"], record["merged_area"]), []).append(record)
    rows = []
    totals = [0] * 7
    for (n, area), cell in sorted(cells.items()):
        component_sets: dict[str, list[tuple[set[int], set[int]]]] = {
            name: [] for name in FAMILY_NAMES}
        for choice in binary_padding_choices(n, area - 4):
            component_sets["binary"].append(binary_components(n, choice))
        for choice in ternary_padding_choices(n, area - 6):
            component_sets["ternary"].append(ternary_components(n, choice))
        for choice in quadruple_padding_choices(n, area - 8):
            component_sets["quadruple"].append(quadruple_components(n, choice))
        for choice in quintuple_padding_choices(n, area - 9):
            component_sets["quintuple"].append(quintuple_components(n, choice))
        for choice in confluence_padding_choices(n, area - 10):
            component_sets["two_heavy_sextuple"].append(
                two_heavy_components(n, choice))
        for choice in confluence_padding_choices(n, area - 10):
            component_sets["three_heavy_sextuple"].append(
                expected_components("three_heavy", n, choice, "merged"))
            component_sets["terminal_compression_sextuple"].append(
                expected_components("terminal_compression", n, choice, "merged"))

        expected_counts = (
            binary_bound(n, area), ternary_bound(n, area),
            quadruple_bound(n, area), quintuple_bound(n, area),
            residual_bound(n, area), residual_bound(n, area), residual_bound(n, area),
        )
        even_key_sets = []
        full_key_sets = []
        for index, name in enumerate(FAMILY_NAMES):
            components = component_sets[name]
            even_keys = {tuple(sorted(even)) for _zero, even in components}
            full_keys = {tuple(signature_from_components(n, zero, even))
                         for zero, even in components}
            require(len(components) == len(even_keys) == len(full_keys) ==
                    expected_counts[index],
                    (n, area, name, len(components), len(even_keys), len(full_keys),
                     expected_counts[index]))
            even_key_sets.append(even_keys)
            full_key_sets.append(full_keys)
            totals[index] += len(full_keys)
        for left, right in itertools.combinations(range(7), 2):
            require(even_key_sets[left].isdisjoint(even_key_sets[right]) and
                    full_key_sets[left].isdisjoint(full_key_sets[right]),
                    (n, area, FAMILY_NAMES[left], FAMILY_NAMES[right],
                     "constructed even or full key overlap"))
        for index in (0, 1):
            require(all(len(even) == area - 3 for even in even_key_sets[index]),
                    (n, area, FAMILY_NAMES[index]))
        for index in (2, 3, 4):
            require(all(len(even) == area - 6 for even in even_key_sets[index]),
                    (n, area, FAMILY_NAMES[index]))
        require(all(len(even) == area - 9 for even in even_key_sets[5]) and
                all(len(even) == area - 7 for even in even_key_sets[6]),
                (n, area, "new even cardinalities"))
        require(all(max(even) == 2 * n - 20 for even in even_key_sets[5]) and
                all(max(even) == 2 * n - 4 and
                    {2 * n - 20, 2 * n - 14, 2 * n - 4} <= set(even)
                    for even in even_key_sets[6]),
                (n, area, "new core even markers"))
        counts = {name: len(full_key_sets[index])
                  for index, name in enumerate(FAMILY_NAMES)}
        row = {
            "order": n, "area": area,
            **{f"{name}_constructed_key_count": counts[name] for name in FAMILY_NAMES},
            "binary_even_descent_count": area - 3,
            "ternary_even_descent_count": area - 3,
            "quadruple_even_descent_count": area - 6,
            "quintuple_even_descent_count": area - 6,
            "two_heavy_sextuple_even_descent_count": area - 6,
            "three_heavy_sextuple_even_descent_count": area - 9,
            "terminal_compression_sextuple_even_descent_count": area - 7,
            "three_heavy_core_even_descents": [2 * n - 20],
            "terminal_compression_core_even_descents":
                [2 * n - 20, 2 * n - 14, 2 * n - 4],
            "all_seven_constructed_even_sets_pairwise_disjoint": True,
            "all_seven_constructed_key_sets_pairwise_disjoint": True,
            "at_least_sextuple_constructed_key_lower_bound_in_cell":
                counts["two_heavy_sextuple"] + counts["three_heavy_sextuple"] +
                counts["terminal_compression_sextuple"],
            "collision_key_lower_bound_in_cell": sum(counts.values()),
            "cardinality_weighted_deficit_lower_bound_in_cell": sum(
                weight * counts[name] for weight, name in zip(FAMILY_WEIGHTS, FAMILY_NAMES)),
            "actual_full_fibers_enumerated": False,
        }
        rows.append(row)
    require(len(rows) == EXPECTED_MIXED_CELL_COUNT, len(rows))
    return rows


def census_targets() -> tuple[dict, list[str]]:
    """Build four new seed targets and all three area-ten sextuple targets."""
    old = two_heavy_output_core()
    dual = dual_confluence_record(13, (), False, False)
    targets = {}
    order = []
    for family in RESIDUAL_FAMILIES:
        core = dual[family]
        for group in core["seed_constructed_keys"]:
            code = family + "_" + group["seed_key_code"]
            key = (core["seed_area"], tuple(group["descent_positions"]))
            targets[key] = {
                "fiber_code": code, "area": core["seed_area"],
                "descent_positions": list(key[1]),
                "constructed_family_size": group["constructed_family_size"],
                "constructed_words": list(group["words"]),
            }
            order.append(code)
    output_targets = [("two_heavy", old)]
    output_targets.extend((family, dual[family]) for family in RESIDUAL_FAMILIES)
    for family, core in output_targets:
        merged = core["merged_constructed_key"]
        code = family + "_sextuple"
        key = (core["merged_area"], tuple(merged["descent_positions"]))
        targets[key] = {
            "fiber_code": code, "area": core["merged_area"],
            "descent_positions": list(key[1]), "constructed_family_size": 6,
            "constructed_words": list(merged["words"]),
        }
        order.append(code)
    require(len(targets) == len(order) == 7, (len(targets), len(order)))
    by_code = {value["fiber_code"]: key for key, value in targets.items()}
    return {"targets": targets, "by_code": by_code}, order


def exact_order_thirteen_census() -> dict:
    """Enumerate every path; count every area-ten key but save only seven target fibers."""
    target_data, order = census_targets()
    targets = target_data["targets"]
    by_code = target_data["by_code"]
    actual_words = {key: [] for key in targets}
    area_ten_counts = collections.Counter()
    words = shifted_ballot_words(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        area = independent_area(word)
        if area not in (9, 10):
            continue
        signature = tuple(path_record(word)["descent_positions"])
        key = (area, signature)
        if area == 10:
            area_ten_counts[signature] += 1
        if key in targets:
            actual_words[key].append(word)
    histogram = tuple(sorted(collections.Counter(area_ten_counts.values()).items()))
    require(sum(area_ten_counts.values()) == EXPECTED_AREA_TEN_PATH_COUNT and
            len(area_ten_counts) == EXPECTED_AREA_TEN_KEY_COUNT and
            histogram == EXPECTED_AREA_TEN_HISTOGRAM,
            (sum(area_ten_counts.values()), len(area_ten_counts), histogram))
    expected_six_codes = ["two_heavy_sextuple", "three_heavy_sextuple",
                          "terminal_compression_sextuple"]
    expected_six_keys = {by_code[code][1] for code in expected_six_codes}
    actual_six_keys = {signature for signature, count in area_ten_counts.items()
                       if count == 6}
    require(actual_six_keys == expected_six_keys and max(area_ten_counts.values()) == 6,
            (len(actual_six_keys), len(expected_six_keys)))
    fibers = []
    for code in order:
        key = by_code[code]
        target = targets[key]
        actual = sorted(actual_words[key])
        constructed = sorted(target["constructed_words"])
        require(actual == constructed and len(actual) == target["constructed_family_size"],
                (code, key, target, actual, constructed))
        fibers.append({
            **target, "actual_global_fiber_size": len(actual), "actual_words": actual,
            "extra_actual_words": [], "missing_constructed_words": [],
            "constructed_family_saturated_here": True,
            "exact_for_order_thirteen_and_this_area_only": True,
        })
    return {
        "order": 13, "all_shifted_ballot_paths_at_order": len(words),
        "complete_path_enumeration_performed": True,
        "areas_scanned": [9, 10],
        "area_nine_only_four_new_seed_signatures_tracked": True,
        "area_ten_complete_key_cardinality_census_performed": True,
        "area_ten_path_count": sum(area_ten_counts.values()),
        "area_ten_different_key_count": len(area_ten_counts),
        "area_ten_key_deficit": sum(area_ten_counts.values()) - len(area_ten_counts),
        "area_ten_fiber_size_histogram": [
            {"fiber_size": size, "key_count": count} for size, count in histogram],
        "area_ten_maximum_actual_fiber_size": max(area_ten_counts.values()),
        "area_ten_six_member_actual_fiber_count": len(actual_six_keys),
        "target_fibers": fibers,
        "all_three_area_ten_sextuple_fibers_classified": True,
        "all_seven_target_fibers_saturated_at_order_thirteen": True,
        "area_nine_complete_classification_claimed": False,
        "general_arbitrary_order_saturation_claimed": False,
        "area_ten_arbitrary_order_classification_claimed": False,
        "general_seven_or_larger_fibers_excluded": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "strict_loss_model": (
            "Subtract positive losses from staircase rows. The six order-thirteen loss "
            "vectors in each new core are strict and positive. Loss three is allowed in "
            "the terminal-compression core, so this core is not forced into the old "
            "ordinary-support/two-heavy decoration model"
        ),
        "legality_suspension_and_padding": (
            "For n>=13 put k=n-13 and shift every core row by k. This is k-fold "
            "NE-suspension and preserves strictness, area and the shifted signature. "
            "Nonconsecutive F rows in {0,...,n-15} replace disjoint prefix blocks "
            "NENE by NNEE, equivalently subtract one isolated staircase loss. They add "
            "{r,r+1} to Z and {2r+2} to E. Low-order strict inverse replay certifies "
            "the same words; high-order replay uses only explicit words and arithmetic"
        ),
        "three_heavy_simplex": (
            "Near triples are (3,5,9),(3,7,9),(3,7,11), and far triples are "
            "(5,7,9),(5,7,11),(5,9,11), all shifted by k. For a triple A, the seed "
            "has loss two at each a in A and loss one at each a+1, with area nine. "
            "Adding ordinary row k+2 gives six area-ten paths"
        ),
        "three_heavy_signatures": (
            "Near and far seed E sets are both the padding E set. Their Z sets differ "
            "exactly by k+3. After adding k+2, Z=C(F) union "
            "{k+2,k+3,k+5,k+7,k+9,k+11} and E={2r+2:r in F} union {2k+6}"
        ),
        "three_heavy_confluence": (
            "The two ternary seed keys pass the common-row even gate and merge 3+3-to-6. "
            "The common row has distance one from near support and three from far "
            "support, so it is noninert; constructed deficit rises from four to five"
        ),
        "terminal_compression_confluence": (
            "The six explicit loss vectors saved in every replay split into a near "
            "binary seed key and a far quadruple seed key after deleting ordinary row "
            "k+2. Both have padding E union {2k+12,2k+22}; their Z sets differ by k+3. "
            "Adding k+2 gives one six-member key, hence a noninert 2+4-to-6 confluence"
        ),
        "terminal_compression_signatures": (
            "The merged Z is C(F) union {k+2,k+3,k+5,k+6,k+8,k+10,k+11,k+12}; "
            "the merged E is {2r+2:r in F} union {2k+6,2k+12,2k+22}"
        ),
        "genuine_loss_three": (
            "Some far members have loss three at base row nine or eleven. Their strict "
            "partitions and actual words are checked directly; no loss-three row is "
            "mislabeled as an ordinary or two-heavy decorated row"
        ),
        "residual_key_count_per_family": (
            "Each new family has v_a(n)=binomial(n-a-3,a-10) constructed keys for "
            "a>=10 and n>=2a-7, and zero outside that range. At n=2a-7 the unique "
            "padding is F={0,2,...,2(a-10)-2}"
        ),
        "different_paddings_give_different_keys": (
            "Padding even descents are at most 2n-28. The simple core contributes only "
            "2n-20; the terminal core contributes 2n-20,2n-14,2n-4. Thus E recovers F"
        ),
        "seven_family_even_separation": (
            "At fixed area a, binary and ternary keys have a-3 even descents; "
            "quadruple, quintuple and two-heavy sextuple keys have a-6; the new "
            "three-heavy and terminal-compression keys have a-9 and a-7 respectively. "
            "The three new sextuple cardinalities are pairwise distinct. Older equal-"
            "cardinality cases retain their maximum and 2n-20 marker separation"
        ),
        "at_least_sextuple_key_lower_bound": "c_a^{(6+)}(n)>=3v_a(n)",
        "collision_key_lower_bound": (
            "c_a(n)>=b_a(n)+t_a(n)+q_a(n)+u_a(n)+3v_a(n)"
        ),
        "cardinality_weighted_key_deficit": (
            "P_a(n)-K_a(n)>=b_a(n)+2t_a(n)+3q_a(n)+4u_a(n)+15v_a(n), because "
            "three pairwise disjoint families each contribute at least five per key"
        ),
        "finite_exact_census": (
            "All 10400600 order-thirteen paths are enumerated. Area ten has 24147 "
            "paths, 19892 keys, histogram 1:16390,2:2906,3:474,4:90,5:29,6:3, and no "
            "larger fiber. The three six-member fibers are exactly the two-heavy, "
            "three-heavy and terminal-compression constructed fibers. The four new "
            "seed fibers also saturate at sizes 3,3,2,4"
        ),
        "general_fibers_claimed_exactly_sextuple": False,
        "general_seven_or_larger_actual_fibers_excluded": False,
        "area_nine_or_ten_arbitrary_order_classification_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 202, "section": 208, "date": "2026-12-08",
        "title": "Residual sextuple cores: three-heavy simplex and terminal compression",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "a three-heavy six-triple simplex, strict loss-three terminal compression, "
            "3+3 and 2+4 noninert confluences, NE-suspension, prefix nonconsecutive "
            "padding, seven-family even separation, and a complete area-ten census"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "packaging_deferred_until_after_round_205": True,
    }


def build_analysis() -> dict:
    replays = confluence_replays()
    minimal = minimal_area_replays()
    high = high_order_replays()
    mixed = seven_family_cell_separation(replays)
    census = exact_order_thirteen_census()
    saved = len(replays) + len(minimal) + len(high)
    family_totals = {
        name: sum(row[f"{name}_constructed_key_count"] for row in mixed)
        for name in FAMILY_NAMES
    }
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "dual_core_confluence_replays": replays,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "seven_family_even_cell_separation": mixed,
        "order_thirteen_exact_census": census,
        "summary": {
            "dual_core_confluence_records": len(replays),
            "dual_core_confluence_cells": len({
                (row["order"], row["merged_area"]) for row in replays}),
            "minimal_order_area_records": len(minimal),
            "high_order_selected_records": len(high),
            "saved_dual_core_records_including_separate_replay_sections": saved,
            "saved_seed_member_path_records_including_separate_replay_sections": 12 * saved,
            "saved_merged_member_path_records_including_separate_replay_sections": 12 * saved,
            "saved_all_member_path_records_including_separate_replay_sections": 24 * saved,
            "strict_inverse_checks_in_replay_and_minimal_sections":
                24 * (len(replays) + len(minimal)),
            "mixed_cells_checked": len(mixed),
            **{f"mixed_{name}_constructed_keys_checked": family_totals[name]
               for name in FAMILY_NAMES},
            "mixed_all_constructed_keys_checked": sum(family_totals.values()),
            "complete_census_order": 13,
            "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
            "area_ten_path_count": EXPECTED_AREA_TEN_PATH_COUNT,
            "area_ten_different_key_count": EXPECTED_AREA_TEN_KEY_COUNT,
            "area_ten_maximum_actual_fiber_size": 6,
            "area_ten_six_member_actual_fiber_count": 3,
            "area_ten_all_six_member_fibers_classified": True,
            "new_seed_fibers_proved_saturated": 4,
            "new_merged_fibers_proved_exactly_sextuple": 2,
            "high_order_full_fibers_enumerated": False,
            "general_actual_fibers_claimed_exactly_sextuple": False,
            "arbitrary_area_three_sextuple_families_proved": True,
            "arbitrary_area_weighted_deficit_lower_bound_proved": True,
            "area_nine_classified_for_arbitrary_order": False,
            "area_ten_classified_for_arbitrary_order": False,
            "higher_area_complete_classification_claimed": False,
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "natural_area_partner_excluded": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }




if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
