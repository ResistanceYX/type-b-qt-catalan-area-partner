"""Read-only standard-library replay of the Round 205 formal witness.

No project module or repository file is imported or read.  The seven source words,
all 55 other-target edges, 33 target keys, the complete order-thirteen area-ten
census, every lifted actual representative, both symbolic separation certificates,
and the 17/39 lower bounds are independently rebuilt.  Exact order-thirteen fiber
sizes remain separate from arbitrary-order lower bounds.  Normal and optimized
runs emit identical canonical bytes.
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


def decorated_record(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...],
        check_strict_inverse: bool = True, include_partition: bool = True) -> dict:
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    partition = decorated_partition(n, support, heavy_rows)
    word = decorated_word(n, support, heavy_rows)
    actual = path_record(word)
    expected_area = len(support) + len(heavy_rows)
    require(actual["area"] == expected_area, (n, support, heavy_rows, actual))
    zero, even = decorated_components(n, support, heavy_rows)
    signature = signature_from_components(n, zero, even)
    require(actual["descent_positions"] == signature,
            (n, support, heavy_rows, actual, signature))
    if check_strict_inverse:
        require(path_from_partition(n, partition) == word,
                (n, support, heavy_rows, partition, word))
        require(root_filter_partition(n, word) == partition,
                (n, support, heavy_rows, partition, word))
    result = {
        "order": n, "support_rows": list(support), "heavy_rows": list(heavy_rows),
        "losses": [[row, loss] for row, loss in
                   sorted(decoration_losses(support, heavy_rows).items())],
        "area": expected_area, "word": word,
        "descent_positions": actual["descent_positions"],
        "odd_zero_rows": sorted(zero), "even_descent_positions": sorted(even),
        "strict_vector_validated": True,
        "strict_inverse_checked": check_strict_inverse,
    }
    if include_partition:
        result["strict_partition"] = list(partition)
    else:
        result["strict_partition_length"] = len(partition)
        result["strict_partition_size"] = sum(partition)
    return result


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



CONFLUENCE_REPLAY_ORDERS = tuple(range(13, 21))
CONFLUENCE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(10, 21))
HIGH_ORDER_CASES = (
    (50, (10, 11, 12, 13, 25)),
    (1000, (10, 11, 12, 13, 25, 100)),
)
EXPECTED_CONFLUENCE_REPLAY_COUNT = 54
EXPECTED_ORDER_THIRTEEN_PATH_COUNT = 10400600
EXPECTED_AREA_NINE_PATH_COUNT = 17025
EXPECTED_AREA_NINE_KEY_COUNT = 14669
EXPECTED_AREA_NINE_HISTOGRAM = ((1, 12621), (2, 1784), (3, 226), (4, 32), (5, 6))
EXPECTED_AREA_TEN_PATH_COUNT = 24147
EXPECTED_AREA_TEN_KEY_COUNT = 19892
EXPECTED_AREA_TEN_HISTOGRAM = ((1, 16390), (2, 2906), (3, 474),
                               (4, 90), (5, 29), (6, 3))
FAMILIES = ("two_heavy", "three_heavy", "terminal_compression")
HEAVY_OFFSET_PAIRS = tuple(itertools.combinations((2, 5, 8, 11), 2))
OPERATION_NAMES = {
    1: "ordinary_support_0_to_1",
    2: "double_loss_1_to_2",
    3: "triple_loss_2_to_3",
}



import hashlib


class BaseAdapter:
    VerificationError = VerificationError
    require = staticmethod(require)
    canonical_bytes = staticmethod(canonical_bytes)
    validate_order = staticmethod(validate_order_at_least)
    staircase = staticmethod(staircase)
    path_record = staticmethod(path_record)
    root_filter_partition = staticmethod(root_filter_partition)
    path_from_partition = staticmethod(path_from_partition)
    decorated_word = staticmethod(decorated_word)
    signature_from_components = staticmethod(signature_from_components)


class ResidualAdapter:
    RESIDUAL_FAMILIES = RESIDUAL_FAMILIES
    member_specs = staticmethod(member_specs)
    suspended_padded_word = staticmethod(suspended_padded_word)
    expected_components = staticmethod(expected_components)
    validate_order = staticmethod(validate_order)
    validate_padding = staticmethod(validate_padding)
    confluence_padding_choices = staticmethod(confluence_padding_choices)
    canonical_padding_rows = staticmethod(canonical_padding_rows)
    residual_bound = staticmethod(residual_bound)


class ResearchAdapter:
    enumerate_paths = staticmethod(shifted_ballot_words)
    area = staticmethod(independent_area)


base = BaseAdapter()
residual = ResidualAdapter()
research = ResearchAdapter()


def signature(word: str) -> tuple[int, ...]:
    return tuple(base.path_record(word)["descent_positions"])


def strict_losses(n: int, word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    partition = base.root_filter_partition(n, word)
    delta = base.staircase(n)
    losses = tuple(delta[row] - (partition[row] if row < len(partition) else 0)
                   for row in range(n))
    require(sum(losses) == research.area(word), (n, word, partition, losses))
    return partition, losses


def reduced_loss_word(n: int, word: str, row: int) -> str | None:
    """Delete one unit of target loss, hence increasing one strict part by one."""
    partition, losses = strict_losses(n, word)
    require(0 <= row < n, (n, row))
    if not losses[row]:
        return None
    candidate = list(partition)
    if row < len(candidate):
        candidate[row] += 1
    else:
        candidate.extend([0] * (row + 1 - len(candidate)))
        candidate[row] = 1
    while candidate and candidate[-1] == 0:
        candidate.pop()
    if (not candidate or any(value <= 0 for value in candidate) or
            any(candidate[i] <= candidate[i + 1] for i in range(len(candidate) - 1))):
        return None
    delta = base.staircase(n)
    if any(candidate[i] > delta[i] for i in range(len(candidate))):
        return None
    try:
        source = base.path_from_partition(n, tuple(candidate))
    except VerificationError:
        return None
    require(research.area(source) == research.area(word) - 1, (n, word, row, source))
    return source


def augmented_loss_word(n: int, word: str, row: int) -> tuple[str | None, str]:
    """Increase one row loss by one, or return the precise local blocking reason."""
    partition, _ = strict_losses(n, word)
    require(0 <= row < n, (n, row))
    if row >= len(partition) or partition[row] == 0:
        return None, "empty_staircase_part"
    candidate = list(partition)
    candidate[row] -= 1
    if candidate[row] < 0:
        return None, "negative_part"
    while candidate and candidate[-1] == 0:
        candidate.pop()
    if not candidate:
        return None, "empty_partition"
    if any(value <= 0 for value in candidate):
        return None, "internal_zero_part"
    if any(candidate[i] <= candidate[i + 1] for i in range(len(candidate) - 1)):
        return None, "strict_decrease"
    # Decreasing a part cannot violate the shifted-staircase upper bound.
    try:
        target = base.path_from_partition(n, tuple(candidate))
    except VerificationError as error:
        return None, "strict_inverse_" + str(error.args[0])
    require(research.area(target) == research.area(word) + 1, (n, word, row, target))
    return target, "legal"


def base_target_records() -> list[dict]:
    records = []
    for x_offset, y_offset in HEAVY_OFFSET_PAIRS:
        support = tuple(sorted((1, 4, 7, 10, x_offset, x_offset + 1,
                                y_offset, y_offset + 1)))
        word = base.decorated_word(13, support, (x_offset, y_offset))
        records.append({
            "target_id": f"two_heavy:x{x_offset}_y{y_offset}",
            "family": "two_heavy", "member_code": f"x{x_offset}_y{y_offset}",
            "seed_group": "near" if x_offset == 2 else "far", "word": word,
        })
    for family in residual.RESIDUAL_FAMILIES:
        for group, member_code, losses in residual.member_specs(family):
            word = residual.suspended_padded_word(13, losses, ())
            records.append({
                "target_id": f"{family}:{group}:{member_code}", "family": family,
                "member_code": member_code, "seed_group": group, "word": word,
                "base_losses": [list(row) for row in losses],
            })
    require(len(records) == 18 and len({row["word"] for row in records}) == 18, records)
    family_signatures = {}
    for record in records:
        word = record["word"]
        actual = base.path_record(word)
        partition, losses = strict_losses(13, word)
        record.update({
            "area": actual["area"], "descent_positions": actual["descent_positions"],
            "losses": [[row, loss] for row, loss in enumerate(losses) if loss],
            "strict_partition_length": len(partition),
        })
        require(actual["area"] == 10, record)
        family_signatures.setdefault(record["family"], set()).add(signature(word))
    require([len(family_signatures[family]) for family in FAMILIES] == [1, 1, 1],
            family_signatures)
    return records


# ROUND203_BODY_START
@functools.lru_cache(maxsize=1)
def base_incoming_graph() -> dict:
    targets = base_target_records()
    edges = []
    for target in targets:
        for row, target_loss in enumerate(dict(target["losses"]).get(row, 0)
                                            for row in range(13)):
            if not target_loss:
                continue
            source = reduced_loss_word(13, target["word"], row)
            if source is None:
                continue
            require(target_loss <= 3, (target, row, target_loss))
            source_signature = signature(source)
            edges.append({
                "edge_code": target["target_id"] + f":row{row}",
                "family": target["family"], "target_id": target["target_id"],
                "row": row, "operation": OPERATION_NAMES[target_loss],
                "source_loss": target_loss - 1, "target_loss": target_loss,
                "source_word": source, "target_word": target["word"],
                "source_signature": list(source_signature),
                "target_signature": list(target["descent_positions"]),
            })
    require(len(edges) == 92 and len({row["edge_code"] for row in edges}) == 92, len(edges))
    require(len({row["source_word"] for row in edges}) == 92, "base source-word collision")
    require(len({(row["source_word"], row["target_word"], row["row"])
                 for row in edges}) == 92, "duplicate base edge")
    grouped = collections.defaultdict(list)
    for edge in edges:
        grouped[tuple(edge["source_signature"])].append(edge)
    require(len(grouped) == 40, len(grouped))
    old_keys = old_constructed_key_batches(13, 9, include_seeds=True)
    old_signatures = {tuple(row["descent_positions"]) for row in old_keys}
    require(len(old_signatures) == 9, len(old_signatures))
    source_keys = []
    for source_signature in sorted(grouped):
        incident = grouped[source_signature]
        words = sorted({edge["source_word"] for edge in incident})
        families = sorted({edge["family"] for edge in incident})
        require(len(families) == 1 and len(words) == len(incident),
                (source_signature, families, len(words), len(incident)))
        source_keys.append({
            "source_key_code": f"sk{len(source_keys):02d}",
            "descent_positions": list(source_signature),
            "family": families[0], "operations": sorted({edge["operation"] for edge in incident}),
            "rows": sorted({edge["row"] for edge in incident}),
            "incident_edge_codes": [edge["edge_code"] for edge in incident],
            "constructed_words": words, "constructed_word_count": len(words),
            "constructed_deficit": len(words) - 1,
            "is_constructed_collision_key": len(words) >= 2,
            "contains_nonordinary_edge": any(edge["target_loss"] >= 2 for edge in incident),
            "is_previous_output_or_seed_key": source_signature in old_signatures,
        })
    by_signature = {tuple(row["descent_positions"]): row["source_key_code"]
                    for row in source_keys}
    for edge in edges:
        edge["source_key_code"] = by_signature[tuple(edge["source_signature"])]
    for target in targets:
        incident = [edge for edge in edges if edge["target_id"] == target["target_id"]]
        target["base_total_indegree"] = len(incident)
        target["base_ordinary_indegree"] = sum(edge["target_loss"] == 1 for edge in incident)
        target["base_double_indegree"] = sum(edge["target_loss"] == 2 for edge in incident)
        target["base_triple_indegree"] = sum(edge["target_loss"] == 3 for edge in incident)
    require([row["base_total_indegree"] for row in targets[:6]] == [6] * 6, targets[:6])
    require([row["base_total_indegree"] for row in targets[6:12]] == [4] * 6, targets[6:12])
    require([row["base_total_indegree"] for row in targets[12:]] == [6, 6, 5, 4, 5, 6],
            targets[12:])
    new_keys = [row for row in source_keys if not row["is_previous_output_or_seed_key"]]
    heavy_keys = [row for row in source_keys if row["contains_nonordinary_edge"]]
    require((len(new_keys), sum(row["constructed_word_count"] for row in new_keys),
             sum(row["constructed_deficit"] for row in new_keys)) == (34, 74, 40), new_keys)
    require((len(heavy_keys), sum(row["constructed_word_count"] for row in heavy_keys),
             sum(row["constructed_deficit"] for row in heavy_keys)) == (15, 46, 31), heavy_keys)
    require(sum(row["is_constructed_collision_key"] for row in source_keys) == 29, source_keys)
    require(sum(row["constructed_word_count"] for row in source_keys) == 92, source_keys)
    require(sum(row["constructed_deficit"] for row in source_keys) == 52, source_keys)
    family_summaries = []
    for family in FAMILIES:
        these = [edge for edge in edges if edge["family"] == family]
        keys = [row for row in source_keys if row["family"] == family]
        family_summaries.append({
            "family": family, "incoming_edge_count": len(these),
            "source_key_count": len(keys),
            "source_word_count": len({edge["source_word"] for edge in these}),
            "ordinary_edge_count": sum(edge["target_loss"] == 1 for edge in these),
            "double_edge_count": sum(edge["target_loss"] == 2 for edge in these),
            "triple_edge_count": sum(edge["target_loss"] == 3 for edge in these),
        })
    require([(row["incoming_edge_count"], row["source_key_count"]) for row in family_summaries]
            == [(36, 18), (24, 7), (32, 15)], family_summaries)
    return {
        "order": 13, "source_area": 9, "target_area": 10,
        "targets": targets, "edges": edges, "source_keys": source_keys,
        "family_summaries": family_summaries,
        "incoming_edge_count": 92, "distinct_source_word_count": 92,
        "distinct_source_key_count": 40,
        "ordinary_edge_count": 50, "double_edge_count": 39, "triple_edge_count": 3,
        "cross_family_source_key_count": 0, "cross_family_source_word_count": 0,
        "previous_output_or_seed_key_count": 6,
        "new_source_key_count": 34, "new_source_constructed_word_count": 74,
        "new_source_collision_key_count": 23, "new_source_constructed_deficit": 40,
        "nonordinary_source_key_count": 15,
        "nonordinary_source_constructed_word_count_including_shared_ordinary_edges": 46,
        "all_source_collision_key_count": 29, "all_source_constructed_deficit": 52,
        "actual_global_fiber_claimed_here": False,
    }


def lift_word(n: int, base_word: str, padding_rows: tuple[int, ...]) -> str:
    residual.validate_padding(n, padding_rows)
    require(type(base_word) is str and len(base_word) == 26, base_word)
    word = "NE" * (n - 13) + base_word
    for row in padding_rows:
        position = 2 * row
        require(word[position:position + 4] == "NENE", (n, padding_rows, row))
        word = word[:position] + "NNEE" + word[position + 4:]
    require(len(word) == 2 * n, (n, padding_rows))
    return word


def lift_signature(
        n: int, base_signature: tuple[int, ...] | list[int],
        padding_rows: tuple[int, ...]) -> tuple[int, ...]:
    residual.validate_padding(n, padding_rows)
    k = n - 13
    result = {2 * row + 1 for row in range(k)} | {2 * k + int(x) for x in base_signature}
    for row in padding_rows:
        result.difference_update((2 * row + 1, 2 * row + 3))
        result.add(2 * row + 2)
    return tuple(sorted(result))


def source_padding_from_signature(n: int, positions: tuple[int, ...]) -> tuple[int, ...]:
    """The low even descents recover exactly the padding of a lifted core source key."""
    residual.validate_order(n)
    k = n - 13
    rows = tuple((position - 2) // 2 for position in positions
                 if position % 2 == 0 and position <= 2 * k - 2)
    require(all(2 * row + 2 in positions for row in rows), (n, positions, rows))
    return rows


def lifted_incoming_edges(n: int, padding_rows: tuple[int, ...]) -> list[dict]:
    residual.validate_padding(n, padding_rows)
    graph = base_incoming_graph()
    k = n - 13
    result = []
    for base_edge in graph["edges"]:
        source = lift_word(n, base_edge["source_word"], padding_rows)
        target = lift_word(n, base_edge["target_word"], padding_rows)
        source_signature = lift_signature(n, base_edge["source_signature"], padding_rows)
        target_signature = lift_signature(n, base_edge["target_signature"], padding_rows)
        result.append({
            "edge_code": base_edge["edge_code"], "origin": "core_reduction",
            "family": base_edge["family"], "target_id": base_edge["target_id"],
            "row": k + base_edge["row"], "operation": base_edge["operation"],
            "source_loss": base_edge["source_loss"], "target_loss": base_edge["target_loss"],
            "source_word": source, "target_word": target,
            "source_signature": list(source_signature),
            "target_signature": list(target_signature),
            "source_key_code": base_edge["source_key_code"],
        })
    for target in graph["targets"]:
        for row in padding_rows:
            reduced_padding = tuple(x for x in padding_rows if x != row)
            source = lift_word(n, target["word"], reduced_padding)
            target_word = lift_word(n, target["word"], padding_rows)
            source_signature = lift_signature(n, target["descent_positions"], reduced_padding)
            target_signature = lift_signature(n, target["descent_positions"], padding_rows)
            result.append({
                "edge_code": target["target_id"] + f":padding_row{row}",
                "origin": "padding_deletion", "family": target["family"],
                "target_id": target["target_id"], "row": row,
                "operation": OPERATION_NAMES[1], "source_loss": 0, "target_loss": 1,
                "source_word": source, "target_word": target_word,
                "source_signature": list(source_signature),
                "target_signature": list(target_signature),
                "source_key_code": "padding:" + target["family"] + ":" +
                                   ",".join(map(str, reduced_padding)),
            })
    m = len(padding_rows)
    require(len(result) == 92 + 18 * m, (n, padding_rows, len(result)))
    require(len({edge["source_word"] for edge in result}) == len(result),
            (n, padding_rows, "lifted source-word collision"))
    for edge in result:
        source_actual = base.path_record(edge["source_word"])
        target_actual = base.path_record(edge["target_word"])
        require(source_actual["area"] == 9 + m and target_actual["area"] == 10 + m,
                (n, padding_rows, edge, source_actual, target_actual))
        require(source_actual["descent_positions"] == edge["source_signature"] and
                target_actual["descent_positions"] == edge["target_signature"],
                (n, padding_rows, edge))
    return result


def incoming_replay(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_source_keys: bool = True) -> dict:
    edges = lifted_incoming_edges(n, padding_rows)
    m = len(padding_rows)
    if check_strict_inverse:
        constructed_by_target = collections.defaultdict(set)
        for edge in edges:
            constructed_by_target[edge["target_id"]].add(
                (edge["source_word"], edge["target_word"], edge["row"]))
        for target in base_incoming_graph()["targets"]:
            target_word = lift_word(n, target["word"], padding_rows)
            actual = set()
            for row in range(n):
                source = reduced_loss_word(n, target_word, row)
                if source is not None:
                    actual.add((source, target_word, row))
            require(actual == constructed_by_target[target["target_id"]],
                    (n, padding_rows, target["target_id"],
                     len(actual), len(constructed_by_target[target["target_id"]])))
    grouped = collections.defaultdict(list)
    for edge in edges:
        grouped[tuple(edge["source_signature"])].append(edge)
    require(len(grouped) == 40 + 3 * m, (n, padding_rows, len(grouped)))
    require(all(len({edge["family"] for edge in incident}) == 1
                for incident in grouped.values()), (n, padding_rows, "cross-family key"))
    source_keys = []
    for source_signature, incident in sorted(grouped.items()):
        origin = incident[0]["origin"]
        require(all(edge["origin"] == origin for edge in incident), (n, padding_rows))
        words = sorted({edge["source_word"] for edge in incident})
        source_keys.append({
            "descent_positions": list(source_signature), "family": incident[0]["family"],
            "origin": origin, "edge_count": len(incident), "source_word_count": len(words),
            "source_words_sha256": hashlib.sha256(canonical_bytes(words)).hexdigest(),
        })
    target_rows = []
    for target in base_incoming_graph()["targets"]:
        incident = [edge for edge in edges if edge["target_id"] == target["target_id"]]
        counts = [sum(edge["target_loss"] == loss for edge in incident) for loss in (1, 2, 3)]
        require(counts == [target["base_ordinary_indegree"] + m,
                           target["base_double_indegree"], target["base_triple_indegree"]],
                (n, padding_rows, target, counts))
        target_rows.append({
            "target_id": target["target_id"], "family": target["family"],
            "total_indegree": len(incident), "ordinary_indegree": counts[0],
            "double_indegree": counts[1], "triple_indegree": counts[2],
            "base_indegree_plus_padding_verified": len(incident) ==
                                                   target["base_total_indegree"] + m,
        })
    # Every padding-deletion key and word set is literally an old output key with F\{r}.
    padding_groups = [row for row in source_keys if row["origin"] == "padding_deletion"]
    require(len(padding_groups) == 3 * m, (n, padding_rows, len(padding_groups)))
    for family in FAMILIES:
        for row in padding_rows:
            reduced = tuple(x for x in padding_rows if x != row)
            expected_signature = lift_signature(
                n, base_incoming_graph()["targets"][[x["family"] for x in
                    base_incoming_graph()["targets"]].index(family)]["descent_positions"], reduced)
            matches = [edge for edge in edges if edge["origin"] == "padding_deletion" and
                       edge["family"] == family and edge["row"] == row]
            require(len(matches) == 6 and
                    all(tuple(edge["source_signature"]) == expected_signature for edge in matches),
                    (n, padding_rows, family, row))
    result = {
        "order": n, "padding_rows": list(padding_rows), "added_corner_count": m,
        "source_area": 9 + m, "target_area": 10 + m,
        "incoming_edge_count": len(edges), "distinct_source_word_count": len(edges),
        "distinct_source_key_count": len(grouped),
        "core_source_key_count": 40, "padding_deletion_source_key_count": 3 * m,
        "ordinary_edge_count": 50 + 18 * m, "double_edge_count": 39, "triple_edge_count": 3,
        "cross_family_source_key_count": 0, "cross_family_source_word_count": 0,
        "source_keys": source_keys if include_source_keys else [],
        "target_indegrees": target_rows,
        "padding_deletion_keys_and_words_are_previous_output_keys": True,
        "strict_inverse_and_exhaustiveness_checked": check_strict_inverse,
        "edge_ledger_sha256": hashlib.sha256(canonical_bytes(edges)).hexdigest(),
        "actual_global_fibers_enumerated": False,
    }
    return result


def confluence_replays() -> list[dict]:
    records = []
    for n in CONFLUENCE_REPLAY_ORDERS:
        for added in range(CONFLUENCE_REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in residual.confluence_padding_choices(n, added):
                records.append(incoming_replay(n, choice, True, True))
    require(len(records) == EXPECTED_CONFLUENCE_REPLAY_COUNT, len(records))
    return records


def minimal_area_replays() -> list[dict]:
    records = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 7
        padding = residual.canonical_padding_rows(area)
        record = incoming_replay(n, padding, True, True)
        require(residual.residual_bound(n, area) == 1 and
                len(residual.confluence_padding_choices(n, area - 10)) == 1,
                (n, area, padding))
        record["minimal_order_for_target_area"] = True
        records.append(record)
    return records


def high_order_replays() -> list[dict]:
    records = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            padding = residual.canonical_padding_rows(area)
            record = incoming_replay(n, padding, False, False)
            record["arithmetic_target_padding_keys"] = residual.residual_bound(n, area)
            record["strict_partition_inverse_replayed"] = False
            records.append(record)
    return records


def nonconsecutive_choices(candidate_count: int, added: int) -> list[tuple[int, ...]]:
    if added < 0:
        return []
    return [choice for choice in itertools.combinations(range(max(0, candidate_count)), added)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def components_signature(n: int, zero: set[int], even: set[int]) -> tuple[int, ...]:
    return tuple(base.signature_from_components(n, zero, even))


def padding_even(padding: tuple[int, ...]) -> set[int]:
    return {2 * row + 2 for row in padding}


def two_heavy_seed_components(
        n: int, padding: tuple[int, ...], near: bool) -> tuple[set[int], set[int]]:
    k = n - 13
    zero = (set(padding) | {row + 1 for row in padding} |
            {k + 4, k + 5, k + 7, k + 8, k + 10, k + 11})
    if near:
        zero.add(k + 2)
    return zero, padding_even(padding) | {2 * k + 10, 2 * k + 16, 2 * k + 22}


def old_constructed_key_batches(n: int, area: int, include_seeds: bool) -> list[dict]:
    """All old output keys, optionally with the six old sextuple seed types."""
    require(type(n) is int and n >= 13 and type(area) is int and area >= 9, (n, area))
    records = []
    def add(code: str, padding: tuple[int, ...], zero: set[int], even: set[int]) -> None:
        records.append({"family_code": code, "padding_rows": list(padding),
                        "descent_positions": list(components_signature(n, zero, even))})
    for padding in nonconsecutive_choices(n - 6, area - 4):
        add("binary", padding,
            set(padding) | {row + 1 for row in padding} | {n - 5, n - 4, n - 2},
            padding_even(padding) | {2 * n - 8})
    for padding in nonconsecutive_choices(n - 10, area - 6):
        add("ternary", padding,
            set(padding) | {row + 1 for row in padding} |
            {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2},
            padding_even(padding) | {2 * n - 16, 2 * n - 10, 2 * n - 4})
    for padding in nonconsecutive_choices(n - 11, area - 8):
        k = n - 10
        add("quadruple_output", padding,
            set(padding) | {row + 1 for row in padding} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8},
            padding_even(padding) | {2 * k + 2, 2 * k + 12})
    for padding in nonconsecutive_choices(n - 12, area - 9):
        k = n - 11
        add("quintuple_output", padding,
            set(padding) | {row + 1 for row in padding} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8, k + 9},
            padding_even(padding) | {2 * k + 2, 2 * k + 12, 2 * k + 18})
    if area >= 10:
        for padding in residual.confluence_padding_choices(n, area - 10):
            k = n - 13
            add("two_heavy_output", padding,
                set(padding) | {row + 1 for row in padding} |
                {k + 1, k + 2, k + 4, k + 5, k + 7, k + 8, k + 10, k + 11},
                padding_even(padding) | {2 * k + 4, 2 * k + 10, 2 * k + 16, 2 * k + 22})
            for family in residual.RESIDUAL_FAMILIES:
                zero, even = residual.expected_components(family, n, padding, "merged")
                add(family + "_output", padding, zero, even)
    if include_seeds:
        for padding in residual.confluence_padding_choices(n, area - 9):
            for near, code in ((True, "two_heavy_near_seed"),
                               (False, "two_heavy_far_seed")):
                zero, even = two_heavy_seed_components(n, padding, near)
                add(code, padding, zero, even)
            for family in residual.RESIDUAL_FAMILIES:
                for group in ("near", "far"):
                    zero, even = residual.expected_components(
                        family, n, padding, group + "_seed")
                    add(f"{family}_{group}_seed", padding, zero, even)
    return records


def old_family_invariants() -> list[dict]:
    """Symbolic necessary invariants; O+k-2m odd descents, C+m even descents."""
    rows = [
        ("binary", 0, 6, (18,), None, 14),
        ("ternary", 1, 6, (16, 22), None, 6),
        ("quadruple_output", 5, 3, (18,), None, 4),
        ("quintuple_output", 6, 3, (16, 22), (6, 16, 22), 2),
        ("two_heavy_output", 7, 3, (16, 22), (4, 10, 16, 22), -2),
        ("three_heavy_output", 9, 0, (), (6,), -2),
        ("terminal_compression_output", 7, 2, (22,), (6, 12, 22), -2),
        ("two_heavy_near_seed", 6, 3, (16, 22), (10, 16, 22), -2),
        ("two_heavy_far_seed", 7, 3, (16, 22), (10, 16, 22), -2),
        ("three_heavy_near_seed", 8, 0, (), (), -2),
        ("three_heavy_far_seed", 9, 0, (), (), -2),
        ("terminal_compression_near_seed", 6, 2, (22,), (12, 22), -2),
        ("terminal_compression_far_seed", 7, 2, (22,), (12, 22), -2),
    ]
    return [{"family_code": code, "odd_constant_O": odd, "even_constant_C": even,
             "high_tail_above_14": list(high),
             "medium_tail_above_2": list(medium) if medium is not None else None,
             "maximum_padding_even_offset": maximum}
            for code, odd, even, high, medium, maximum in rows]


def signature_invariants(n: int, area: int, positions: tuple[int, ...]) -> dict:
    k = n - 13
    m = area - 9
    odd = sum(position % 2 for position in positions)
    even = [position for position in positions if position % 2 == 0]
    return {
        "odd_constant_O": odd - k + 2 * m,
        "even_constant_C": len(even) - m,
        "high_tail_above_14": [position - 2 * k for position in even
                               if position > 2 * k + 14],
        "medium_tail_above_2": [position - 2 * k for position in even
                                if position > 2 * k + 2],
    }


def source_base_invariants(positions: tuple[int, ...]) -> dict:
    odd = sum(position % 2 for position in positions)
    even = [position for position in positions if position % 2 == 0]
    return {"odd_constant_O": odd, "even_constant_C": len(even),
            "high_tail_above_14": [position for position in even if position > 14],
            "medium_tail_above_2": [position for position in even if position > 2]}


def symbolic_separation_certificate(source_keys: list[dict], old_families: list[dict]) -> list[dict]:
    """Finite table proof valid for every n and padding, not a replay substitute."""
    grouped = collections.defaultdict(list)
    for old in old_families:
        triple = (old["odd_constant_O"], old["even_constant_C"],
                  tuple(old["high_tail_above_14"]))
        grouped[triple].append(old)
    certificates = []
    for source in source_keys:
        invariant = source_base_invariants(tuple(source["descent_positions"]))
        triple = (invariant["odd_constant_O"], invariant["even_constant_C"],
                  tuple(invariant["high_tail_above_14"]))
        candidates = grouped.get(triple, [])
        # All old padding even positions are at most 2k+14, so H_14 is necessary.
        # If a candidate survives, its padding is at most 2k+2 and H_2 is necessary too.
        require(all(old["maximum_padding_even_offset"] <= 2 for old in candidates),
                (source["source_key_code"], candidates))
        survivors = [old["family_code"] for old in candidates
                     if old["medium_tail_above_2"] == invariant["medium_tail_above_2"]]
        require(not survivors, (source["source_key_code"], invariant, survivors))
        certificates.append({
            "source_key_code": source["source_key_code"], **invariant,
            "initial_old_candidates_after_O_C_H14": [old["family_code"] for old in candidates],
            "all_initial_candidates_eliminated_by_H2": bool(candidates),
            "separated_from_old_family_codes": [old["family_code"] for old in candidates],
        })
    return certificates


def old_key_separation_replays() -> list[dict]:
    graph = base_incoming_graph()
    old_families = old_family_invariants()
    old_by_code = {row["family_code"]: row for row in old_families}
    records = []
    for n in CONFLUENCE_REPLAY_ORDERS:
        for added in range(CONFLUENCE_REPLAY_MAX_ADDED_CORNERS + 1):
            for padding in residual.confluence_padding_choices(n, added):
                area = 9 + added
                source_signatures = {lift_signature(n, row["descent_positions"], padding)
                                     for row in graph["source_keys"]}
                require(len(source_signatures) == 40, (n, padding, len(source_signatures)))
                require({source_padding_from_signature(n, sig) for sig in source_signatures}
                        == {padding}, (n, padding))
                old_batches = old_constructed_key_batches(n, area, include_seeds=True)
                for batch in old_batches:
                    actual = signature_invariants(n, area, tuple(batch["descent_positions"]))
                    expected = old_by_code[batch["family_code"]]
                    for field in ("odd_constant_O", "even_constant_C", "high_tail_above_14"):
                        require(actual[field] == expected[field],
                                (n, area, padding, batch, field, actual, expected))
                output_signatures = {tuple(row["descent_positions"]) for row in old_batches
                                     if row["family_code"].endswith("_output") or
                                     row["family_code"] in ("binary", "ternary")}
                all_old_signatures = {tuple(row["descent_positions"]) for row in old_batches}
                novel_signatures = {
                    lift_signature(n, row["descent_positions"], padding)
                    for row in graph["source_keys"] if not row["is_previous_output_or_seed_key"]}
                require(len(novel_signatures) == 34 and
                        source_signatures.isdisjoint(output_signatures) and
                        novel_signatures.isdisjoint(all_old_signatures),
                        (n, padding, len(source_signatures & output_signatures),
                         len(novel_signatures & all_old_signatures)))
                output_batch_count = sum(not row["family_code"].endswith("_seed")
                                         for row in old_batches)
                require(len(output_signatures) == output_batch_count,
                        (n, area, "old output internal collision"))
                records.append({
                    "order": n, "source_area": area, "padding_rows": list(padding),
                    "source_key_count": 40, "novel_source_key_count": 34,
                    "old_output_batch_count": output_batch_count,
                    "old_output_distinct_key_count": len(output_signatures),
                    "old_output_and_seed_batch_count": len(old_batches),
                    "old_output_and_seed_distinct_key_count": len(all_old_signatures),
                    "all_40_disjoint_from_old_outputs": True,
                    "all_34_novel_keys_disjoint_from_all_old_outputs_and_seeds": True,
                    "source_padding_recovered_from_low_even_descents": True,
                    "old_symbolic_invariants_replayed": True,
                    "source_key_union_sha256": hashlib.sha256(canonical_bytes(
                        sorted(map(list, source_signatures)))).hexdigest(),
                })
    require(len(records) == EXPECTED_CONFLUENCE_REPLAY_COUNT, len(records))
    return records


def v_bound(n: int, area: int) -> int:
    """The three-sextuple output bound, extended by zero below area ten."""
    if area < 10:
        return 0
    return residual.residual_bound(n, area)


def source_bound(n: int, area: int) -> int:
    """w_a(n)=v_{a+1}(n), the number of core-source padding cells at area a>=9."""
    base.validate_order(n, 1)
    require(type(area) is int and area >= 9, (n, area))
    if n < 2 * area - 5:
        return 0
    return math.comb(n - area - 4, area - 9)


def old_output_bounds(n: int, area: int) -> dict[str, int]:
    base.validate_order(n, 1)
    require(type(area) is int and area >= 9, (n, area))
    def term(base_area: int, minimum_order: int, top: int) -> int:
        if area < base_area or n < minimum_order:
            return 0
        return math.comb(top, area - base_area)
    return {
        "b": term(4, 2 * area - 3, n - area - 1),
        "t": term(6, 2 * area - 3, n - area - 3),
        "q": term(8, 2 * area - 6, n - area - 2),
        "u": term(9, 2 * area - 7, n - area - 2),
        "v": v_bound(n, area),
        "w": source_bound(n, area),
    }

# ROUND204_BODY_START
REPLAY_ORDERS = tuple(range(13, 21))
REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREAS = tuple(range(9, 21))
HIGH_ORDER_CASES = (
    (50, (9, 10, 11, 12, 13, 25)),
    (1000, (9, 10, 11, 12, 13, 25)),
)
EXPECTED_REPLAY_COUNT = 54
PAIR_ROWS = (3, 6, 8, 10)
SK17_PAIRS = ((3, 8), (6, 8), (6, 10), (8, 10))
EXTRA_SK17_PAIRS = ((6, 10), (8, 10))
KEY_CODES = ("sk15", "sk17", "satellite_singleton")


def pair_support(pair: tuple[int, int]) -> tuple[int, ...]:
    require(pair in tuple((left, right) for index, left in enumerate(PAIR_ROWS)
                          for right in PAIR_ROWS[index + 1:]), pair)
    return tuple(sorted((2, 5, 12) + pair + tuple(row + 1 for row in pair)))


def block_member_specs() -> tuple[dict, ...]:
    specs = []
    for left_index, left in enumerate(PAIR_ROWS):
        for right in PAIR_ROWS[left_index + 1:]:
            pair = (left, right)
            if pair == (3, 6):
                key_code, status = "sk15", "previous_constructed"
            elif pair in SK17_PAIRS:
                key_code = "sk17"
                status = ("extra_actual_sk17" if pair in EXTRA_SK17_PAIRS
                          else "previous_constructed")
            else:
                require(pair == (3, 10), pair)
                key_code, status = "satellite_singleton", "new_singleton_satellite"
            specs.append({
                "member_code": f"pair_{left:02d}_{right:02d}",
                "member_kind": "double_heavy_pair", "pair_rows": pair,
                "base_support": pair_support(pair), "base_heavy_rows": pair,
                "key_code": key_code, "round203_status": status,
                "base_outdegree": 9 if key_code != "sk17" else 8,
            })
    specs.append({
        "member_code": "terminal_triple_08_09_10",
        "member_kind": "terminal_triple_heavy", "pair_rows": None,
        "base_support": (2, 5, 8, 9, 10, 11), "base_heavy_rows": (8, 9, 10),
        "key_code": "sk15", "round203_status": "previous_constructed",
        "base_outdegree": 9,
    })
    require(len(specs) == 7 and len({row["member_code"] for row in specs}) == 7, specs)
    require(collections.Counter(row["key_code"] for row in specs) ==
            {"sk15": 2, "sk17": 4, "satellite_singleton": 1}, specs)
    return tuple(specs)


def block_expected_components(
        key_code: str, n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    require(key_code in KEY_CODES, key_code)
    validate_padding(n, padding_rows)
    k = n - 13
    core_zero = {
        "sk15": {2, 3, 5, 6, 8, 12},
        "sk17": {2, 3, 5, 6, 8, 10, 12},
        "satellite_singleton": {2, 3, 5, 6, 10, 12},
    }[key_code]
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + row for row in core_zero})
    even = ({2 * row + 2 for row in padding_rows} | {2 * k + 6, 2 * k + 12})
    return zero, even


def shifted_decoration(
        spec: dict, n: int, padding_rows: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    validate_padding(n, padding_rows)
    k = n - 13
    support = tuple(sorted(padding_rows + tuple(k + row for row in spec["base_support"])))
    heavy = tuple(k + row for row in spec["base_heavy_rows"])
    return support, heavy


def block_canonical_padding_rows(area: int) -> tuple[int, ...]:
    require(type(area) is int and area >= 9, area)
    return tuple(range(0, 2 * (area - 9), 2))


def block_replay(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True, exhaustive_outdegree: bool = True,
        check_old_key_separation: bool = False) -> dict:
    """Replay the seven constructed words; never claim an arbitrary-order actual fiber."""
    validate_padding(n, padding_rows)
    k, m = n - 13, len(padding_rows)
    previous_graph = base_incoming_graph()
    previous_target_words = {
        lift_word(n, target["word"], padding_rows)
        for target in previous_graph["targets"]
    }
    require(len(previous_target_words) == 18, (n, padding_rows))
    previous_source_map = collections.defaultdict(list)
    for edge in lifted_incoming_edges(n, padding_rows):
        previous_source_map[edge["source_word"]].append(edge)

    records = []
    for spec in block_member_specs():
        support, heavy = shifted_decoration(spec, n, padding_rows)
        record = decorated_record(n, support, heavy, check_strict_inverse,
                                       include_partition)
        zero, even = block_expected_components(spec["key_code"], n, padding_rows)
        expected_signature = signature_from_components(n, zero, even)
        require(record["area"] == 9 + m and
                record["odd_zero_rows"] == sorted(zero) and
                record["even_descent_positions"] == sorted(even) and
                record["descent_positions"] == expected_signature,
                (n, padding_rows, spec, record, zero, even))
        record.update({
            "member_code": spec["member_code"], "member_kind": spec["member_kind"],
            "pair_rows": list(spec["pair_rows"]) if spec["pair_rows"] else None,
            "key_code": spec["key_code"], "round203_status": spec["round203_status"],
            "base_outdegree": spec["base_outdegree"],
        })
        previous_edges = previous_source_map.get(record["word"], [])
        expected_previous = spec["round203_status"] == "previous_constructed"
        require(len(previous_edges) == int(expected_previous),
                (n, padding_rows, spec["member_code"], len(previous_edges)))
        record["previous_incoming_edge_count"] = len(previous_edges)
        if exhaustive_outdegree:
            legal_rows, blocked_rows, target_hit_rows = [], [], []
            for row in range(n):
                target, reason = augmented_loss_word(n, record["word"], row)
                if target is None:
                    blocked_rows.append({"row": row, "reason": reason})
                    continue
                legal_rows.append(row)
                if target in previous_target_words:
                    target_hit_rows.append(row)
            expected_degree = spec["base_outdegree"] + k - m
            require(len(legal_rows) == expected_degree and
                    len(target_hit_rows) == int(expected_previous),
                    (n, padding_rows, spec["member_code"], legal_rows,
                     target_hit_rows, expected_degree))
            record.update({
                "legal_single_row_outdegree": len(legal_rows),
                "outdegree_formula_base_plus_k_minus_m_verified": True,
                "legal_rows": legal_rows, "blocked_rows": blocked_rows,
                "constructed_sextuple_target_hit_rows": target_hit_rows,
            })
        else:
            record.update({
                "legal_single_row_outdegree": spec["base_outdegree"] + k - m,
                "outdegree_formula_base_plus_k_minus_m_verified": False,
                "outdegree_formula_proved_symbolically_not_replayed_here": True,
            })
        records.append(record)

    require(len({row["word"] for row in records}) == 7, (n, padding_rows))
    grouped = collections.defaultdict(list)
    for record in records:
        grouped[record["key_code"]].append(record)
    require({key: len(grouped[key]) for key in KEY_CODES} ==
            {"sk15": 2, "sk17": 4, "satellite_singleton": 1}, grouped)
    groups = []
    group_signatures = set()
    for key_code in KEY_CODES:
        members = grouped[key_code]
        signatures = {tuple(row["descent_positions"]) for row in members}
        require(len(signatures) == 1, (n, padding_rows, key_code, signatures))
        signature = next(iter(signatures))
        group_signatures.add(signature)
        require(source_padding_from_signature(n, signature) == padding_rows,
                (n, padding_rows, key_code, signature))
        groups.append({
            "key_code": key_code, "descent_positions": list(signature),
            "member_codes": [row["member_code"] for row in members],
            "constructed_words": [row["word"] for row in members],
            "constructed_word_count": len(members),
            "previous_constructed_word_count": sum(
                row["round203_status"] == "previous_constructed" for row in members),
            "extra_actual_sk17_word_count": sum(
                row["round203_status"] == "extra_actual_sk17" for row in members),
            "new_singleton_satellite_word_count": sum(
                row["round203_status"] == "new_singleton_satellite" for row in members),
            "legal_outdegree_per_constructed_word": (
                members[0]["legal_single_row_outdegree"] if exhaustive_outdegree else
                members[0]["base_outdegree"] + k - m),
            "outdegree_exhaustively_replayed": exhaustive_outdegree,
            "actual_global_fiber_size_claimed_for_arbitrary_order": False,
        })
    require(len(group_signatures) == 3, (n, padding_rows))
    singleton_signature = tuple(groups[-1]["descent_positions"])
    previous_core_signatures = {
        lift_signature(n, row["descent_positions"], padding_rows)
        for row in previous_graph["source_keys"]
    }
    require(len(previous_core_signatures) == 40 and
            singleton_signature not in previous_core_signatures,
            (n, padding_rows, singleton_signature))
    old_batch_count = None
    if check_old_key_separation:
        old_batches = old_constructed_key_batches(n, 9 + m, include_seeds=True)
        old_signatures = {tuple(row["descent_positions"]) for row in old_batches}
        require(group_signatures.isdisjoint(old_signatures),
                (n, padding_rows, group_signatures & old_signatures))
        old_batch_count = len(old_batches)

    total_outdegree = sum(row["legal_single_row_outdegree"] for row in records)
    expected_total = 59 + 7 * (k - m)
    require(total_outdegree == expected_total,
            (n, padding_rows, total_outdegree, expected_total))
    target_edge_count = (sum(len(row["constructed_sextuple_target_hit_rows"])
                             for row in records) if exhaustive_outdegree else 4)
    return {
        "order": n, "padding_rows": list(padding_rows), "added_corner_count": m,
        "source_area": 9 + m, "shift_k": k,
        "constructed_word_count": 7, "constructed_key_count": 3,
        "key_cardinalities": {"sk15": 2, "sk17": 4, "satellite_singleton": 1},
        "previous_constructed_word_count": 4,
        "extra_actual_sk17_word_count": 2, "new_singleton_satellite_word_count": 1,
        "new_key_count_relative_to_round203_core": 1,
        "net_actual_deficit_increment_over_round203": 2,
        "singleton_net_deficit_increment": 0,
        "strict_inverse_checked": check_strict_inverse,
        "outdegree_exhaustively_replayed": exhaustive_outdegree,
        "total_constructed_outdegree": total_outdegree,
        "expected_total_outdegree_formula_59_plus_7k_minus_7m": expected_total,
        "edges_into_constructed_three_sextuple_targets": target_edge_count,
        "edges_into_other_targets": total_outdegree - target_edge_count,
        "only_four_previous_edges_enter_constructed_targets": target_edge_count == 4,
        "old_output_and_seed_batch_count": old_batch_count,
        "all_three_keys_disjoint_from_old_outputs_and_seeds": (
            True if check_old_key_separation else None),
        "source_padding_recovered_from_each_key": True,
        "members": records, "key_groups": groups,
        "actual_global_fibers_enumerated_for_arbitrary_order": False,
    }


def base_block_system() -> dict:
    result = block_replay(13, (), True, True, True, True)
    graph = base_incoming_graph()
    by_code = {row["source_key_code"]: row for row in graph["source_keys"]}
    groups = {row["key_code"]: row for row in result["key_groups"]}
    for code in ("sk15", "sk17"):
        require(groups[code]["descent_positions"] == by_code[code]["descent_positions"],
                (code, groups[code], by_code[code]))
    require(sorted(groups["sk15"]["constructed_words"]) ==
            sorted(by_code["sk15"]["constructed_words"]),
            (groups["sk15"], by_code["sk15"]))
    previous_sk17 = sorted(row["word"] for row in result["members"]
                           if row["key_code"] == "sk17" and
                           row["round203_status"] == "previous_constructed")
    extra_sk17 = sorted(row["word"] for row in result["members"]
                        if row["round203_status"] == "extra_actual_sk17")
    require(previous_sk17 == sorted(by_code["sk17"]["constructed_words"]) and
            len(extra_sk17) == 2 and
            not set(extra_sk17) & set(by_code["sk17"]["constructed_words"]),
            (previous_sk17, extra_sk17, by_code["sk17"]))
    singleton = next(row for row in result["members"]
                     if row["key_code"] == "satellite_singleton")
    certificate = symbolic_separation_certificate(
        [{"source_key_code": "satellite_singleton",
          "descent_positions": singleton["descent_positions"]}],
        old_family_invariants())
    require(certificate[0]["initial_old_candidates_after_O_C_H14"] == [], certificate)
    result.update({
        "round203_sk15_word_set_reproduced_exactly": True,
        "round203_sk17_two_constructed_words_reproduced_exactly": True,
        "two_extra_sk17_words_are_new_actual_members_not_previous_sources": True,
        "singleton_satellite_symbolic_old_key_certificate": certificate,
        "base_constructed_outdegrees": {"sk15": 9, "sk17": 8, "satellite_singleton": 9},
        "base_total_outdegree": 59,
        "base_edges_into_constructed_targets": 4,
        "base_edges_into_other_targets": 55,
    })
    return result


def lifted_replays() -> list[dict]:
    records = []
    for n in REPLAY_ORDERS:
        for added in range(REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in confluence_padding_choices(n, added):
                records.append(block_replay(
                    n, choice, check_strict_inverse=True, include_partition=False,
                    exhaustive_outdegree=True, check_old_key_separation=True))
    require(len(records) == EXPECTED_REPLAY_COUNT, len(records))
    return records


def block_minimal_area_replays() -> list[dict]:
    records = []
    for area in MINIMAL_AREAS:
        n = 2 * area - 5
        padding = block_canonical_padding_rows(area)
        validate_padding(n, padding)
        record = block_replay(n, padding, True, True, True, False)
        record["minimal_order_for_source_area"] = True
        records.append(record)
    return records


def block_high_order_replays() -> list[dict]:
    records = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            padding = block_canonical_padding_rows(area)
            validate_padding(n, padding)
            record = block_replay(n, padding, False, False, False, False)
            record.update({
                "selected_high_order_representative_only": True,
                "full_area_fiber_enumerated": False,
                "strict_partition_inverse_replayed": False,
                "outdegree_exhaustively_replayed": False,
            })
            records.append(record)
    return records


def exact_order_thirteen_block_census() -> dict:
    """A separate finite census: the seven constructed words are exact at order thirteen."""
    constructed = base_block_system()
    expected_by_signature = {
        tuple(group["descent_positions"]): group for group in constructed["key_groups"]
    }
    require(len(expected_by_signature) == 3, expected_by_signature)
    actual_words = collections.defaultdict(list)
    area_nine_counts = collections.Counter()
    words = shifted_ballot_words(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        if independent_area(word) != 9:
            continue
        signature = tuple(path_record(word)["descent_positions"])
        area_nine_counts[signature] += 1
        if signature in expected_by_signature:
            actual_words[signature].append(word)
    histogram = tuple(sorted(collections.Counter(area_nine_counts.values()).items()))
    require((sum(area_nine_counts.values()), len(area_nine_counts), histogram) ==
            (EXPECTED_AREA_NINE_PATH_COUNT, EXPECTED_AREA_NINE_KEY_COUNT,
             EXPECTED_AREA_NINE_HISTOGRAM),
            (sum(area_nine_counts.values()), len(area_nine_counts), histogram))
    fiber_rows = []
    for signature, group in sorted(expected_by_signature.items()):
        expected = sorted(group["constructed_words"])
        actual = sorted(actual_words[signature])
        require(actual == expected, (group["key_code"], actual, expected))
        fiber_rows.append({
            "key_code": group["key_code"], "descent_positions": list(signature),
            "constructed_words": expected, "actual_words": actual,
            "actual_global_fiber_size": len(actual),
            "constructed_word_set_saturated_at_order_thirteen": True,
            "exact_for_order_thirteen_only": True,
        })
    require([row["actual_global_fiber_size"] for row in fiber_rows] == [2, 4, 1] or
            sorted(row["actual_global_fiber_size"] for row in fiber_rows) == [1, 2, 4],
            fiber_rows)
    return {
        "order": 13, "complete_path_enumeration_performed": True,
        "all_shifted_ballot_paths_at_order": len(words),
        "area_nine_path_count": sum(area_nine_counts.values()),
        "area_nine_different_key_count": len(area_nine_counts),
        "area_nine_key_deficit": sum(area_nine_counts.values()) - len(area_nine_counts),
        "area_nine_fiber_size_histogram": [
            {"fiber_size": size, "key_count": count} for size, count in histogram],
        "area_nine_maximum_actual_fiber_size": max(area_nine_counts.values()),
        "three_key_actual_fibers": fiber_rows,
        "actual_union_word_count": sum(len(row["actual_words"]) for row in fiber_rows),
        "constructed_union_word_count": 7,
        "seven_constructed_words_exactly_equal_three_actual_fiber_union": True,
        "sk15_actual_fiber_size": 2, "sk17_actual_fiber_size": 4,
        "satellite_singleton_actual_fiber_size": 1,
        "arbitrary_order_actual_saturation_claimed": False,
        "area_nine_arbitrary_order_complete_classification_claimed": False,
    }


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    collision = b + t + q + u + 3 * v + 29 * w
    old_deficit = b + 2 * t + 3 * q + 4 * u + 15 * v + 52 * w
    new_deficit = b + 2 * t + 3 * q + 4 * u + 15 * v + 54 * w
    require(new_deficit - old_deficit == 2 * w, (n, area, bounds))
    return {
        "order": n, "area": area, **bounds,
        "collision_key_lower_bound_unchanged_from_round203": collision,
        "round203_deficit_lower_bound": old_deficit,
        "extra_sk17_actual_deficit_increment": 2 * w,
        "singleton_satellite_net_deficit_increment": 0,
        "improved_deficit_lower_bound": new_deficit,
        "deficit_coefficient_before": 52, "deficit_coefficient_after": 54,
        "actual_fiber_cardinalities_are_lower_bounds_not_exact_arbitrary_order_sizes": True,
    }


def lower_bound_replays() -> list[dict]:
    records = []
    for n in REPLAY_ORDERS:
        for added in range(REPLAY_MAX_ADDED_CORNERS + 1):
            area = 9 + added
            record = improved_lower_bound(n, area)
            record["padding_cells_in_replay_section"] = len(
                confluence_padding_choices(n, added))
            require(record["w"] == record["padding_cells_in_replay_section"],
                    (n, area, record))
            records.append(record)
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = improved_lower_bound(n, area)
            record["padding_cells_in_replay_section"] = source_bound(n, area)
            records.append(record)
    base_record = improved_lower_bound(13, 9)
    require(base_record["collision_key_lower_bound_unchanged_from_round203"] == 32 and
            base_record["round203_deficit_lower_bound"] == 62 and
            base_record["improved_deficit_lower_bound"] == 64, base_record)
    return records


def arbitrary_order_theorem() -> dict:
    base_result = base_block_system()
    return {
        "seven_word_three_key_decoding": (
            "Choose two of the four double-heavy rows {3,6,8,10}; each heavy row r "
            "contributes losses (r,2),(r+1,1), over the common ordinary rows {2,5,12}. "
            "All six pairs are strict and legal. Pair (3,6) and the terminal triple-heavy "
            "word with support {2,5,8,9,10,11} and heavy rows {8,9,10} form sk15. "
            "Pairs (3,8),(6,8),(6,10),(8,10) form sk17. Pair (3,10) is a separate singleton"
        ),
        "symbolic_components": (
            "After k=n-13 shifts and padding F, all three keys have core even descents "
            "{2k+6,2k+12} and padding evens {2r+2:r in F}. Their core zero sets are "
            "{2,3,5,6,8,12}, {2,3,5,6,8,10,12}, and {2,3,5,6,10,12}, shifted by k. "
            "Thus the three keys are distinct, and low even descents recover F"
        ),
        "arbitrary_order_sk17_lower_bound": (
            "The four constructed sk17 words remain pairwise distinct and share one key "
            "for every n>=13 and every legal padding. Only two were in the Round-203 "
            "constructed source set, so the actual sk17 fiber has at least four words. "
            "No arbitrary-order upper bound or saturation is asserted"
        ),
        "singleton_separation": (
            "The satellite pair (3,10) is not one of the 40 Round-203 core keys. Its "
            "base symbolic invariant (O,C,H14)=(7,2,empty) has no old-family candidate, "
            "so it is also disjoint from every old output and seed key for arbitrary n "
            "and padding. It contributes one new word and one new key, hence zero deficit"
        ),
        "outdegree_and_target_avoidance": (
            "At order thirteen the constructed outdegrees are 9 for each sk15 word, 8 "
            "for each sk17 word and 9 for the singleton. NE-suspension adds k legal low "
            "rows and each padding row adds one strict-decrease block, so every "
            "constructed outdegree is base_outdegree+k-m. The total is 59+7(k-m). "
            "Membership in the exact Round-203 incoming source set leaves exactly four "
            "pre-existing edges into the eighteen constructed sextuple targets; every "
            "edge from the two extra sk17 words and from the singleton misses those targets"
        ),
        "deficit_improvement": (
            "For each of w_a=v_{a+1} padding cells, two extra actual words enter the "
            "existing sk17 key and increase sum(f-1) by two. The new singleton adds "
            "one path and one key and cancels. Hence the collision-key coefficient "
            "stays 29 while the source-deficit coefficient rises from 52 to 54"
        ),
        "improved_formulas": (
            "c_a(n)>=b_a+t_a+q_a+u_a+3v_a+29v_{a+1}; "
            "P_a(n)-K_a(n)>=b_a+2t_a+3q_a+4u_a+15v_a+54v_{a+1}. "
            "At n=13,a=9 the bounds are 32 collision keys and deficit 64, replacing "
            "only the old deficit bound 62"
        ),
        "finite_census_boundary": (
            "A separate complete order-thirteen area-nine census proves that the three "
            "actual fibers have exactly 2,4,1 words and their union is exactly these "
            "seven constructed words. This is not an arbitrary-order saturation claim"
        ),
        "singleton_symbolic_certificate":
            base_result["singleton_satellite_symbolic_old_key_certificate"],
        "general_actual_sk15_sk17_or_satellite_saturation_claimed": False,
        "other_target_keys_classified": False,
        "general_actual_target_fiber_saturation_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 204, "section": 210, "date": "2026-12-08",
        "title": "The sk17 double-heavy pair system and actual deficit transport",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "six legal pairs from four double-heavy rows, one terminal triple-heavy "
            "word, their 2+4+1 parity-key decomposition, and strict-loss outdegree blocks"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "packaging_deferred_until_after_round_205": True,
    }


def build_analysis() -> dict:
    base_result = base_block_system()
    replays = lifted_replays()
    minimal = block_minimal_area_replays()
    high = block_high_order_replays()
    bounds = lower_bound_replays()
    census = exact_order_thirteen_block_census()
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "order_thirteen_seven_word_block_system": base_result,
        "lifted_block_replays": replays,
        "minimal_order_source_area_replays": minimal,
        "high_order_selected_replays": high,
        "improved_lower_bound_replays": bounds,
        "order_thirteen_exact_block_census": census,
        "summary": {
            "constructed_word_count": 7, "constructed_key_count": 3,
            "key_cardinalities": {"sk15": 2, "sk17": 4, "satellite_singleton": 1},
            "previous_constructed_word_count": 4,
            "extra_actual_sk17_word_count": 2, "new_singleton_satellite_word_count": 1,
            "net_actual_deficit_increment_per_padding_cell": 2,
            "base_total_outdegree": 59,
            "base_edges_into_constructed_targets": 4,
            "base_edges_into_other_targets": 55,
            "lifted_replay_count": len(replays),
            "minimal_order_replay_count": len(minimal), "high_order_replay_count": len(high),
            "strict_inverse_and_outdegree_replay_count": len(replays) + len(minimal),
            "old_key_separation_replay_count": len(replays),
            "old_output_and_seed_batches_checked": sum(
                row["old_output_and_seed_batch_count"] for row in replays),
            "lower_bound_replay_count": len(bounds),
            "collision_key_coefficient_unchanged": 29,
            "deficit_coefficient_before": 52, "deficit_coefficient_after": 54,
            "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
            "exact_order_thirteen_three_key_sizes": {"sk15": 2, "sk17": 4,
                                                       "satellite_singleton": 1},
            "seven_words_exactly_saturate_three_keys_at_order_thirteen": True,
            "general_actual_source_saturation_claimed": False,
            "general_actual_target_saturation_claimed": False,
            "other_target_keys_classified": False,
            "area_nine_arbitrary_order_classification_claimed": False,
            "area_ten_arbitrary_order_classification_claimed": False,
            "saved_target_coefficients_used": False, "solver_used": False,
            "natural_area_partner_constructed": False, "natural_area_partner_excluded": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }



# ROUND205_INDEPENDENT_ALIASES
import copy
import hashlib
enumerate_all_words = shifted_ballot_words
word_area = independent_area

REPLAY_ORDERS = tuple(range(13, 21))
REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREAS = tuple(range(10, 22))
HIGH_ORDER_CASES = (
    (50, (10, 11, 12, 13, 20, 25)),
    (1000, (10, 11, 12, 13, 25, 100)),
)
EXPECTED_REPLAY_COUNT = 54
EXPECTED_ORDER_THIRTEEN_PATH_COUNT = 10400600
EXPECTED_AREA_TEN_PATH_COUNT = 24147
EXPECTED_AREA_TEN_KEY_COUNT = 19892
EXPECTED_AREA_TEN_HISTOGRAM = ((1, 16390), (2, 2906), (3, 474),
                               (4, 90), (5, 29), (6, 3))
EXPECTED_TARGET_HISTOGRAM = ((1, 19), (2, 6), (3, 6), (4, 2))
EXPECTED_INCOMING_HISTOGRAM = ((1, 19), (2, 8), (3, 4), (4, 2))
EXPECTED_TARGET_KEY_SIGNATURES = (
    (1, 3, 6, 8, 12, 15, 19, 21, 23),
    (1, 3, 6, 8, 12, 15, 19, 23),
    (1, 3, 6, 9, 11, 15, 17, 19, 23),
    (1, 3, 6, 9, 11, 15, 19, 21, 23),
    (1, 3, 6, 9, 11, 15, 19, 23),
    (1, 3, 6, 9, 12, 14, 17, 19, 23),
    (1, 3, 6, 9, 12, 14, 19, 21, 23),
    (1, 3, 6, 9, 12, 14, 19, 23),
    (1, 3, 6, 9, 12, 15, 17, 19, 23),
    (1, 3, 6, 9, 12, 15, 17, 19, 23, 25),
    (1, 3, 6, 9, 12, 15, 17, 20, 23),
    (1, 3, 6, 9, 12, 15, 18, 21, 23),
    (1, 3, 6, 9, 12, 15, 18, 23),
    (1, 3, 6, 9, 12, 15, 19, 21, 23),
    (1, 3, 6, 9, 12, 15, 19, 21, 24),
    (1, 3, 6, 9, 12, 15, 19, 23, 25),
    (1, 3, 6, 9, 12, 15, 19, 24),
    (1, 3, 6, 9, 12, 15, 20, 23),
    (1, 3, 6, 9, 12, 16, 19, 21, 23),
    (1, 3, 6, 9, 12, 16, 19, 23),
    (1, 3, 6, 9, 13, 15, 19, 21, 23),
    (1, 3, 6, 9, 13, 15, 19, 23),
    (1, 3, 6, 10, 12, 15, 19, 21, 23),
    (1, 3, 6, 10, 12, 15, 19, 23),
    (1, 3, 7, 9, 12, 15, 17, 19, 23),
    (1, 3, 7, 9, 12, 15, 19, 21, 23),
    (1, 3, 7, 9, 12, 15, 19, 23),
    (1, 4, 6, 9, 12, 15, 17, 19, 23),
    (1, 4, 6, 9, 12, 15, 19, 21, 23),
    (1, 4, 6, 9, 12, 15, 19, 23),
    (2, 6, 9, 12, 15, 17, 19, 23),
    (2, 6, 9, 12, 15, 19, 21, 23),
    (2, 6, 9, 12, 15, 19, 23),
)
EXPECTED_UNHIT_ACTUAL_WORDS = (
    "NENENNEENENENNNEEENENNNENN",
    "NENENNEENENENNNEENNEENNEEE",
    "NENENNENNEEENENENNNEENNEEE",
)
EXPECTED_DUPLICATE_TARGET_WORD = "NENENNEENENNEENENNNENENEEN"


@functools.lru_cache(maxsize=1)
def base_other_target_system() -> dict:
    """Mechanically rebuild all 55 non-target outedges and their 33 key groups."""
    sources = base_block_system()
    constructed_targets = {row["word"] for row in base_target_records()}
    require(len(constructed_targets) == 18, constructed_targets)
    edges = []
    for member in sources["members"]:
        for row in member["legal_rows"]:
            target, reason = augmented_loss_word(13, member["word"], row)
            require(target is not None and reason == "legal", (member, row, reason))
            if target in constructed_targets:
                continue
            actual = path_record(target)
            require(actual["area"] == 10, (member, row, target, actual))
            edges.append({
                "edge_code": member["member_code"] + f":row{row:02d}",
                "source_member": member["member_code"],
                "source_key_code": member["key_code"],
                "source_status": member["round203_status"],
                "source_word": member["word"], "row": row,
                "target_word": target,
                "target_signature": actual["descent_positions"],
            })
    require(len(edges) == 55, len(edges))
    require(len({row["edge_code"] for row in edges}) == 55, edges)
    require(len({(row["source_word"], row["row"], row["target_word"])
                 for row in edges}) == 55, "duplicate edge")
    require(collections.Counter(
        row["source_status"] == "previous_constructed" for row in edges
    ) == {True: 30, False: 25}, edges)
    grouped = collections.defaultdict(list)
    for edge in edges:
        grouped[tuple(edge["target_signature"])].append(edge)
    require(tuple(sorted(grouped)) == EXPECTED_TARGET_KEY_SIGNATURES, sorted(grouped))
    keys = []
    for index, target_signature in enumerate(sorted(grouped), 1):
        incident = sorted(grouped[target_signature], key=lambda row: row["edge_code"])
        words = sorted({row["target_word"] for row in incident})
        for edge in incident:
            edge["target_key_code"] = f"ot{index:02d}"
        keys.append({
            "target_key_code": f"ot{index:02d}",
            "descent_positions": list(target_signature),
            "incoming_edges": incident,
            "incoming_edge_count": len(incident),
            "incoming_source_count": len({row["source_word"] for row in incident}),
            "previous_source_edge_count": sum(
                row["source_status"] == "previous_constructed" for row in incident),
            "new_source_edge_count": sum(
                row["source_status"] != "previous_constructed" for row in incident),
            "constructed_target_words": words,
            "constructed_target_word_count": len(words),
            "edge_minus_distinct_word_count": len(incident) - len(words),
        })
    incoming_histogram = tuple(sorted(collections.Counter(
        row["incoming_edge_count"] for row in keys).items()))
    require(incoming_histogram == EXPECTED_INCOMING_HISTOGRAM, incoming_histogram)
    target_word_counts = collections.Counter(row["target_word"] for row in edges)
    duplicate_rows = []
    for key in keys:
        for word in key["constructed_target_words"]:
            if target_word_counts[word] > 1:
                duplicate_rows.append({
                    "target_key_code": key["target_key_code"], "target_word": word,
                    "incoming_edge_count": target_word_counts[word],
                    "edge_codes": [row["edge_code"] for row in key["incoming_edges"]
                                   if row["target_word"] == word],
                })
    require(len(duplicate_rows) == 1 and
            duplicate_rows[0]["target_key_code"] == "ot14" and
            duplicate_rows[0]["target_word"] == EXPECTED_DUPLICATE_TARGET_WORD and
            duplicate_rows[0]["incoming_edge_count"] == 2, duplicate_rows)
    return {
        "order": 13, "source_area": 9, "target_area": 10,
        "source_word_count": 7, "source_key_count": 3,
        "total_source_outdegree": 59,
        "edges_into_eighteen_constructed_sextuple_targets": 4,
        "other_target_edges": edges, "other_target_edge_count": 55,
        "previous_constructed_source_other_edge_count": 30,
        "three_new_source_other_edge_count": 25,
        "distinct_constructed_target_word_count": len(target_word_counts),
        "target_keys": keys, "target_key_count": len(keys),
        "incoming_edges_per_key_histogram": [
            {"incoming_edge_count": size, "key_count": count}
            for size, count in incoming_histogram],
        "duplicate_constructed_target_word_rows": duplicate_rows,
        "edge_count_is_not_actual_fiber_size": True,
        "actual_fibers_enumerated_here": False,
    }


@functools.lru_cache(maxsize=1)
def exact_order_thirteen_other_target_census() -> dict:
    """Complete finite census; its exact fiber sizes are not arbitrary-order claims."""
    constructed = base_other_target_system()
    expected = {tuple(row["descent_positions"]): row for row in constructed["target_keys"]}
    actual_words = collections.defaultdict(list)
    area_ten_counts = collections.Counter()
    words = enumerate_all_words(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        if word_area(word) != 10:
            continue
        target_signature = tuple(path_record(word)["descent_positions"])
        area_ten_counts[target_signature] += 1
        if target_signature in expected:
            actual_words[target_signature].append(word)
    histogram = tuple(sorted(collections.Counter(area_ten_counts.values()).items()))
    require((sum(area_ten_counts.values()), len(area_ten_counts), histogram) ==
            (EXPECTED_AREA_TEN_PATH_COUNT, EXPECTED_AREA_TEN_KEY_COUNT,
             EXPECTED_AREA_TEN_HISTOGRAM),
            (sum(area_ten_counts.values()), len(area_ten_counts), histogram))
    fibers = []
    for key in constructed["target_keys"]:
        target_signature = tuple(key["descent_positions"])
        actual = sorted(actual_words[target_signature])
        constructed_words = key["constructed_target_words"]
        require(actual and set(constructed_words) <= set(actual),
                (key["target_key_code"], actual, constructed_words))
        unhit = sorted(set(actual) - set(constructed_words))
        fibers.append({
            "target_key_code": key["target_key_code"],
            "descent_positions": key["descent_positions"],
            "incoming_edge_count": key["incoming_edge_count"],
            "constructed_target_words": constructed_words,
            "constructed_target_word_count": len(constructed_words),
            "actual_words": actual, "actual_global_fiber_size": len(actual),
            "actual_key_deficit": len(actual) - 1,
            "is_actual_collision_key": len(actual) >= 2,
            "unhit_actual_words": unhit, "unhit_actual_word_count": len(unhit),
            "all_constructed_target_words_belong_to_actual_fiber": True,
            "exact_for_order_thirteen_only": True,
        })
    target_histogram = tuple(sorted(collections.Counter(
        row["actual_global_fiber_size"] for row in fibers).items()))
    require(target_histogram == EXPECTED_TARGET_HISTOGRAM, target_histogram)
    unhit_words = tuple(sorted(word for row in fibers for word in row["unhit_actual_words"]))
    require(unhit_words == EXPECTED_UNHIT_ACTUAL_WORDS, unhit_words)
    require(sum(row["actual_global_fiber_size"] for row in fibers) == 57, fibers)
    require(sum(row["actual_key_deficit"] for row in fibers) == 24, fibers)
    return {
        "order": 13, "complete_path_enumeration_performed": True,
        "all_shifted_ballot_paths_at_order": len(words),
        "area_ten_path_count": sum(area_ten_counts.values()),
        "area_ten_different_key_count": len(area_ten_counts),
        "area_ten_key_deficit": sum(area_ten_counts.values()) - len(area_ten_counts),
        "area_ten_fiber_size_histogram": [
            {"fiber_size": size, "key_count": count} for size, count in histogram],
        "area_ten_maximum_actual_fiber_size": max(area_ten_counts.values()),
        "target_key_fibers": fibers,
        "target_actual_fiber_size_histogram": [
            {"fiber_size": size, "key_count": count}
            for size, count in target_histogram],
        "target_actual_word_count": 57,
        "target_actual_collision_key_count": 14,
        "target_actual_key_deficit": 24,
        "constructed_target_word_count": 54,
        "constructed_words_outside_actual_fibers": 0,
        "unhit_actual_words": list(unhit_words), "unhit_actual_word_count": 3,
        "actual_word_count_minus_constructed_word_count": 3,
        "arbitrary_order_actual_saturation_claimed": False,
        "area_ten_arbitrary_order_complete_classification_claimed": False,
    }


@functools.lru_cache(maxsize=1)
def base_target_fiber_system() -> dict:
    result = copy.deepcopy(base_other_target_system())
    census = exact_order_thirteen_other_target_census()
    by_code = {row["target_key_code"]: row for row in census["target_key_fibers"]}
    for key in result["target_keys"]:
        fiber = by_code[key["target_key_code"]]
        for field in ("actual_words", "actual_global_fiber_size", "actual_key_deficit",
                      "is_actual_collision_key", "unhit_actual_words",
                      "unhit_actual_word_count"):
            key[field] = fiber[field]
    result["actual_fibers_enumerated_here"] = True
    result["actual_fibers_exact_at_order_thirteen_only"] = True
    return result


@functools.lru_cache(maxsize=1)
def other_source_keys_41() -> tuple[dict, ...]:
    graph = base_incoming_graph()
    rows = [{"source_key_code": row["source_key_code"],
             "descent_positions": row["descent_positions"]}
            for row in graph["source_keys"]]
    satellite = next(row for row in base_block_system()["key_groups"]
                     if row["key_code"] == "satellite_singleton")
    rows.append({"source_key_code": "satellite_singleton",
                 "descent_positions": satellite["descent_positions"]})
    require(len(rows) == 41 and len({tuple(row["descent_positions"])
                                    for row in rows}) == 41, rows)
    return tuple(rows)


@functools.lru_cache(maxsize=1)
def old_target_key_certificates() -> tuple[dict, ...]:
    """Exclude old outputs/seeds without misapplying the older H2-only interface."""
    grouped = collections.defaultdict(list)
    for old in old_family_invariants():
        grouped[(old["odd_constant_O"], old["even_constant_C"],
                 tuple(old["high_tail_above_14"]))].append(old)
    certificates = []
    for key in base_other_target_system()["target_keys"]:
        invariant = source_base_invariants(tuple(key["descent_positions"]))
        triple = (invariant["odd_constant_O"], invariant["even_constant_C"],
                  tuple(invariant["high_tail_above_14"]))
        candidates = grouped.get(triple, [])
        eliminations = []
        for old in candidates:
            if old["medium_tail_above_2"] is not None:
                require(old["medium_tail_above_2"] != invariant["medium_tail_above_2"],
                        (key["target_key_code"], old, invariant))
                eliminations.append({
                    "family_code": old["family_code"],
                    "reason": "fixed_H2_tail_differs",
                    "old_H2": old["medium_tail_above_2"],
                    "target_H2": invariant["medium_tail_above_2"],
                })
            else:
                # quadruple_output has mandatory core offsets 8,18 relative to k=n-13;
                # its variable padding can only add offsets <=4.  The unique candidate
                # ot13 has H2={6,12,18}, so mandatory offset 8 is impossible.
                require(old["family_code"] == "quadruple_output" and
                        old["maximum_padding_even_offset"] == 4 and
                        key["target_key_code"] == "ot13" and
                        invariant["medium_tail_above_2"] == [6, 12, 18] and
                        8 not in invariant["medium_tail_above_2"],
                        (key["target_key_code"], old, invariant))
                eliminations.append({
                    "family_code": old["family_code"],
                    "reason": "mandatory_old_even_offset_8_absent_from_target_H2",
                    "old_mandatory_core_offsets_above_2": [8, 18],
                    "old_maximum_variable_padding_offset": 4,
                    "target_H2": invariant["medium_tail_above_2"],
                })
        certificates.append({
            "target_key_code": key["target_key_code"], **invariant,
            "initial_old_candidates_after_O_C_H14": [
                row["family_code"] for row in candidates],
            "candidate_eliminations": eliminations,
            "all_initial_candidates_eliminated": True,
            "separated_from_old_family_codes": [row["family_code"] for row in candidates],
        })
    require(len(certificates) == 33 and
            sum(bool(row["initial_old_candidates_after_O_C_H14"])
                for row in certificates) == 1 and
            certificates[12]["initial_old_candidates_after_O_C_H14"] ==
            ["quadruple_output"], certificates)
    return tuple(certificates)


@functools.lru_cache(maxsize=1)
def cross_source_key_certificates() -> tuple[dict, ...]:
    """Compare target padding m with source padding m+1, then use position 2k+2."""
    certificates = []
    for key in base_other_target_system()["target_keys"]:
        target = source_base_invariants(tuple(key["descent_positions"]))
        candidates = []
        for source in other_source_keys_41():
            invariant = source_base_invariants(tuple(source["descent_positions"]))
            if (invariant["odd_constant_O"] == target["odd_constant_O"] + 2 and
                    invariant["even_constant_C"] == target["even_constant_C"] - 1 and
                    invariant["high_tail_above_14"] == target["high_tail_above_14"] and
                    invariant["medium_tail_above_2"] == target["medium_tail_above_2"]):
                candidates.append({"source_key_code": source["source_key_code"],
                                   **invariant})
        eliminations = []
        for source in candidates:
            source_row = next(row for row in other_source_keys_41()
                              if row["source_key_code"] == source["source_key_code"])
            target_has_two = 2 in key["descent_positions"]
            source_has_two = 2 in source_row["descent_positions"]
            require(target_has_two and not source_has_two,
                    (key["target_key_code"], source, target_has_two, source_has_two))
            eliminations.append({
                "source_key_code": source["source_key_code"],
                "reason": "target_base_even_2_lifts_to_2k+2_but_source_padding_stops_at_2k-2",
                "target_base_contains_even_2": target_has_two,
                "source_base_contains_even_2": source_has_two,
            })
        certificates.append({
            "target_key_code": key["target_key_code"],
            "target_invariants": target,
            "required_source_invariant_relation": {
                "odd_constant_O": target["odd_constant_O"] + 2,
                "even_constant_C": target["even_constant_C"] - 1,
                "high_tail_above_14": target["high_tail_above_14"],
                "medium_tail_above_2": target["medium_tail_above_2"],
            },
            "initial_source_candidates_after_padding_adjustment": [
                row["source_key_code"] for row in candidates],
            "candidate_eliminations": eliminations,
            "all_initial_candidates_eliminated": True,
        })
    expected = {
        "ot31": ["sk15", "satellite_singleton"],
        "ot32": ["sk15", "satellite_singleton"],
        "ot33": ["sk14", "sk17"],
    }
    actual = {row["target_key_code"]:
              row["initial_source_candidates_after_padding_adjustment"]
              for row in certificates
              if row["initial_source_candidates_after_padding_adjustment"]}
    require(actual == expected, actual)
    return tuple(certificates)


def target_canonical_padding_rows(area: int) -> tuple[int, ...]:
    require(type(area) is int and area >= 10, area)
    return tuple(range(0, 2 * (area - 10), 2))


def target_replay(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        exhaustive_edges: bool = True, check_old_key_separation: bool = False,
        check_cross_source_separation: bool = False, include_words: bool = True) -> dict:
    """Lift 57 actual representatives and optionally replay the 55 core edges."""
    validate_padding(n, padding_rows)
    k, m = n - 13, len(padding_rows)
    area = 10 + m
    base_result = base_target_fiber_system()
    lifted_edges = []
    if exhaustive_edges:
        for edge in base_result["other_target_edges"]:
            source = lift_word(n, edge["source_word"], padding_rows)
            target = lift_word(n, edge["target_word"], padding_rows)
            row = k + edge["row"]
            actual, reason = augmented_loss_word(n, source, row)
            require(actual == target and reason == "legal",
                    (n, padding_rows, edge, actual, reason))
            actual_record = path_record(target)
            require(actual_record["area"] == area and
                    tuple(actual_record["descent_positions"]) == lift_signature(
                        n, edge["target_signature"], padding_rows),
                    (n, padding_rows, edge, actual_record))
            lifted_edges.append({
                "base_edge_code": edge["edge_code"],
                "target_key_code": edge["target_key_code"],
                "source_member": edge["source_member"], "row": row,
                "source_word": source if include_words else None,
                "target_word": target if include_words else None,
                "source_word_sha256": hashlib.sha256(source.encode("ascii")).hexdigest(),
                "target_word_sha256": hashlib.sha256(target.encode("ascii")).hexdigest(),
                "strict_forward_augmentation_replayed": True,
            })
        require(len(lifted_edges) == 55 and
                len({row["target_word_sha256"] for row in lifted_edges}) == 54,
                (n, padding_rows, len(lifted_edges)))
    key_rows = []
    lifted_signatures = set()
    all_actual_hashes = set()
    for key in base_result["target_keys"]:
        target_signature = lift_signature(n, key["descent_positions"], padding_rows)
        require(source_padding_from_signature(n, target_signature) == padding_rows,
                (n, padding_rows, key["target_key_code"], target_signature))
        actual_words = [lift_word(n, word, padding_rows) for word in key["actual_words"]]
        constructed_words = [lift_word(n, word, padding_rows)
                             for word in key["constructed_target_words"]]
        unhit_words = [lift_word(n, word, padding_rows)
                       for word in key["unhit_actual_words"]]
        require(len(actual_words) == key["actual_global_fiber_size"] and
                len(set(actual_words)) == len(actual_words) and
                set(constructed_words) <= set(actual_words) and
                set(unhit_words) == set(actual_words) - set(constructed_words),
                (n, padding_rows, key["target_key_code"]))
        for word in actual_words:
            actual = path_record(word)
            require(actual["area"] == area and
                    tuple(actual["descent_positions"]) == target_signature,
                    (n, padding_rows, key["target_key_code"], word, actual))
            if check_strict_inverse:
                partition = root_filter_partition(n, word)
                require(path_from_partition(n, partition) == word,
                        (n, padding_rows, key["target_key_code"], word))
        hashes = [hashlib.sha256(word.encode("ascii")).hexdigest() for word in actual_words]
        all_actual_hashes.update(hashes)
        lifted_signatures.add(target_signature)
        key_rows.append({
            "target_key_code": key["target_key_code"],
            "descent_positions": list(target_signature),
            "base_actual_fiber_size_exact_at_order_thirteen":
                key["actual_global_fiber_size"],
            "actual_representative_count": len(actual_words),
            "actual_global_fiber_size_lower_bound": len(actual_words),
            "actual_key_deficit_lower_bound": len(actual_words) - 1,
            "is_actual_collision_key_lower_bound": len(actual_words) >= 2,
            "actual_representative_words": actual_words if include_words else [],
            "actual_representative_word_sha256": hashes,
            "constructed_target_word_count": len(constructed_words),
            "constructed_target_words": constructed_words if include_words else [],
            "constructed_target_word_sha256": [
                hashlib.sha256(word.encode("ascii")).hexdigest()
                for word in constructed_words],
            "unhit_actual_representative_count": len(unhit_words),
            "unhit_actual_representative_words": unhit_words if include_words else [],
            "base_incoming_edge_count": key["incoming_edge_count"],
            "strict_inverse_checked_for_every_actual_representative": check_strict_inverse,
            "actual_global_fiber_enumerated_at_this_order": False,
            "arbitrary_order_saturation_claimed": False,
        })
    require(len(key_rows) == len(lifted_signatures) == 33 and
            len(all_actual_hashes) == 57 and
            sum(row["actual_representative_count"] for row in key_rows) == 57 and
            sum(row["is_actual_collision_key_lower_bound"] for row in key_rows) == 14 and
            sum(row["actual_key_deficit_lower_bound"] for row in key_rows) == 24 and
            sum(row["constructed_target_word_count"] for row in key_rows) == 54 and
            sum(row["unhit_actual_representative_count"] for row in key_rows) == 3,
            (n, padding_rows))
    old_batch_count = None
    if check_old_key_separation:
        old_batches = old_constructed_key_batches(n, area, include_seeds=True)
        old_signatures = {tuple(row["descent_positions"]) for row in old_batches}
        require(lifted_signatures.isdisjoint(old_signatures),
                (n, padding_rows, lifted_signatures & old_signatures))
        old_batch_count = len(old_batches)
    source_padding_cell_count = None
    source_signature_count = None
    if check_cross_source_separation:
        source_signatures = set()
        source_cells = confluence_padding_choices(n, m + 1)
        for source_padding in source_cells:
            for source in other_source_keys_41():
                source_signatures.add(lift_signature(
                    n, source["descent_positions"], source_padding))
        require(len(source_signatures) == 41 * len(source_cells) and
                lifted_signatures.isdisjoint(source_signatures),
                (n, padding_rows, len(source_cells), len(source_signatures),
                 lifted_signatures & source_signatures))
        source_padding_cell_count = len(source_cells)
        source_signature_count = len(source_signatures)
    return {
        "order": n, "padding_rows": list(padding_rows), "added_corner_count": m,
        "shift_k": k, "source_area_of_core_edges": 9 + m, "target_area": area,
        "other_core_edge_count_replayed": len(lifted_edges),
        "other_core_edges": lifted_edges,
        "exhaustive_core_edge_replay": exhaustive_edges,
        "additional_low_row_outgoing_edges_classified": False,
        "target_key_count": 33, "distinct_constructed_target_word_count": 54,
        "actual_representative_word_count": 57,
        "actual_collision_key_lower_bound": 14,
        "actual_key_deficit_lower_bound": 24,
        "unhit_actual_representative_word_count": 3,
        "strict_inverse_checked": check_strict_inverse,
        "words_included": include_words,
        "source_padding_recovered_from_every_target_key": True,
        "old_output_and_seed_batch_count": old_batch_count,
        "all_33_keys_disjoint_from_old_outputs_and_seeds": (
            True if check_old_key_separation else None),
        "cross_source_padding_cell_count": source_padding_cell_count,
        "cross_source_lifted_signature_count": source_signature_count,
        "all_33_keys_disjoint_from_41_shifted_source_keys": (
            True if check_cross_source_separation else None),
        "target_keys": key_rows,
        "actual_global_fibers_enumerated_for_arbitrary_order": False,
        "actual_representatives_give_lower_bounds_only": True,
    }


def lifted_replays() -> list[dict]:
    records = []
    for n in REPLAY_ORDERS:
        for added in range(REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in confluence_padding_choices(n, added):
                records.append(target_replay(
                    n, choice, check_strict_inverse=True, exhaustive_edges=True,
                    check_old_key_separation=True, check_cross_source_separation=True,
                    include_words=False))
    require(len(records) == EXPECTED_REPLAY_COUNT, len(records))
    return records


def minimal_area_replays() -> list[dict]:
    records = []
    for area in MINIMAL_AREAS:
        n = 2 * area - 7
        padding = target_canonical_padding_rows(area)
        validate_padding(n, padding)
        require(residual_bound(n, area) == 1 and
                len(confluence_padding_choices(n, area - 10)) == 1,
                (n, area, padding))
        record = target_replay(
            n, padding, check_strict_inverse=True, exhaustive_edges=True,
            check_old_key_separation=False, check_cross_source_separation=False,
            include_words=True)
        record["minimal_order_for_target_area"] = True
        records.append(record)
    return records


def high_order_replays() -> list[dict]:
    records = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            padding = target_canonical_padding_rows(area)
            validate_padding(n, padding)
            record = target_replay(
                n, padding, check_strict_inverse=False, exhaustive_edges=False,
                check_old_key_separation=False, check_cross_source_separation=False,
                include_words=False)
            record.update({
                "selected_high_order_representative_only": True,
                "full_area_fiber_enumerated": False,
                "strict_partition_inverse_replayed": False,
                "core_edges_symbolically_lifted_not_rerun": True,
                "arithmetic_target_padding_keys": residual_bound(n, area),
            })
            records.append(record)
    return records


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    round204_collision = b + t + q + u + 3 * v + 29 * w
    round204_deficit = b + 2 * t + 3 * q + 4 * u + 15 * v + 54 * w
    collision = round204_collision + 14 * v
    deficit = round204_deficit + 24 * v
    return {
        "order": n, "area": area, **bounds,
        "round204_collision_key_lower_bound": round204_collision,
        "round204_deficit_lower_bound": round204_deficit,
        "other_target_new_actual_key_count_lower_bound": 33 * v,
        "other_target_new_actual_path_count_lower_bound": 57 * v,
        "other_target_new_collision_key_increment": 14 * v,
        "other_target_new_deficit_increment": 24 * v,
        "improved_collision_key_lower_bound": collision,
        "improved_cardinality_weighted_deficit_lower_bound": deficit,
        "v_coefficient_collision_before": 3, "v_coefficient_collision_after": 17,
        "v_coefficient_deficit_before": 15, "v_coefficient_deficit_after": 39,
        "source_v_next_coefficient_collision_unchanged": 29,
        "source_v_next_coefficient_deficit_unchanged": 54,
        "actual_fiber_cardinalities_are_lower_bounds_not_exact_arbitrary_order_sizes": True,
    }


def lower_bound_replays() -> list[dict]:
    records = []
    for n in REPLAY_ORDERS:
        for added in range(REPLAY_MAX_ADDED_CORNERS + 1):
            area = 10 + added
            record = improved_lower_bound(n, area)
            cells = len(confluence_padding_choices(n, added))
            require(record["v"] == cells == residual_bound(n, area),
                    (n, area, record, cells))
            record["target_padding_cells_in_replay_section"] = cells
            record["source_padding_cells_at_same_area"] = record["w"]
            records.append(record)
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = improved_lower_bound(n, area)
            record["target_padding_cells_in_replay_section"] = residual_bound(n, area)
            record["source_padding_cells_at_same_area"] = source_bound(n, area)
            records.append(record)
    base_ten = improved_lower_bound(13, 10)
    require((base_ten["round204_collision_key_lower_bound"],
             base_ten["improved_collision_key_lower_bound"],
             base_ten["round204_deficit_lower_bound"],
             base_ten["improved_cardinality_weighted_deficit_lower_bound"]) ==
            (4, 18, 19, 43), base_ten)
    base_nine = improved_lower_bound(13, 9)
    require((base_nine["round204_collision_key_lower_bound"],
             base_nine["improved_collision_key_lower_bound"],
             base_nine["round204_deficit_lower_bound"],
             base_nine["improved_cardinality_weighted_deficit_lower_bound"]) ==
            (32, 32, 64, 64), base_nine)
    require(len(records) == 52, len(records))
    return records


def arbitrary_order_theorem() -> dict:
    return {
        "base_edge_and_key_grouping": (
            "Among the 59 outedges of the seven-word system, exactly four enter the "
            "eighteen constructed sextuple targets. The other 55 edges hit 54 distinct "
            "words in 33 keys. Incoming multiplicities 1,2,3,4 occur for 19,8,4,2 keys. "
            "At ot14 two edges hit the same word, so edge count is not path count"
        ),
        "actual_representative_lifting": (
            "The separate complete order-thirteen census gives exactly 57 actual words "
            "in the 33 fibers, with size histogram 19,6,6,2 for sizes 1,2,3,4. Lift every "
            "one of these 57 words by NE-suspension and the same nonadjacent padding. "
            "This preserves distinctness, area shift and full descent key, proving at "
            "least 14 collision keys and deficit 24 in every target padding cell. Three "
            "actual words are not hit by the 55 edges and are included among the 57"
        ),
        "padding_recovery": (
            "For n>=13 put k=n-13 and t=|F|. The target area is 10+t. Every lifted "
            "signature has low even descents exactly {2r+2:r in F}, below the shifted "
            "base even positions. Thus F is recovered and different padding cells do "
            "not overlap. Their number is v_a(n)=binomial(n-a-3,a-10) for a>=10 and "
            "n>=2a-7, and zero outside that range"
        ),
        "old_output_and_seed_separation": (
            "Compare base (O,C,H14). Thirty-two target keys have no old candidate. "
            "The only candidate is ot13 versus quadruple_output. That old family has "
            "mandatory shifted even positions 2k+8 and 2k+18 and variable padding "
            "positions at most 2k+4, while ot13 has above-2 offsets {6,12,18}; hence "
            "mandatory 2k+8 cannot occur in ot13. All 33 target keys are new"
        ),
        "cross_source_padding_mismatch": (
            "At the same area a=10+t, the 41 previous source keys use t+1 padding "
            "rows. Equality would force O_s=O_t+2, C_s=C_t-1 and equal H14,H2. Only "
            "ot31/ot32 versus sk15 and satellite_singleton, and ot33 versus sk14 and "
            "sk17 survive. Each such target base signature contains even position 2 "
            "and the candidate source does not. It lifts to 2k+2, whereas source "
            "padding even positions stop at 2k-2, eliminating every candidate"
        ),
        "improved_formulas": (
            "c_a(n)>=b_a+t_a+q_a+u_a+17v_a+29v_{a+1}; "
            "P_a(n)-K_a(n)>=b_a+2t_a+3q_a+4u_a+39v_a+54v_{a+1}. "
            "At n=13,a=10 the extra quintuple term is u=1, so the complete constructive "
            "lower bounds become 18 and 43 instead of 4 and 19; 17 and 39 are the v_a "
            "coefficients, not that cell's totals. At n=13,a=9 they remain 32 and 64"
        ),
        "old_target_key_symbolic_certificates": list(old_target_key_certificates()),
        "cross_source_symbolic_certificates": list(cross_source_key_certificates()),
        "core_edge_classification_scope": (
            "Only the 55 lifted core outedges are grouped. Additional legal low-row "
            "outedges at higher order are not classified by this theorem"
        ),
        "finite_census_boundary": (
            "The exact sizes 19/6/6/2, total 57 and deficit 24 are exact only for the "
            "33 order-thirteen fibers. Their lifts prove arbitrary-order lower bounds; "
            "no general-order actual saturation or area-ten complete classification "
            "is asserted"
        ),
        "general_actual_target_saturation_claimed": False,
        "area_ten_arbitrary_order_complete_classification_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 205, "section": 211, "date": "2026-12-08",
        "title": "Other-target key grouping, actual fibers and the 17/39 lower bounds",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "the target-side outgoing graph of the seven-word system and the complete "
            "actual fibers of its 33 non-constructed target keys"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "update_package_created": False,
        "packaging_requires_independent_note_after_round_205": True,
    }


def build_analysis() -> dict:
    base_result = base_other_target_system()
    census = exact_order_thirteen_other_target_census()
    replays = lifted_replays()
    minimal = minimal_area_replays()
    high = high_order_replays()
    bounds = lower_bound_replays()
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "order_thirteen_other_target_edge_system": base_result,
        "order_thirteen_exact_other_target_census": census,
        "lifted_other_target_replays": replays,
        "minimal_order_target_area_replays": minimal,
        "high_order_selected_target_replays": high,
        "improved_lower_bound_replays": bounds,
        "summary": {
            "source_word_count": 7, "base_total_outdegree": 59,
            "edges_into_constructed_targets": 4, "other_target_edge_count": 55,
            "previous_source_other_edge_count": 30, "new_source_other_edge_count": 25,
            "distinct_constructed_target_word_count": 54, "target_key_count": 33,
            "incoming_edges_per_key_histogram": {
                str(size): count for size, count in EXPECTED_INCOMING_HISTOGRAM},
            "duplicate_constructed_target_word_count": 1,
            "order_thirteen_actual_target_word_count": 57,
            "order_thirteen_actual_fiber_histogram": {
                str(size): count for size, count in EXPECTED_TARGET_HISTOGRAM},
            "order_thirteen_actual_collision_key_count": 14,
            "order_thirteen_actual_key_deficit": 24,
            "unhit_actual_word_count": 3,
            "constructed_words_outside_actual_fibers": 0,
            "lifted_replay_count": len(replays),
            "minimal_order_replay_count": len(minimal),
            "high_order_replay_count": len(high),
            "strict_inverse_target_replay_count": len(replays) + len(minimal),
            "core_edges_replayed_per_strict_unit": 55,
            "total_strict_unit_core_edge_replays": 55 * (len(replays) + len(minimal)),
            "actual_representatives_per_unit": 57,
            "total_strict_unit_actual_representatives": 57 * (len(replays) + len(minimal)),
            "old_key_separation_replay_count": len(replays),
            "cross_source_separation_replay_count": len(replays),
            "old_output_and_seed_batches_checked": sum(
                row["old_output_and_seed_batch_count"] for row in replays),
            "cross_source_padding_cells_checked": sum(
                row["cross_source_padding_cell_count"] for row in replays),
            "cross_source_lifted_signatures_checked": sum(
                row["cross_source_lifted_signature_count"] for row in replays),
            "lower_bound_replay_count": len(bounds),
            "v_coefficient_collision_before": 3, "v_coefficient_collision_after": 17,
            "v_coefficient_deficit_before": 15, "v_coefficient_deficit_after": 39,
            "v_next_source_coefficients_unchanged": [29, 54],
            "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
            "area_ten_path_count": EXPECTED_AREA_TEN_PATH_COUNT,
            "area_ten_key_count": EXPECTED_AREA_TEN_KEY_COUNT,
            "general_actual_target_saturation_claimed": False,
            "additional_low_row_outgoing_edges_classified": False,
            "area_nine_arbitrary_order_classification_claimed": False,
            "area_ten_arbitrary_order_classification_claimed": False,
            "saved_target_coefficients_used": False, "solver_used": False,
            "natural_area_partner_constructed": False, "natural_area_partner_excluded": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


def main() -> int:
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
