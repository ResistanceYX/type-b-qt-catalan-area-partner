"""Read-only standard-library replay of the Round 201 formal witness.

No project module or repository file is imported or read. Ballot words, area,
tableau descents, strict diagrams, inverse words, even-heavy decorations, the
common-row even gate, the two-heavy 3+3-to-6 merger, all five constructed key
families, the targeted complete order-thirteen census, and every JSON field are
rebuilt here. Normal and optimized bytes coincide. General constructed sextuples
are not claimed to be full global fibers; finite saturation remains separate.
"""
from __future__ import annotations

from collections import Counter, defaultdict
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
HEAVY_OFFSET_PAIRS = tuple(itertools.combinations((2, 5, 8, 11), 2))
FAMILY_NAMES = ("binary", "ternary", "quadruple", "quintuple", "sextuple")
FAMILY_WEIGHTS = (1, 2, 3, 4, 5)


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


def shifted_ballot_words(n: int) -> list[str]:
    """Independently generate every ballot word by N-first recursive prefix extension."""
    validate_order(n)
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



# Independent strict-decoration primitives; Round 201 constants appear above.


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def validate_support(n: int, support: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n)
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
    validate_order(n)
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
    validate_order(n, 5)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    return [choice for choice in itertools.combinations(range(max(0, n - 6)), added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def binary_bound(n: int, area: int) -> int:
    validate_order(n)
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
    validate_order(n, 9)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    return [choice for choice in itertools.combinations(range(max(0, n - 10)), added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def ternary_bound(n: int, area: int) -> int:
    validate_order(n)
    require(type(area) is int and area >= 6, (n, area))
    if n < 2 * area - 3:
        return 0
    return math.comb(n - area - 3, area - 6)


def ternary_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    validate_order(n, 9)
    padding = set(padding_rows)
    zero = (padding | {row + 1 for row in padding} |
            {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2})
    even = ({2 * row + 2 for row in padding} |
            {2 * n - 16, 2 * n - 10, 2 * n - 4})
    return zero, even


def quadruple_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    validate_order(n, 10)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    return [choice for choice in itertools.combinations(range(max(0, n - 11)), added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def quadruple_bound(n: int, area: int) -> int:
    validate_order(n)
    require(type(area) is int and area >= 8, (n, area))
    if n < 2 * area - 6:
        return 0
    return math.comb(n - area - 2, area - 8)


def quadruple_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    validate_order(n, 10)
    k = n - 10
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8})
    even = {2 * row + 2 for row in padding_rows} | {2 * k + 2, 2 * k + 12}
    return zero, even


def quintuple_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    validate_order(n, 11)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    return [choice for choice in itertools.combinations(range(max(0, n - 12)), added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def quintuple_bound(n: int, area: int) -> int:
    validate_order(n)
    require(type(area) is int and area >= 9, (n, area))
    if n < 2 * area - 7:
        return 0
    return math.comb(n - area - 2, area - 9)


def quintuple_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    validate_order(n, 11)
    k = n - 11
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8, k + 9})
    even = ({2 * row + 2 for row in padding_rows} |
            {2 * k + 2, 2 * k + 12, 2 * k + 18})
    return zero, even


def confluence_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-15} of the requested size."""
    validate_order(n, 13)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 14))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2
                   for left, right in zip(choice, choice[1:]))]


def sextuple_bound(n: int, area: int) -> int:
    """Number of distinct 3+3 confluence keys in the stated range."""
    validate_order(n, 1)
    require(type(area) is int and area >= 10, (n, area))
    if n < 2 * area - 7:
        return 0
    return math.comb(n - area - 3, area - 10)


def canonical_sextuple_padding_rows(area: int) -> tuple[int, ...]:
    """The unique saturated padding at minimum order n=2a-7."""
    require(type(area) is int and area >= 10, area)
    return tuple(range(0, 2 * (area - 10), 2))


def validate_padding(n: int, padding_rows: tuple[int, ...]) -> None:
    validate_order(n, 13)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 15 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))


def decoration_spec(
        n: int, padding_rows: tuple[int, ...], x_offset: int, y_offset: int,
        merged: bool) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """The explicit two-heavy seed or merged decoration relative to k=n-13."""
    validate_padding(n, padding_rows)
    require((x_offset, y_offset) in HEAVY_OFFSET_PAIRS,
            (n, x_offset, y_offset))
    k = n - 13
    x, y = k + x_offset, k + y_offset
    rows = [k + 4, k + 7, k + 10, x, x + 1, y, y + 1]
    if merged:
        rows.append(k + 1)
    support = tuple(sorted(padding_rows + tuple(rows)))
    return support, (x, y)


def seed_components(
        n: int, padding_rows: tuple[int, ...], x_offset: int
) -> tuple[set[int], set[int]]:
    """The two ternary area-(9+m) seed signatures before adding row k+1."""
    validate_padding(n, padding_rows)
    require(any(pair[0] == x_offset for pair in HEAVY_OFFSET_PAIRS), x_offset)
    k = n - 13
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + 4, k + 5, k + 7, k + 8, k + 10, k + 11})
    if x_offset == 2:
        zero.add(k + 2)
    even = ({2 * row + 2 for row in padding_rows} |
            {2 * k + 10, 2 * k + 16, 2 * k + 22})
    return zero, even


def confluence_components(
        n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    """The common area-(10+m) signature after the 3+3 merger."""
    validate_padding(n, padding_rows)
    k = n - 13
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + 1, k + 2, k + 4, k + 5, k + 7, k + 8, k + 10, k + 11})
    even = ({2 * row + 2 for row in padding_rows} |
            {2 * k + 4, 2 * k + 10, 2 * k + 16, 2 * k + 22})
    return zero, even


def ordinary_row_even_increment(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...], row: int
) -> tuple[set[int], set[int]]:
    """Check the even-descent gate on one legal ordinary-row augmentation."""
    require(row not in support, (n, support, row))
    new_support = tuple(sorted(support + (row,)))
    decorated_partition(n, new_support, heavy_rows)
    old_zero, old_even = decorated_components(n, support, heavy_rows)
    new_zero, new_even = decorated_components(n, new_support, heavy_rows)
    increment = {2 * row + 2} if row < n - 1 else set()
    require(not increment & old_even and new_even == old_even | increment,
            (n, support, heavy_rows, row, old_even, new_even))
    return old_even, new_even


def confluence_record(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    """Replay two constructed triples merging into one six-member key."""
    validate_padding(n, padding_rows)
    k = n - 13
    seed_members = []
    merged_members = []
    for x_offset, y_offset in HEAVY_OFFSET_PAIRS:
        seed = decorated_record(
            n, *decoration_spec(n, padding_rows, x_offset, y_offset, False),
            check_strict_inverse, include_partition)
        merged = decorated_record(
            n, *decoration_spec(n, padding_rows, x_offset, y_offset, True),
            check_strict_inverse, include_partition)
        seed_zero, seed_even = seed_components(n, padding_rows, x_offset)
        merged_zero, merged_even = confluence_components(n, padding_rows)
        for record, zero, even, area in (
                (seed, seed_zero, seed_even, 9 + len(padding_rows)),
                (merged, merged_zero, merged_even, 10 + len(padding_rows))):
            require(record["area"] == area and
                    set(record["odd_zero_rows"]) == zero and
                    set(record["even_descent_positions"]) == even and
                    record["descent_positions"] ==
                    signature_from_components(n, zero, even),
                    (n, padding_rows, x_offset, y_offset, record, zero, even))
        require(merged["area"] == seed["area"] + 1 and
                set(merged["even_descent_positions"]) -
                set(seed["even_descent_positions"]) == {2 * k + 4},
                (n, padding_rows, x_offset, y_offset))
        expected_zero_increment = {k + 1} if x_offset == 2 else {k + 1, k + 2}
        require(set(merged["odd_zero_rows"]) -
                set(seed["odd_zero_rows"]) == expected_zero_increment,
                (n, padding_rows, x_offset, y_offset))
        old_even, new_even = ordinary_row_even_increment(
            n, tuple(seed["support_rows"]), tuple(seed["heavy_rows"]), k + 1)
        require(old_even == seed_even and new_even == merged_even,
                (n, padding_rows, x_offset, y_offset))
        for record in (seed, merged):
            record["heavy_offsets_from_k"] = [x_offset, y_offset]
            record["seed_key_code"] = "near_triple" if x_offset == 2 else "far_triple"
            record["member_code"] = f"x{x_offset}_y{y_offset}"
        merged["odd_zero_rows_added_by_merge"] = sorted(expected_zero_increment)
        merged["even_descents_added_by_merge"] = [2 * k + 4]
        seed_members.append(seed)
        merged_members.append(merged)

    seed_groups = []
    for code, expected_size, pairs in (
            ("near_triple", 3, HEAVY_OFFSET_PAIRS[:3]),
            ("far_triple", 3, HEAVY_OFFSET_PAIRS[3:])):
        members = [row for row in seed_members
                   if tuple(row["heavy_offsets_from_k"]) in pairs]
        x_offset = 2 if code == "near_triple" else 5
        zero, even = seed_components(n, padding_rows, x_offset)
        signature = signature_from_components(n, zero, even)
        require(len(members) == expected_size and
                len({row["word"] for row in members}) == expected_size and
                all(row["descent_positions"] == signature for row in members),
                (n, padding_rows, code, members))
        seed_groups.append({
            "seed_key_code": code, "descent_positions": signature,
            "words": sorted(row["word"] for row in members),
            "common_odd_zero_rows": sorted(zero),
            "common_even_descent_positions": sorted(even),
            "constructed_family_size": expected_size,
            "actual_global_fiber_size_claimed": False,
        })
    merged_zero, merged_even = confluence_components(n, padding_rows)
    merged_signature = signature_from_components(n, merged_zero, merged_even)
    require(len({row["word"] for row in seed_members + merged_members}) == 12 and
            len({tuple(row["descent_positions"]) for row in seed_members}) == 2 and
            len({tuple(row["descent_positions"]) for row in merged_members}) == 1 and
            all(row["descent_positions"] == merged_signature for row in merged_members),
            (n, padding_rows))
    require(seed_groups[0]["descent_positions"] != seed_groups[1]["descent_positions"] and
            seed_groups[0]["common_even_descent_positions"] ==
            seed_groups[1]["common_even_descent_positions"] and
            k + 2 in seed_groups[0]["common_odd_zero_rows"] and
            k + 2 not in seed_groups[1]["common_odd_zero_rows"],
            (n, padding_rows, seed_groups))
    return {
        "order": n, "seed_area": 9 + len(padding_rows),
        "merged_area": 10 + len(padding_rows),
        "added_corner_count": len(padding_rows),
        "padding_rows": list(padding_rows), "shift_k": k,
        "shared_noninert_row": k + 1,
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
        "constructed_seed_path_count": 6, "constructed_seed_key_count": 2,
        "constructed_merged_path_count": 6, "constructed_merged_key_count": 1,
        "constructed_seed_deficit": 4, "constructed_merged_deficit": 5,
        "confluence_deficit_gain": 1,
        "seed_keys_pass_common_row_even_gate": True,
        "general_fiber_claimed_exactly_sextuple": False,
    }


def confluence_replays() -> list[dict]:
    """All stated small-order paddings, with strict inverse checks on all twelve paths."""
    records = []
    for n in CONFLUENCE_REPLAY_ORDERS:
        for added in range(CONFLUENCE_REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in confluence_padding_choices(n, added):
                records.append(confluence_record(n, choice, True, True))
    require(len(records) == EXPECTED_CONFLUENCE_REPLAY_COUNT, len(records))
    cells: dict[tuple[int, int], list[dict]] = {}
    for record in records:
        cells.setdefault((record["order"], record["merged_area"]), []).append(record)
    require(len(cells) == EXPECTED_MIXED_CELL_COUNT, len(cells))
    for (n, area), cell in cells.items():
        signatures = {tuple(row["merged_constructed_key"]["descent_positions"])
                      for row in cell}
        even_sets = {tuple(row["merged_constructed_key"]
                           ["common_even_descent_positions"]) for row in cell}
        require(len(signatures) == len(even_sets) == len(cell) ==
                sextuple_bound(n, area),
                (n, area, len(signatures), len(even_sets), len(cell),
                 sextuple_bound(n, area)))
        for record in cell:
            rows = record["padding_rows"]
            even = set(record["merged_constructed_key"]["common_even_descent_positions"])
            require(even - {2 * row + 2 for row in rows} ==
                    {2 * n - 22, 2 * n - 16, 2 * n - 10, 2 * n - 4} and
                    all(2 * row + 2 <= 2 * n - 28 for row in rows),
                    (n, area, rows, even))
    return records


def minimal_area_replays() -> list[dict]:
    """One minimum-order replay for every merged area from ten through twenty."""
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 7
        record = confluence_record(n, canonical_sextuple_padding_rows(area), True, True)
        require(record["padding_rows"] == list(canonical_sextuple_padding_rows(area)) and
                len(confluence_padding_choices(n, area - 10)) == 1 and
                sextuple_bound(n, area) == 1, (n, area))
        record["minimal_order_for_this_general_construction"] = True
        result.append(record)
    return result


def high_order_replays() -> list[dict]:
    """High-order arithmetic and word checks without full inverse enumeration."""
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = confluence_record(
                n, canonical_sextuple_padding_rows(area), False, False)
            record["arithmetic_sextuple_bound"] = sextuple_bound(n, area)
            record["full_area_fiber_enumerated"] = False
            record["strict_partition_inverse_replayed"] = False
            result.append(record)
    return result


def mixed_cell_separation(records: list[dict]) -> list[dict]:
    """Replay all five constructed even sets in every saved confluence cell."""
    cells: dict[tuple[int, int], list[dict]] = {}
    for record in records:
        cells.setdefault((record["order"], record["merged_area"]), []).append(record)
    rows = []
    totals = [0] * 5
    for (n, area), cell in sorted(cells.items()):
        component_sets: dict[str, list[tuple[set[int], set[int]]]] = {
            "binary": [], "ternary": [], "quadruple": [], "quintuple": [],
            "sextuple": [],
        }
        for choice in binary_padding_choices(n, area - 4):
            component_sets["binary"].append(binary_components(n, choice))
        for choice in ternary_padding_choices(n, area - 6):
            component_sets["ternary"].append(ternary_components(n, choice))
        for choice in quadruple_padding_choices(n, area - 8):
            component_sets["quadruple"].append(quadruple_components(n, choice))
        for choice in quintuple_padding_choices(n, area - 9):
            component_sets["quintuple"].append(quintuple_components(n, choice))
        component_sets["sextuple"] = [confluence_components(
            n, tuple(record["padding_rows"])) for record in cell]

        expected_counts = (
            binary_bound(n, area), ternary_bound(n, area),
            quadruple_bound(n, area), quintuple_bound(n, area),
            sextuple_bound(n, area),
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
        for left, right in itertools.combinations(range(5), 2):
            require(even_key_sets[left].isdisjoint(even_key_sets[right]) and
                    full_key_sets[left].isdisjoint(full_key_sets[right]),
                    (n, area, FAMILY_NAMES[left], FAMILY_NAMES[right],
                     "constructed even or full key overlap"))

        for name in ("binary", "ternary"):
            require(all(len(even) == area - 3
                        for even in even_key_sets[FAMILY_NAMES.index(name)]),
                    (n, area, name))
        for name in ("quadruple", "quintuple", "sextuple"):
            require(all(len(even) == area - 6
                        for even in even_key_sets[FAMILY_NAMES.index(name)]),
                    (n, area, name))
        require(all(max(even) == 2 * n - 8 for even in even_key_sets[0]) and
                all(max(even) == 2 * n - 4 for even in even_key_sets[1]) and
                all(max(even) == 2 * n - 8 for even in even_key_sets[2]) and
                all(max(even) == 2 * n - 4 for even in even_key_sets[3]) and
                all(max(even) == 2 * n - 4 for even in even_key_sets[4]),
                (n, area, "maximum even descent"))
        require(all(2 * n - 20 in even for even in even_key_sets[3]) and
                all(2 * n - 20 not in even for even in even_key_sets[4]),
                (n, area, "quintuple/sextuple marker"))
        counts = {name: len(full_key_sets[index])
                  for index, name in enumerate(FAMILY_NAMES)}
        row = {
            "order": n, "area": area,
            **{f"{name}_constructed_key_count": counts[name]
               for name in FAMILY_NAMES},
            "binary_even_descent_count": area - 3,
            "ternary_even_descent_count": area - 3,
            "quadruple_even_descent_count": area - 6,
            "quintuple_even_descent_count": area - 6,
            "sextuple_even_descent_count": area - 6,
            "binary_maximum_even_descent": 2 * n - 8,
            "ternary_maximum_even_descent": 2 * n - 4,
            "quadruple_maximum_even_descent": 2 * n - 8,
            "quintuple_maximum_even_descent": 2 * n - 4,
            "sextuple_maximum_even_descent": 2 * n - 4,
            "quintuple_marker_even_descent": 2 * n - 20,
            "marker_present_in_every_quintuple_key": True,
            "marker_absent_from_every_sextuple_key": True,
            "all_five_constructed_even_sets_pairwise_disjoint": True,
            "all_five_constructed_key_sets_pairwise_disjoint": True,
            "distinct_output_keys_can_pass_common_row_even_gate": False,
            "one_common_row_can_compose_distinct_output_keys": False,
            "collision_key_lower_bound_in_cell": sum(counts.values()),
            "cardinality_weighted_deficit_lower_bound_in_cell": sum(
                weight * counts[name]
                for weight, name in zip(FAMILY_WEIGHTS, FAMILY_NAMES)),
            "actual_full_fibers_enumerated": False,
        }
        rows.append(row)
    return rows


def exact_order_thirteen_targeted_census() -> dict:
    """Enumerate every order-thirteen path but save only the three target fibers."""
    record = confluence_record(13, (), False, False)
    targets: dict[tuple[int, tuple[int, ...]], dict] = {}
    for group in record["seed_constructed_keys"]:
        signature = tuple(group["descent_positions"])
        targets[record["seed_area"], signature] = {
            "fiber_code": group["seed_key_code"], "area": record["seed_area"],
            "descent_positions": list(signature),
            "constructed_family_size": 3,
            "constructed_words": list(group["words"]),
        }
    merged = record["merged_constructed_key"]
    merged_signature = tuple(merged["descent_positions"])
    targets[record["merged_area"], merged_signature] = {
        "fiber_code": "merged_sextuple", "area": record["merged_area"],
        "descent_positions": list(merged_signature),
        "constructed_family_size": 6, "constructed_words": list(merged["words"]),
    }
    actual_words = {key: [] for key in targets}
    words = shifted_ballot_words(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        area = independent_area(word)
        if area not in (9, 10):
            continue
        signature = tuple(path_record(word)["descent_positions"])
        key = (area, signature)
        if key in targets:
            actual_words[key].append(word)
    fibers = []
    for key in sorted(targets, key=lambda item: (item[0], item[1])):
        target = targets[key]
        actual = sorted(actual_words[key])
        constructed = sorted(target["constructed_words"])
        require(actual == constructed and
                len(actual) == target["constructed_family_size"],
                (key, target, actual, constructed))
        fibers.append({
            **target, "actual_global_fiber_size": len(actual),
            "actual_words": actual, "extra_actual_words": [],
            "missing_constructed_words": [],
            "constructed_family_saturated_here": True,
            "exact_for_order_thirteen_and_this_area_only": True,
        })
    require([row["actual_global_fiber_size"] for row in fibers] == [3, 3, 6], fibers)
    return {
        "order": 13, "all_shifted_ballot_paths_at_order": len(words),
        "complete_path_enumeration_performed": True,
        "areas_scanned_for_target_signatures": [9, 10],
        "only_three_target_fibers_saved": True,
        "target_fibers": fibers,
        "both_seed_fibers_proved_exactly_ternary": True,
        "merged_fiber_proved_exactly_sextuple": True,
        "other_fibers_classified": False,
        "general_arbitrary_order_saturation_claimed": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "common_row_even_gate": (
            "Adding an ordinary row r changes E only by adding 2r+2 when r<n-1, "
            "and by nothing when r=n-1. Since r was absent from both supports, the "
            "added value was not in either old E. If two augmented keys agree, their "
            "old even-descent sets must therefore already agree"
        ),
        "multikey_deficit_gain": (
            "If s distinct constructed seed keys contain M paths altogether and one "
            "fixed common augmentation sends all of them to a single key, fixed-row "
            "augmentation is injective, so deficit rises from M-s to M-1, a gain of "
            "s-1. This compares constructed inputs, not unrelated actual global fibers"
        ),
        "parameters": (
            "n>=13, k=n-13, (x,y) ranges over the six two-subsets of "
            "{k+2,k+5,k+8,k+11}, and F is a nonconsecutive subset of "
            "{0,...,k-2}={0,...,n-15}"
        ),
        "two_heavy_seed_decorations": (
            "For each pair x<y, the seed has R=F union {k+4,k+7,k+10,x,x+1,y,y+1} "
            "and A={x,y}. Its area is 9+|F|. The three pairs containing k+2 form "
            "the near triple; the other three pairs form the far triple"
        ),
        "two_different_ternary_seed_keys": (
            "Both seed keys have E={2r+2:r in F} union {2k+10,2k+16,2k+22}. "
            "The near Z contains k+2 and the far Z omits it, so they are distinct "
            "but pass the common-row even gate"
        ),
        "noninert_common_corner": (
            "row k+1 is at distance 1 from every near-seed support and distance 3 "
            "from every far-seed support, so it is not a common inert row"
        ),
        "six_member_confluence": (
            "After adding row k+1, all six paths have Z=C(F) union "
            "{k+1,k+2,k+4,k+5,k+7,k+8,k+10,k+11} and E={2r+2:r in F} "
            "union {2k+4,2k+10,2k+16,2k+22}"
        ),
        "deficit_gain": (
            "the six seed paths occupy two constructed keys, deficit 6-2=4; the six "
            "merged paths occupy one key, deficit 6-1=5, so the gain is one"
        ),
        "legality_and_suspension": (
            "the order-thirteen strict loss vectors give six legal seed and six legal "
            "merged paths; k NE-suspensions shift every core row by k and preserve "
            "area, while pairwise nonconsecutive F rows are inserted as isolated "
            "positive-prefix ordinary corners. Strict partitions, not terminal word "
            "substitution alone, certify all terminal-heavy cases"
        ),
        "sextuple_key_count": (
            "v_a(n)=binomial(n-a-3,a-10) for a>=10 and n>=2a-7; otherwise v_a(n)=0"
        ),
        "fixed_order_area_band": (
            "at order n>=13, the construction hits every integer merged area "
            "10<=a<=floor((n+7)/2)"
        ),
        "minimum_order_unique_padding": (
            "at n=2a-7 the unique padding is F={0,2,4,...,2(a-10)-2}"
        ),
        "different_sextuple_paddings_give_different_even_sets": (
            "padding even descents are at most 2n-28, while core even descents are "
            "2n-22, 2n-16, 2n-10 and 2n-4, so E recovers F"
        ),
        "five_family_even_separation": (
            "at fixed area a, binary and ternary keys have a-3 even descents, while "
            "quadruple, quintuple and sextuple keys have a-6. Their maxima separate "
            "binary from ternary and quadruple from the latter two. Quintuple and "
            "sextuple keys share cardinality and maximum, but 2n-20 belongs to every "
            "quintuple E and to no sextuple E. Different paddings in each family "
            "also have different E"
        ),
        "old_output_composition_obstruction": (
            "because every distinct output key in the five constructed families has "
            "a different even set, no two of them can merge under one fixed common "
            "ordinary-row augmentation. This is not a claim about arbitrary actual "
            "keys, other seed families, multi-row operations or differently labeled edges"
        ),
        "at_least_sextuple_key_lower_bound": "c_a^{(6+)}(n)>=v_a(n)",
        "collision_key_lower_bound": "c_a(n)>=b_a(n)+t_a(n)+q_a(n)+u_a(n)+v_a(n)",
        "cardinality_weighted_key_deficit": (
            "P_a(n)-K_a(n)>=b_a(n)+2t_a(n)+3q_a(n)+4u_a(n)+5v_a(n), because "
            "the five constructed key sets are pairwise disjoint and each sextuple "
            "key contributes at least five to sum_kappa(f_kappa-1)"
        ),
        "finite_exact_census": (
            "complete enumeration of all 10400600 order-thirteen shifted ballot paths "
            "proves both selected seed fibers exactly ternary and the selected merged "
            "fiber exactly sextuple. Only these three target fibers are classified"
        ),
        "general_fibers_claimed_exactly_sextuple": False,
        "seven_or_larger_actual_fibers_excluded": False,
        "other_order_thirteen_six_member_fibers_classified": False,
        "area_nine_or_ten_arbitrary_order_classification_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 201, "section": 207, "date": "2026-12-08",
        "title": "Even-descent gate and 3+3 multikey confluence",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "an even-descent common-row gate, a two-heavy four-choice simplex, a "
            "3+3-to-6 noninert merger, NE-suspension, nonconsecutive-subset padding, "
            "five-family even separation, and a targeted complete order-thirteen census"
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
    mixed = mixed_cell_separation(replays)
    census = exact_order_thirteen_targeted_census()
    theorem = arbitrary_order_theorem()
    saved = len(replays) + len(minimal) + len(high)
    family_totals = {
        name: sum(row[f"{name}_constructed_key_count"] for row in mixed)
        for name in FAMILY_NAMES
    }
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": theorem,
        "multikey_confluence_replays": replays,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "five_family_even_cell_separation": mixed,
        "order_thirteen_targeted_exact_census": census,
        "summary": {
            "multikey_confluence_records": len(replays),
            "multikey_confluence_cells": len({
                (row["order"], row["merged_area"]) for row in replays}),
            "minimal_order_area_records": len(minimal),
            "high_order_selected_records": len(high),
            "saved_confluence_records_including_separate_replay_sections": saved,
            "saved_seed_member_path_records_including_separate_replay_sections": 6 * saved,
            "saved_merged_member_path_records_including_separate_replay_sections": 6 * saved,
            "saved_all_member_path_records_including_separate_replay_sections": 12 * saved,
            "strict_inverse_checks_in_replay_and_minimal_sections":
                12 * (len(replays) + len(minimal)),
            "mixed_cells_checked": len(mixed),
            **{f"mixed_{name}_constructed_keys_checked": family_totals[name]
               for name in FAMILY_NAMES},
            "mixed_all_constructed_keys_checked": sum(family_totals.values()),
            "complete_census_order": 13,
            "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
            "target_seed_keys_proved_exactly_ternary": 2,
            "target_merged_keys_proved_exactly_sextuple": 1,
            "high_order_full_fibers_enumerated": False,
            "general_actual_fibers_claimed_exactly_sextuple": False,
            "arbitrary_area_at_least_sextuple_existence_proved": True,
            "arbitrary_area_weighted_deficit_lower_bound_proved": True,
            "five_output_families_one_common_row_composition_possible": False,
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

sys.stdout.buffer.write(canonical_bytes(build_analysis()))
