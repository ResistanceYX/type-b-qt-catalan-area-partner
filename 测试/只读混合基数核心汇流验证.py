"""Read-only standard-library replay of the Round 200 formal witness.

No project module or repository file is imported or read. Ballot words, area,
tableau descents, strict diagrams, inverse words, even-heavy decorations, the
mixed 3+2-to-5 merger, all four constructed key families, the exact order-eleven
through order-thirteen censuses, and every JSON field are rebuilt here. Normal
and optimized bytes coincide. General constructed quintuples are not claimed
to be full global fibers; the larger order-thirteen seed fiber is kept explicit.
"""
from __future__ import annotations

from collections import Counter, defaultdict
import itertools
import json
import math
import sys

EXHAUSTIVE_MAX_ORDER = 8
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (20,)
COLLISION_REPLAY_ORDERS = tuple(range(5, 13)) + (20, 50, 1000)
HIGH_ORDER_REPLAY_ORDERS = (50, 1000)
EXPECTED_AREA_FOUR_COUNTS = {1: 0, 2: 1, 3: 3, 4: 8, 5: 18, 6: 36, 7: 66, 8: 113}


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



# INDEPENDENT COMMON START
DECORATION_SCAN_ORDERS = tuple(range(2, 8))
DECORATION_SCAN_MAX_AREA = 7
PADDING_REPLAY_ORDERS = tuple(range(5, 14))
PADDING_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(4, 21))
HIGH_ORDER_CASES = (
    (50, (4, 5, 6, 7, 12, 25)),
    (1000, (4, 5, 6, 7, 12, 25, 100)),
)
EXPECTED_DECORATION_SCAN_COUNT = 736
EXPECTED_PADDING_REPLAY_COUNT = 88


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


def isolated_nonterminal_row(
        n: int, supports: tuple[tuple[int, ...], ...], row: int) -> bool:
    """A nonterminal row at distance at least two from every support row."""
    validate_order(n)
    return (type(row) is int and 0 <= row < n - 1 and
            all(abs(row - existing) >= 2
                for support in supports for existing in support))


def propagate_decorated_pair(
        n: int,
        left: tuple[tuple[int, ...], tuple[int, ...]],
        right: tuple[tuple[int, ...], tuple[int, ...]],
        row: int, check_strict_inverse: bool = True) -> dict:
    """Add one common ordinary isolated corner to an existing equal-key pair."""
    first = decorated_record(n, *left, check_strict_inverse)
    second = decorated_record(n, *right, check_strict_inverse)
    require(first["word"] != second["word"] and
            first["descent_positions"] == second["descent_positions"] and
            first["area"] == second["area"], (n, left, right))
    require(isolated_nonterminal_row(n, (left[0], right[0]), row),
            (n, left, right, row, "not isolated"))
    new_left = (tuple(sorted(left[0] + (row,))), left[1])
    new_right = (tuple(sorted(right[0] + (row,))), right[1])
    augmented_first = decorated_record(n, *new_left, check_strict_inverse)
    augmented_second = decorated_record(n, *new_right, check_strict_inverse)
    require(augmented_first["word"] != augmented_second["word"] and
            augmented_first["descent_positions"] ==
            augmented_second["descent_positions"] and
            augmented_first["area"] == first["area"] + 1 ==
            augmented_second["area"], (n, row, left, right))
    for old, new in ((first, augmented_first), (second, augmented_second)):
        require(set(new["odd_zero_rows"]) - set(old["odd_zero_rows"]) ==
                {row, row + 1}, (n, row, old, new))
        require(set(new["even_descent_positions"]) -
                set(old["even_descent_positions"]) == {2 * row + 2},
                (n, row, old, new))
    return {
        "order": n, "added_row": row, "old_area": first["area"],
        "new_area": augmented_first["area"],
        "old_descent_positions": first["descent_positions"],
        "new_descent_positions": augmented_first["descent_positions"],
        "first": augmented_first, "second": augmented_second,
        "strictly_legal_augmentation_checked": True,
    }


def padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-7} of the requested size."""
    validate_order(n, 5)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 6))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def padding_bound(n: int, area: int) -> int:
    """The proved number of distinct constructed keys in the stated range."""
    validate_order(n, 1)
    require(type(area) is int and area >= 4, (n, area))
    if n < 2 * area - 3:
        return 0
    added = area - 4
    return math.comb(n - area - 1, added)


def canonical_padding_rows(area: int) -> tuple[int, ...]:
    require(type(area) is int and area >= 4, area)
    return tuple(range(0, 2 * (area - 4), 2))


def padding_pair(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    """The two explicit paddings of the area-four 00101 collision."""
    validate_order(n, 5)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 7 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))
    i = n - 5
    left_support = tuple(sorted(padding_rows + (i, i + 1, i + 2)))
    right_support = tuple(sorted(padding_rows + (i, n - 2, n - 1)))
    first = decorated_record(n, left_support, (i + 1,), check_strict_inverse,
                             include_partition)
    second = decorated_record(n, right_support, (n - 2,), check_strict_inverse,
                              include_partition)
    area = 4 + len(padding_rows)
    require(first["word"] != second["word"] and
            first["area"] == second["area"] == area and
            first["descent_positions"] == second["descent_positions"],
            (n, padding_rows, first, second))
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {n - 5, n - 4, n - 2})
    even = {2 * row + 2 for row in padding_rows} | {2 * n - 8}
    signature = signature_from_components(n, zero, even)
    for member in (first, second):
        require(set(member["odd_zero_rows"]) == zero and
                set(member["even_descent_positions"]) == even and
                member["descent_positions"] == signature,
                (n, padding_rows, member, zero, even))
        member["reading"] = "adjacent_core" if member is first else "terminal_core"
    return {
        "order": n, "area": area, "added_corner_count": len(padding_rows),
        "padding_rows": list(padding_rows),
        "core_index_i": i, "seed_code": "00101",
        "first": first, "second": second,
        "common_odd_zero_rows": sorted(zero),
        "common_even_descent_positions": sorted(even),
        "constructed_collision_key": {
            "descent_positions": signature,
            "words": sorted((first["word"], second["word"])),
            "constructed_pair_size": 2,
            "actual_global_fiber_size_claimed": False,
        },
        "constructed_pair_not_an_exhaustive_fiber_classification": True,
    }


# ROUND 198 INDEPENDENT CONSTRUCTION START
TRIPLE_REPLAY_ORDERS = tuple(range(9, 18))
TRIPLE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(6, 21))
HIGH_ORDER_CASES = (
    (50, (6, 7, 8, 12, 25)),
    (1000, (6, 7, 8, 12, 25, 100)),
)
AREA_SIX_CONSISTENCY_ORDERS = tuple(range(9, 21))
EXPECTED_TRIPLE_REPLAY_COUNT = 88
EXPECTED_MIXED_CELL_COUNT = 25
EXPECTED_MIXED_BINARY_KEY_COUNT = 530


def triple_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    validate_order(n, 9)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 10))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def triple_bound(n: int, area: int) -> int:
    validate_order(n, 1)
    require(type(area) is int and area >= 6, (n, area))
    if n < 2 * area - 3:
        return 0
    return math.comb(n - area - 3, area - 6)


def canonical_triple_padding_rows(area: int) -> tuple[int, ...]:
    require(type(area) is int and area >= 6, area)
    return tuple(range(0, 2 * (area - 6), 2))


def hhh_core_rows(n: int) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
    validate_order(n, 9)
    return ((n - 9, n - 6, n - 3), (n - 8, n - 5, n - 2))


def hhh_components(
        n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    validate_order(n, 9)
    padding = set(padding_rows)
    zero = (padding | {row + 1 for row in padding} |
            {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2})
    even = ({2 * row + 2 for row in padding} |
            {2 * n - 16, 2 * n - 10, 2 * n - 4})
    return zero, even


def padding_triple(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    validate_order(n, 9)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 11 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))
    singles, heavy_choices = hhh_core_rows(n)
    members = []
    for h in heavy_choices:
        support = tuple(sorted(padding_rows + (h, h + 1) + singles))
        member = decorated_record(n, support, (h,), check_strict_inverse,
                                  include_partition)
        member["reading"] = "two_one_three_singles"
        member["heavy_choice"] = h
        members.append(member)
    area = 6 + len(padding_rows)
    require(len({member["word"] for member in members}) == 3 and
            all(member["area"] == area for member in members) and
            len({tuple(member["descent_positions"]) for member in members}) == 1,
            (n, padding_rows, members))
    zero, even = hhh_components(n, padding_rows)
    signature = signature_from_components(n, zero, even)
    for member in members:
        require(set(member["odd_zero_rows"]) == zero and
                set(member["even_descent_positions"]) == even and
                member["descent_positions"] == signature,
                (n, padding_rows, member, zero, even))
    return {
        "order": n, "area": area, "added_corner_count": len(padding_rows),
        "padding_rows": list(padding_rows), "single_rows": list(singles),
        "heavy_choices": list(heavy_choices), "seed_code": "HHH",
        "members": members,
        "common_odd_zero_rows": sorted(zero),
        "common_even_descent_positions": sorted(even),
        "constructed_collision_key": {
            "descent_positions": signature,
            "words": sorted(member["word"] for member in members),
            "constructed_family_size": 3,
            "proved_actual_global_fiber_size_at_least": 3,
            "actual_global_fiber_size_claimed": False,
        },
        "constructed_triple_not_an_exhaustive_fiber_classification": True,
    }




# ROUND 200 INDEPENDENT MIXED-CARDINALITY CONFLUENCE START
CONFLUENCE_REPLAY_ORDERS = tuple(range(11, 19))
CONFLUENCE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(9, 21))
HIGH_ORDER_CASES = (
    (50, (9, 10, 11, 12, 25)),
    (1000, (9, 10, 11, 12, 25, 100)),
)
EXPECTED_CONFLUENCE_REPLAY_COUNT = 54
EXPECTED_MIXED_CELL_COUNT = 20
EXPECTED_MIXED_BINARY_KEY_COUNT = 92
EXPECTED_MIXED_TERNARY_KEY_COUNT = 41
EXPECTED_MIXED_QUADRUPLE_KEY_COUNT = 79
EXPECTED_ORDER_PATH_COUNTS = {11: 705432, 12: 2704156, 13: 10400600}
EXACT_CENSUS_AREAS = {11: (8, 9), 12: (8, 9), 13: (8, 9, 10)}
BRANCHES = (("spine", 0), ("near", 6), ("near", 9),
            ("far", 6), ("far", 9))

def confluence_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-13} of the requested size."""
    validate_order(n, 11)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 12))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2
                   for left, right in zip(choice, choice[1:]))]


def quintuple_bound(n: int, area: int) -> int:
    """Number of distinct mixed-cardinality confluence keys in the stated range."""
    validate_order(n, 1)
    require(type(area) is int and area >= 9, (n, area))
    if n < 2 * area - 7:
        return 0
    return math.comb(n - area - 2, area - 9)


def canonical_quintuple_padding_rows(area: int) -> tuple[int, ...]:
    """The unique saturated padding at minimum order n=2a-7."""
    require(type(area) is int and area >= 9, area)
    return tuple(range(0, 2 * (area - 9), 2))


def validate_padding(n: int, padding_rows: tuple[int, ...]) -> None:
    validate_order(n, 11)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 13 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))


def decoration_spec(
        n: int, padding_rows: tuple[int, ...], branch: str, y_offset: int,
        merged: bool) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """The explicit seed or merged decoration; offsets are relative to k=n-11."""
    validate_padding(n, padding_rows)
    require(branch in ("spine", "near", "far"), (n, branch))
    k = n - 11
    if branch == "spine":
        require(y_offset == 0, (n, branch, y_offset))
        rows = [k + 1, k + 2, k + 3, k + 4, k + 5, k + 8]
        heavy = (k + 1, k + 3)
    else:
        require(y_offset in (6, 9), (n, branch, y_offset))
        y = k + y_offset
        if branch == "near":
            rows = [k + 1, k + 2, k + 5, k + 8, y, y + 1]
            heavy = (k + 1, y)
        else:
            rows = [k + 3, k + 4, k + 5, k + 8, y, y + 1]
            heavy = (k + 3, y)
    if merged:
        rows.append(k)
    support = tuple(sorted(padding_rows + tuple(rows)))
    return support, heavy


def seed_components(
        n: int, padding_rows: tuple[int, ...], branch: str
) -> tuple[set[int], set[int]]:
    """The ternary near and binary far area-(8+m) seed signatures."""
    validate_padding(n, padding_rows)
    require(branch in ("spine", "near", "far"), branch)
    k = n - 11
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + 3, k + 5, k + 6, k + 8, k + 9})
    if branch != "far":
        zero.add(k + 1)
    even = {2 * row + 2 for row in padding_rows} | {2 * k + 12, 2 * k + 18}
    return zero, even


def confluence_components(
        n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    """The common area-(9+m) signature after mixed-cardinality merger."""
    validate_padding(n, padding_rows)
    k = n - 11
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8, k + 9})
    even = ({2 * row + 2 for row in padding_rows} |
            {2 * k + 2, 2 * k + 12, 2 * k + 18})
    return zero, even


def confluence_record(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    """Replay constructed 3+2 seeds merging into one five-member key."""
    validate_padding(n, padding_rows)
    k = n - 11
    seed_members = []
    merged_members = []
    for branch, y_offset in BRANCHES:
        seed = decorated_record(
            n, *decoration_spec(n, padding_rows, branch, y_offset, False),
            check_strict_inverse, include_partition)
        merged = decorated_record(
            n, *decoration_spec(n, padding_rows, branch, y_offset, True),
            check_strict_inverse, include_partition)
        seed_zero, seed_even = seed_components(n, padding_rows, branch)
        merged_zero, merged_even = confluence_components(n, padding_rows)
        for record, zero, even, area in (
                (seed, seed_zero, seed_even, 8 + len(padding_rows)),
                (merged, merged_zero, merged_even, 9 + len(padding_rows))):
            require(record["area"] == area and
                    set(record["odd_zero_rows"]) == zero and
                    set(record["even_descent_positions"]) == even and
                    record["descent_positions"] ==
                    signature_from_components(n, zero, even),
                    (n, padding_rows, branch, y_offset, record, zero, even))
        require(merged["area"] == seed["area"] + 1 and
                set(merged["even_descent_positions"]) -
                set(seed["even_descent_positions"]) == {2 * k + 2},
                (n, padding_rows, branch, y_offset))
        expected_zero_increment = {k} if branch != "far" else {k, k + 1}
        require(set(merged["odd_zero_rows"]) -
                set(seed["odd_zero_rows"]) == expected_zero_increment,
                (n, padding_rows, branch, y_offset))
        for record in (seed, merged):
            record["seed_branch"] = branch
            record["y_offset_from_k"] = y_offset
            record["seed_key_code"] = "far_pair" if branch == "far" else "near_triple"
            record["member_code"] = branch if branch == "spine" else f"{branch}_y{y_offset}"
        merged["odd_zero_rows_added_by_merge"] = sorted(expected_zero_increment)
        merged["even_descents_added_by_merge"] = [2 * k + 2]
        seed_members.append(seed)
        merged_members.append(merged)

    seed_groups = []
    for code, branches, expected_size in (
            ("near_triple", ("spine", "near"), 3),
            ("far_pair", ("far",), 2)):
        members = [row for row in seed_members if row["seed_branch"] in branches]
        branch = "far" if code == "far_pair" else "near"
        zero, even = seed_components(n, padding_rows, branch)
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
    require(len({row["word"] for row in seed_members + merged_members}) == 10 and
            len({tuple(row["descent_positions"]) for row in seed_members}) == 2 and
            len({tuple(row["descent_positions"]) for row in merged_members}) == 1 and
            all(row["descent_positions"] == merged_signature for row in merged_members),
            (n, padding_rows))
    require(seed_groups[0]["descent_positions"] != seed_groups[1]["descent_positions"] and
            k + 1 in seed_groups[0]["common_odd_zero_rows"] and
            k + 1 not in seed_groups[1]["common_odd_zero_rows"],
            (n, padding_rows, seed_groups))
    return {
        "order": n, "seed_area": 8 + len(padding_rows),
        "merged_area": 9 + len(padding_rows),
        "added_corner_count": len(padding_rows),
        "padding_rows": list(padding_rows), "shift_k": k,
        "shared_noninert_row": k,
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
            "constructed_family_size": 5,
            "proved_actual_global_fiber_size_at_least": 5,
            "actual_global_fiber_size_claimed": False,
        },
        "constructed_seed_path_count": 5, "constructed_seed_key_count": 2,
        "constructed_merged_path_count": 5, "constructed_merged_key_count": 1,
        "constructed_seed_deficit": 3, "constructed_merged_deficit": 4,
        "confluence_deficit_gain": 1,
        "general_fiber_claimed_exactly_quintuple": False,
    }


def confluence_replays() -> list[dict]:
    """All stated small-order paddings, with strict inverse checks on all ten paths."""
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
        require(len(signatures) == len(cell) == quintuple_bound(n, area),
                (n, area, len(signatures), len(cell), quintuple_bound(n, area)))
        for record in cell:
            rows = record["padding_rows"]
            even = set(record["merged_constructed_key"]["common_even_descent_positions"])
            require(even - {2 * row + 2 for row in rows} ==
                    {2 * n - 20, 2 * n - 10, 2 * n - 4} and
                    all(2 * row + 2 <= 2 * n - 24 for row in rows),
                    (n, area, rows, even))
    return records


def minimal_area_replays() -> list[dict]:
    """One minimum-order replay for every merged area from nine through twenty."""
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 7
        record = confluence_record(n, canonical_quintuple_padding_rows(area), True, True)
        require(record["padding_rows"] == list(canonical_quintuple_padding_rows(area)) and
                len(confluence_padding_choices(n, area - 9)) == 1 and
                quintuple_bound(n, area) == 1, (n, area))
        record["minimal_order_for_this_general_construction"] = True
        result.append(record)
    return result


def high_order_replays() -> list[dict]:
    """High-order arithmetic and word checks without full inverse enumeration."""
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = confluence_record(
                n, canonical_quintuple_padding_rows(area), False, False)
            record["arithmetic_quintuple_bound"] = quintuple_bound(n, area)
            record["full_area_fiber_enumerated"] = False
            record["strict_partition_inverse_replayed"] = False
            result.append(record)
    return result


def mixed_cell_separation(records: list[dict]) -> list[dict]:
    """Replay all four constructed key sets in every saved confluence cell."""
    cells: dict[tuple[int, int], list[dict]] = {}
    for record in records:
        cells.setdefault((record["order"], record["merged_area"]), []).append(record)
    rows = []
    totals = [0, 0, 0, 0]
    for (n, area), cell in sorted(cells.items()):
        binary_keys = set()
        for choice in padding_choices(n, area - 4):
            zero, even = binary_components(n, choice)
            require(len(even) == area - 3 and max(even) == 2 * n - 8,
                    (n, area, choice, even))
            binary_keys.add(tuple(signature_from_components(n, zero, even)))
        ternary_keys = set()
        for choice in triple_padding_choices(n, area - 6):
            zero, even = hhh_components(n, choice)
            require(len(even) == area - 3 and max(even) == 2 * n - 4,
                    (n, area, choice, even))
            ternary_keys.add(tuple(signature_from_components(n, zero, even)))
        quadruple_keys = set()
        for choice in quadruple_padding_choices(n, area - 8):
            zero, even = quadruple_components(n, choice)
            require(len(even) == area - 6 and max(even) == 2 * n - 8,
                    (n, area, choice, even))
            quadruple_keys.add(tuple(signature_from_components(n, zero, even)))
        quintuple_keys = {
            tuple(record["merged_constructed_key"]["descent_positions"]) for record in cell}
        require(len(binary_keys) == padding_bound(n, area) and
                len(ternary_keys) == triple_bound(n, area) and
                len(quadruple_keys) == quadruple_bound(n, area) and
                len(quintuple_keys) == len(cell) == quintuple_bound(n, area),
                (n, area, len(binary_keys), len(ternary_keys),
                 len(quadruple_keys), len(quintuple_keys)))
        key_sets = (binary_keys, ternary_keys, quadruple_keys, quintuple_keys)
        for left, right in itertools.combinations(key_sets, 2):
            require(left.isdisjoint(right), (n, area, "constructed key overlap"))
        # At fixed area a=9+m, binary and ternary keys have m+6 even descents;
        # quadruple and quintuple keys have m+3.  Their maxima separate the latter pair.
        m = area - 9
        for record in cell:
            even = record["merged_constructed_key"]["common_even_descent_positions"]
            require(len(even) == m + 3 and max(even) == 2 * n - 4,
                    (n, area, record["padding_rows"], even))
        for index, key_set in enumerate(key_sets):
            totals[index] += len(key_set)
        rows.append({
            "order": n, "area": area,
            "binary_constructed_key_count": len(binary_keys),
            "ternary_constructed_key_count": len(ternary_keys),
            "quadruple_constructed_key_count": len(quadruple_keys),
            "quintuple_constructed_key_count": len(quintuple_keys),
            "binary_even_descent_count": m + 6,
            "ternary_even_descent_count": m + 6,
            "quadruple_even_descent_count": m + 3,
            "quintuple_even_descent_count": m + 3,
            "binary_maximum_even_descent": 2 * n - 8,
            "ternary_maximum_even_descent": 2 * n - 4,
            "quadruple_maximum_even_descent": 2 * n - 8,
            "quintuple_maximum_even_descent": 2 * n - 4,
            "all_four_constructed_key_sets_pairwise_disjoint": True,
            "collision_key_lower_bound_in_cell": sum(map(len, key_sets)),
            "cardinality_weighted_deficit_lower_bound_in_cell":
                len(binary_keys) + 2 * len(ternary_keys) +
                3 * len(quadruple_keys) + 4 * len(quintuple_keys),
            "actual_full_fibers_enumerated": False,
        })
    require(totals == [EXPECTED_MIXED_BINARY_KEY_COUNT,
                       EXPECTED_MIXED_TERNARY_KEY_COUNT,
                       EXPECTED_MIXED_QUADRUPLE_KEY_COUNT,
                       EXPECTED_CONFLUENCE_REPLAY_COUNT], totals)
    return rows


def _area_census_row(area: int, groups: dict) -> dict:
    histogram = Counter(len(fiber) for fiber in groups[area].values())
    return {
        "area": area, "path_count": sum(map(len, groups[area].values())),
        "key_count": len(groups[area]),
        "key_deficit": sum(map(len, groups[area].values())) - len(groups[area]),
        "fiber_size_histogram": [
            {"fiber_size": size, "key_count": histogram[size]}
            for size in sorted(histogram)],
        "complete_for_this_order_and_area": True,
    }


def _exact_case(n: int, padding_rows: tuple[int, ...], groups: dict) -> dict:
    record = confluence_record(n, padding_rows, False, False)
    seed_area = record["seed_area"]
    merged_area = record["merged_area"]
    seed_rows = []
    for group in record["seed_constructed_keys"]:
        signature = tuple(group["descent_positions"])
        fiber = sorted(groups[seed_area][signature])
        constructed = sorted(group["words"])
        require(set(constructed) <= set(fiber), (n, padding_rows, group["seed_key_code"]))
        seed_rows.append({
            "seed_key_code": group["seed_key_code"],
            "descent_positions": list(signature),
            "constructed_family_size": group["constructed_family_size"],
            "actual_global_fiber_size": len(fiber),
            "constructed_words": constructed,
            "extra_actual_words": sorted(set(fiber) - set(constructed)),
            "missing_constructed_words": sorted(set(constructed) - set(fiber)),
            "constructed_family_saturated_here": len(fiber) == len(constructed),
            "exact_for_this_order_and_area_only": True,
        })
    merged_signature = tuple(record["merged_constructed_key"]["descent_positions"])
    merged_fiber = sorted(groups[merged_area][merged_signature])
    merged_words = sorted(record["merged_constructed_key"]["words"])
    require(merged_fiber == merged_words and len(merged_fiber) == 5,
            (n, padding_rows, merged_fiber, merged_words))
    expected_sizes = sorted(row["constructed_family_size"] for row in seed_rows)
    if n == 13 and padding_rows == (0,):
        require(sorted(row["actual_global_fiber_size"] for row in seed_rows) == [2, 5] and
                next(row for row in seed_rows if row["seed_key_code"] == "near_triple")
                ["actual_global_fiber_size"] == 5 and
                len(next(row for row in seed_rows if row["seed_key_code"] == "near_triple")
                    ["extra_actual_words"]) == 2, seed_rows)
    else:
        require(sorted(row["actual_global_fiber_size"] for row in seed_rows) == expected_sizes,
                (n, padding_rows, seed_rows))
    return {
        "order": n, "padding_rows": list(padding_rows),
        "seed_area": seed_area, "merged_area": merged_area,
        "seed_exact_global_fibers": seed_rows,
        "merged_exact_global_fiber": {
            "descent_positions": list(merged_signature),
            "constructed_family_size": 5, "actual_global_fiber_size": 5,
            "words": merged_fiber, "extra_actual_words": [],
            "constructed_family_saturated_here": True,
            "exact_for_this_order_and_area_only": True,
        },
        "all_seed_constructed_families_saturated_here":
            all(row["constructed_family_saturated_here"] for row in seed_rows),
        "general_arbitrary_order_saturation_claimed": False,
    }


def exact_path_censuses() -> dict:
    """Complete finite censuses, including the order-thirteen seed counterexample."""
    order_rows = []
    all_cases = []
    for n in (11, 12, 13):
        words = shifted_ballot_words(n)
        require(len(words) == EXPECTED_ORDER_PATH_COUNTS[n], (n, len(words)))
        groups = {area: defaultdict(list) for area in EXACT_CENSUS_AREAS[n]}
        for word in words:
            area = independent_area(word)
            if area in groups:
                signature = tuple(path_record(word)["descent_positions"])
                groups[area][signature].append(word)
        area_rows = [_area_census_row(area, groups) for area in EXACT_CENSUS_AREAS[n]]
        paddings = [()] if n < 13 else [(), (0,)]
        cases = [_exact_case(n, padding, groups) for padding in paddings]
        order_rows.append({
            "order": n, "all_shifted_ballot_paths_at_order": len(words),
            "areas_fully_censused": list(EXACT_CENSUS_AREAS[n]),
            "area_census": area_rows, "selected_exact_cases": cases,
            "other_orders_or_areas_classified": False,
        })
        all_cases.extend(cases)
    require(len(all_cases) == 4 and
            sum(not case["all_seed_constructed_families_saturated_here"]
                for case in all_cases) == 1 and
            all(case["merged_exact_global_fiber"]["actual_global_fiber_size"] == 5
                for case in all_cases), all_cases)
    return {
        "orders_fully_enumerated": [11, 12, 13], "order_censuses": order_rows,
        "selected_case_count": len(all_cases),
        "selected_cases_with_all_constructed_seeds_saturated": 3,
        "selected_cases_with_a_larger_actual_seed_fiber": 1,
        "selected_merged_keys_proved_exactly_quintuple": 4,
        "general_arbitrary_order_saturation_claimed": False,
        "seed_saturation_implied_by_merged_saturation": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "two_key_confluence_deficit_lemma": (
            "If p constructed paths occupy one key and q constructed paths occupy a "
            "different key, and a common augmentation sends all p+q paths to one key, "
            "then constructed deficit rises from (p-1)+(q-1) to p+q-1, a gain of one; "
            "this is not a monotonicity assertion about unrelated global fibers"
        ),
        "parameters": (
            "n>=11, k=n-11, y=k+6 or k+9, and F is a nonconsecutive subset of "
            "{0,...,k-2}={0,...,n-13}"
        ),
        "near_seed": (
            "The spine has R=F union {k+1,k+2,k+3,k+4,k+5,k+8}, A={k+1,k+3}. "
            "The two near members have R=F union {k+1,k+2,k+5,k+8,y,y+1}, "
            "A={k+1,y}. These three paths form one constructed key"
        ),
        "far_seed": (
            "The two far members have R=F union {k+3,k+4,k+5,k+8,y,y+1}, "
            "A={k+3,y}, and form a second constructed key"
        ),
        "two_different_seed_keys": (
            "Both seed keys have E={2r+2:r in F} union {2k+12,2k+18}. The near Z "
            "contains k+1 and also {k+3,k+5,k+6,k+8,k+9}; the far Z omits k+1"
        ),
        "noninert_common_corner": (
            "row k is at distance 1 from every near-seed support and distance 3 "
            "from every far-seed support, so it is not a common inert row"
        ),
        "five_member_confluence": (
            "After adding row k, all five paths have Z=F union (F+1) union "
            "{k,k+1,k+3,k+5,k+6,k+8,k+9} and E={2r+2:r in F} union "
            "{2k+2,2k+12,2k+18}"
        ),
        "deficit_gain": (
            "the five seed paths occupy two constructed keys, deficit 5-2=3; "
            "the five merged paths occupy one key, deficit 5-1=4, so the gain is one"
        ),
        "legality_and_suspension": (
            "the order-eleven decorations are checked against strict partitions; k "
            "NE-suspensions shift every core row by k, preserve area and shift "
            "signatures, while the pairwise nonconsecutive F rows are legally "
            "inserted as isolated positive-prefix corners"
        ),
        "quintuple_key_count": (
            "u_a(n)=binomial(n-a-2,a-9) for a>=9 and n>=2a-7; otherwise u_a(n)=0"
        ),
        "fixed_order_area_band": (
            "at order n>=11, the construction hits every integer merged area "
            "9<=a<=floor((n+7)/2)"
        ),
        "minimum_order_unique_padding": (
            "at n=2a-7 the unique padding is F={0,2,4,...,2(a-9)-2}"
        ),
        "different_quintuple_paddings_give_different_keys": (
            "padding even descents are at most 2n-24, while core even descents "
            "are 2n-20, 2n-10 and 2n-4, so E recovers F"
        ),
        "four_family_separation": (
            "at fixed area a=9+m, binary and ternary keys have m+6 even descents, "
            "whereas the new quintuple keys have m+3; quadruple keys also have "
            "m+3 but their maximum is 2n-8 rather than the quintuple maximum 2n-4"
        ),
        "at_least_quintuple_key_lower_bound": "c_a^{(5+)}(n)>=u_a(n)",
        "collision_key_lower_bound": "c_a(n)>=b_a(n)+t_a(n)+q_a(n)+u_a(n)",
        "cardinality_weighted_key_deficit": (
            "P_a(n)-K_a(n)>=b_a(n)+2t_a(n)+3q_a(n)+4u_a(n), because the four "
            "constructed key sets are pairwise disjoint and each quintuple key "
            "contributes at least four to sum_kappa(f_kappa-1)"
        ),
        "finite_exact_censuses": (
            "complete enumeration at orders eleven, twelve and thirteen proves the "
            "selected merged fibers exactly quintuple in all four saved cases. The "
            "constructed seeds are saturated in three cases; at order thirteen with "
            "F={0}, the near constructed triple has two extra actual seed paths while "
            "the far pair and merged quintuple remain exact"
        ),
        "partial_augmentation_boundary": (
            "the two extra order-thirteen seed paths already contain row k and are not "
            "inputs to the common augmentation; therefore constructed deficit gain "
            "does not imply a global deficit comparison between separate area cells"
        ),
        "general_fibers_claimed_exactly_quintuple": False,
        "six_or_larger_actual_fibers_excluded": False,
        "area_eight_or_higher_arbitrary_order_classification_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 200, "section": 206, "date": "2026-12-08",
        "title": "Mixed-cardinality core confluence and quintuple cardinality weighting",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "a mixed 3+2 noninert common-corner merger, a general two-key constructed "
            "deficit lemma, NE-suspension, nonconsecutive-subset padding, four-family "
            "even-descent separation, and complete order-eleven-to-thirteen path censuses"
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
    census = exact_path_censuses()
    theorem = arbitrary_order_theorem()
    saved = len(replays) + len(minimal) + len(high)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": theorem,
        "mixed_cardinality_confluence_replays": replays,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "mixed_binary_ternary_quadruple_quintuple_cell_separation": mixed,
        "order_eleven_to_thirteen_exact_path_censuses": census,
        "summary": {
            "mixed_cardinality_confluence_records": len(replays),
            "mixed_cardinality_confluence_cells": len({
                (row["order"], row["merged_area"]) for row in replays}),
            "minimal_order_area_records": len(minimal),
            "high_order_selected_records": len(high),
            "saved_confluence_records_including_separate_replay_sections": saved,
            "saved_seed_member_path_records_including_separate_replay_sections": 5 * saved,
            "saved_merged_member_path_records_including_separate_replay_sections": 5 * saved,
            "saved_all_member_path_records_including_separate_replay_sections": 10 * saved,
            "strict_inverse_checks_in_replay_and_minimal_sections":
                10 * (len(replays) + len(minimal)),
            "mixed_cells_checked": len(mixed),
            "mixed_binary_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] for row in mixed),
            "mixed_ternary_constructed_keys_checked":
                sum(row["ternary_constructed_key_count"] for row in mixed),
            "mixed_quadruple_constructed_keys_checked":
                sum(row["quadruple_constructed_key_count"] for row in mixed),
            "mixed_quintuple_constructed_keys_checked":
                sum(row["quintuple_constructed_key_count"] for row in mixed),
            "mixed_all_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] +
                    row["ternary_constructed_key_count"] +
                    row["quadruple_constructed_key_count"] +
                    row["quintuple_constructed_key_count"] for row in mixed),
            "complete_census_orders": [11, 12, 13],
            "complete_census_path_count": sum(EXPECTED_ORDER_PATH_COUNTS.values()),
            "selected_exact_cases": census["selected_case_count"],
            "selected_cases_with_a_larger_actual_seed_fiber":
                census["selected_cases_with_a_larger_actual_seed_fiber"],
            "selected_merged_keys_proved_exactly_quintuple":
                census["selected_merged_keys_proved_exactly_quintuple"],
            "high_order_full_fibers_enumerated": False,
            "general_actual_fibers_claimed_exactly_quintuple": False,
            "arbitrary_area_at_least_quintuple_existence_proved": True,
            "arbitrary_area_weighted_deficit_lower_bound_proved": True,
            "area_eight_classified_for_arbitrary_order": False,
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




# Round 199 helper formulas, independently rewritten for four-family separation.
def quadruple_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    validate_order(n, 10)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 11))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2
                   for left, right in zip(choice, choice[1:]))]


def quadruple_bound(n: int, area: int) -> int:
    validate_order(n, 1)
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


def binary_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {n - 5, n - 4, n - 2})
    even = {2 * row + 2 for row in padding_rows} | {2 * n - 8}
    return zero, even



if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
