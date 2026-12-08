"""Read-only standard-library replay of the Round 199 formal witness.

No project module or repository file is imported or read.  Ballot words, area,
tableau descents, strict diagrams, inverse words, even-heavy decorations, the
noninert 2+2-to-4 merger, all three constructed key families, the exact order-ten
census, and every JSON field are rebuilt here.  Normal and optimized bytes coincide.
General constructed quadruples are not claimed to be full global fibers.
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



# ROUND 199 INDEPENDENT CONFLUENCE START
CONFLUENCE_REPLAY_ORDERS = tuple(range(10, 18))
CONFLUENCE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(8, 21))
HIGH_ORDER_CASES = (
    (50, (8, 9, 10, 12, 25)),
    (1000, (8, 9, 10, 12, 25, 100)),
)
EXPECTED_CONFLUENCE_REPLAY_COUNT = 54
EXPECTED_MIXED_CELL_COUNT = 20
EXPECTED_MIXED_BINARY_KEY_COUNT = 155
EXPECTED_MIXED_TERNARY_KEY_COUNT = 51
EXPECTED_ORDER_TEN_PATH_COUNT = 184756


def confluence_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-12} of the requested size."""
    validate_order(n, 10)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 11))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2
                   for left, right in zip(choice, choice[1:]))]


def quadruple_bound(n: int, area: int) -> int:
    """Number of distinct noninert-confluence keys in the stated range."""
    validate_order(n, 1)
    require(type(area) is int and area >= 8, (n, area))
    if n < 2 * area - 6:
        return 0
    return math.comb(n - area - 2, area - 8)


def canonical_quadruple_padding_rows(area: int) -> tuple[int, ...]:
    """The unique saturated padding at minimum order n=2a-6."""
    require(type(area) is int and area >= 8, area)
    return tuple(range(0, 2 * (area - 8), 2))


def validate_padding(n: int, padding_rows: tuple[int, ...]) -> None:
    validate_order(n, 10)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 12 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))


def decoration_spec(
        n: int, padding_rows: tuple[int, ...], x_offset: int, y_offset: int,
        merged: bool) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """The explicit seed or merged decoration; offsets are relative to k=n-10."""
    validate_padding(n, padding_rows)
    require(x_offset in (1, 3) and y_offset in (6, 8),
            (n, x_offset, y_offset))
    k = n - 10
    rows = [k + 5, k + x_offset, k + x_offset + 1,
            k + y_offset, k + y_offset + 1]
    if merged:
        rows.append(k)
    support = tuple(sorted(padding_rows + tuple(rows)))
    heavy = (k + x_offset, k + y_offset)
    return support, heavy


def seed_components(
        n: int, padding_rows: tuple[int, ...], x_offset: int
) -> tuple[set[int], set[int]]:
    """The two different area-(7+m) seed signatures, before adding row k."""
    validate_padding(n, padding_rows)
    require(x_offset in (1, 3), x_offset)
    k = n - 10
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + 3, k + 5, k + 6, k + 8})
    if x_offset == 1:
        zero.add(k + 1)
    even = {2 * row + 2 for row in padding_rows} | {2 * k + 12}
    return zero, even


def confluence_components(
        n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    """The common area-(8+m) signature after the noninert merger."""
    validate_padding(n, padding_rows)
    k = n - 10
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8})
    even = {2 * row + 2 for row in padding_rows} | {2 * k + 2, 2 * k + 12}
    return zero, even


def confluence_record(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    """Replay two binary constructed keys merging into one quadruple key."""
    validate_padding(n, padding_rows)
    k = n - 10
    seed_members = []
    merged_members = []
    for x_offset in (1, 3):
        for y_offset in (6, 8):
            seed = decorated_record(
                n, *decoration_spec(n, padding_rows, x_offset, y_offset, False),
                check_strict_inverse, include_partition)
            merged = decorated_record(
                n, *decoration_spec(n, padding_rows, x_offset, y_offset, True),
                check_strict_inverse, include_partition)
            seed_zero, seed_even = seed_components(n, padding_rows, x_offset)
            merged_zero, merged_even = confluence_components(n, padding_rows)
            for record, zero, even, area in (
                    (seed, seed_zero, seed_even, 7 + len(padding_rows)),
                    (merged, merged_zero, merged_even, 8 + len(padding_rows))):
                require(record["area"] == area and
                        set(record["odd_zero_rows"]) == zero and
                        set(record["even_descent_positions"]) == even and
                        record["descent_positions"] ==
                        signature_from_components(n, zero, even),
                        (n, padding_rows, x_offset, y_offset, record, zero, even))
            require(merged["area"] == seed["area"] + 1 and
                    set(merged["even_descent_positions"]) -
                    set(seed["even_descent_positions"]) == {2 * k + 2},
                    (n, padding_rows, x_offset, y_offset))
            expected_zero_increment = {k} if x_offset == 1 else {k, k + 1}
            require(set(merged["odd_zero_rows"]) -
                    set(seed["odd_zero_rows"]) == expected_zero_increment,
                    (n, padding_rows, x_offset, y_offset))
            for record in (seed, merged):
                record["x_offset_from_k"] = x_offset
                record["y_offset_from_k"] = y_offset
                record["seed_pair_code"] = "near" if x_offset == 1 else "far"
            merged["odd_zero_rows_added_by_merge"] = sorted(expected_zero_increment)
            merged["even_descents_added_by_merge"] = [2 * k + 2]
            seed_members.append(seed)
            merged_members.append(merged)

    seed_groups = []
    for x_offset in (1, 3):
        members = [row for row in seed_members if row["x_offset_from_k"] == x_offset]
        zero, even = seed_components(n, padding_rows, x_offset)
        signature = signature_from_components(n, zero, even)
        require(len(members) == 2 and len({row["word"] for row in members}) == 2 and
                all(row["descent_positions"] == signature for row in members),
                (n, padding_rows, x_offset, members))
        seed_groups.append({
            "x_offset_from_k": x_offset,
            "seed_pair_code": "near" if x_offset == 1 else "far",
            "descent_positions": signature,
            "words": sorted(row["word"] for row in members),
            "common_odd_zero_rows": sorted(zero),
            "common_even_descent_positions": sorted(even),
            "constructed_pair_size": 2,
            "actual_global_fiber_size_claimed": False,
        })
    merged_zero, merged_even = confluence_components(n, padding_rows)
    merged_signature = signature_from_components(n, merged_zero, merged_even)
    require(len({row["word"] for row in seed_members + merged_members}) == 8 and
            len({tuple(row["descent_positions"]) for row in seed_members}) == 2 and
            len({tuple(row["descent_positions"]) for row in merged_members}) == 1 and
            all(row["descent_positions"] == merged_signature for row in merged_members),
            (n, padding_rows))
    require(seed_groups[0]["descent_positions"] != seed_groups[1]["descent_positions"] and
            k + 1 in seed_groups[0]["common_odd_zero_rows"] and
            k + 1 not in seed_groups[1]["common_odd_zero_rows"],
            (n, padding_rows, seed_groups))
    return {
        "order": n, "seed_area": 7 + len(padding_rows),
        "merged_area": 8 + len(padding_rows),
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
            "constructed_family_size": 4,
            "proved_actual_global_fiber_size_at_least": 4,
            "actual_global_fiber_size_claimed": False,
        },
        "constructed_seed_path_count": 4, "constructed_seed_key_count": 2,
        "constructed_merged_path_count": 4, "constructed_merged_key_count": 1,
        "constructed_seed_deficit": 2, "constructed_merged_deficit": 3,
        "confluence_deficit_gain": 1,
        "general_fiber_claimed_exactly_quadruple": False,
    }


def confluence_replays() -> list[dict]:
    """All stated small-order paddings, with strict inverse checks on all eight paths."""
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
        require(len(signatures) == len(cell) == quadruple_bound(n, area),
                (n, area, len(signatures), len(cell), quadruple_bound(n, area)))
        for record in cell:
            rows = record["padding_rows"]
            even = set(record["merged_constructed_key"]["common_even_descent_positions"])
            require(even - {2 * row + 2 for row in rows} == {2 * n - 18, 2 * n - 8} and
                    all(2 * row + 2 <= 2 * n - 22 for row in rows),
                    (n, area, rows, even))
    return records


def minimal_area_replays() -> list[dict]:
    """One minimum-order replay for every merged area from eight through twenty."""
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 6
        record = confluence_record(n, canonical_quadruple_padding_rows(area), True, True)
        require(record["padding_rows"] == list(canonical_quadruple_padding_rows(area)) and
                len(confluence_padding_choices(n, area - 8)) == 1 and
                quadruple_bound(n, area) == 1, (n, area))
        record["minimal_order_for_this_general_construction"] = True
        result.append(record)
    return result


def high_order_replays() -> list[dict]:
    """High-order arithmetic and word checks without full inverse enumeration."""
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = confluence_record(
                n, canonical_quadruple_padding_rows(area), False, False)
            record["arithmetic_quadruple_bound"] = quadruple_bound(n, area)
            record["full_area_fiber_enumerated"] = False
            record["strict_partition_inverse_replayed"] = False
            result.append(record)
    return result


def binary_components(n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {n - 5, n - 4, n - 2})
    even = {2 * row + 2 for row in padding_rows} | {2 * n - 8}
    return zero, even


def mixed_cell_separation(records: list[dict]) -> list[dict]:
    """Replay all three constructed key sets in every saved confluence cell."""
    cells: dict[tuple[int, int], list[dict]] = {}
    for record in records:
        cells.setdefault((record["order"], record["merged_area"]), []).append(record)
    rows = []
    totals = [0, 0, 0]
    for (n, area), cell in sorted(cells.items()):
        binary_keys = set()
        for choice in padding_choices(n, area - 4):
            zero, even = binary_components(n, choice)
            require(len(even) == area - 3, (n, area, choice, even))
            binary_keys.add(tuple(signature_from_components(n, zero, even)))
        ternary_keys = set()
        for choice in triple_padding_choices(n, area - 6):
            zero, even = hhh_components(n, choice)
            require(len(even) == area - 3 and max(even) == 2 * n - 4,
                    (n, area, choice, even))
            ternary_keys.add(tuple(signature_from_components(n, zero, even)))
        quadruple_keys = {
            tuple(record["merged_constructed_key"]["descent_positions"]) for record in cell}
        require(len(binary_keys) == padding_bound(n, area) and
                len(ternary_keys) == triple_bound(n, area) and
                len(quadruple_keys) == len(cell) == quadruple_bound(n, area),
                (n, area, len(binary_keys), len(ternary_keys), len(quadruple_keys)))
        require(binary_keys.isdisjoint(ternary_keys) and
                binary_keys.isdisjoint(quadruple_keys) and
                ternary_keys.isdisjoint(quadruple_keys),
                (n, area, "constructed key overlap"))
        # At fixed area a=8+m, binary and quadruple keys have m+5 and m+2 even
        # descents respectively; their common maximum 2n-8 is not enough to separate them.
        m = area - 8
        for record in cell:
            even = record["merged_constructed_key"]["common_even_descent_positions"]
            require(len(even) == m + 2 and max(even) == 2 * n - 8,
                    (n, area, record["padding_rows"], even))
        totals[0] += len(binary_keys)
        totals[1] += len(ternary_keys)
        totals[2] += len(quadruple_keys)
        rows.append({
            "order": n, "area": area,
            "binary_constructed_key_count": len(binary_keys),
            "ternary_constructed_key_count": len(ternary_keys),
            "quadruple_constructed_key_count": len(quadruple_keys),
            "binary_even_descent_count": m + 5,
            "quadruple_even_descent_count": m + 2,
            "binary_and_quadruple_maximum_even_descent": 2 * n - 8,
            "ternary_maximum_even_descent": 2 * n - 4,
            "all_three_constructed_key_sets_pairwise_disjoint": True,
            "collision_key_lower_bound_in_cell":
                len(binary_keys) + len(ternary_keys) + len(quadruple_keys),
            "cardinality_weighted_deficit_lower_bound_in_cell":
                len(binary_keys) + 2 * len(ternary_keys) + 3 * len(quadruple_keys),
            "actual_full_fibers_enumerated": False,
        })
    require(totals == [EXPECTED_MIXED_BINARY_KEY_COUNT,
                       EXPECTED_MIXED_TERNARY_KEY_COUNT,
                       EXPECTED_CONFLUENCE_REPLAY_COUNT], totals)
    return rows


def order_ten_exact_census() -> dict:
    """Complete finite path census for the two seed cells and the merged cell."""
    target = confluence_record(10, (), False, False)
    target_seed_signatures = {
        tuple(group["descent_positions"]) for group in target["seed_constructed_keys"]}
    target_merged_signature = tuple(target["merged_constructed_key"]["descent_positions"])
    words = shifted_ballot_words(10)
    require(len(words) == EXPECTED_ORDER_TEN_PATH_COUNT, len(words))
    groups = {7: defaultdict(list), 8: defaultdict(list)}
    for word in words:
        area = independent_area(word)
        if area in groups:
            signature = tuple(path_record(word)["descent_positions"])
            groups[area][signature].append(word)
    area_rows = []
    for area in (7, 8):
        histogram = Counter(len(fiber) for fiber in groups[area].values())
        area_rows.append({
            "area": area, "path_count": sum(map(len, groups[area].values())),
            "key_count": len(groups[area]),
            "key_deficit": sum(map(len, groups[area].values())) - len(groups[area]),
            "fiber_size_histogram": [
                {"fiber_size": size, "key_count": histogram[size]}
                for size in sorted(histogram)],
            "complete_for_this_order_and_area": True,
        })
    exact_seeds = []
    for group in target["seed_constructed_keys"]:
        signature = tuple(group["descent_positions"])
        fiber = sorted(groups[7][signature])
        require(signature in target_seed_signatures and len(fiber) == 2 and
                fiber == group["words"], (signature, fiber, group["words"]))
        exact_seeds.append({
            "descent_positions": list(signature), "actual_global_fiber_size": 2,
            "words": fiber, "exact_for_order_ten_area_seven_only": True,
        })
    merged_fiber = sorted(groups[8][target_merged_signature])
    require(len(merged_fiber) == 4 and
            merged_fiber == target["merged_constructed_key"]["words"], merged_fiber)
    return {
        "order": 10, "areas_fully_censused": [7, 8],
        "all_shifted_ballot_paths_at_order": len(words),
        "area_census": area_rows,
        "seed_exact_global_fibers": exact_seeds,
        "merged_exact_global_fiber": {
            "descent_positions": list(target_merged_signature),
            "actual_global_fiber_size": 4, "words": merged_fiber,
            "exact_for_order_ten_area_eight_only": True,
        },
        "other_orders_or_areas_classified": False,
        "general_arbitrary_order_saturation_claimed": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "parameters": (
            "n>=10, k=n-10, x=k+1 or k+3, y=k+6 or k+8, and F is a "
            "nonconsecutive subset of {0,...,k-2}={0,...,n-12}"
        ),
        "seed_support_and_heavy_rows": (
            "R^-_{x,y}(F)=F union {k+5,x,x+1,y,y+1}, A_{x,y}={x,y}; "
            "area=7+|F|"
        ),
        "merged_support_and_heavy_rows": (
            "R_{x,y}(F)={k} union R^-_{x,y}(F), same heavy rows; area=8+|F|"
        ),
        "two_different_seed_keys": (
            "For fixed x, the two y choices have one key. The x=k+1 seed has "
            "Z^-_near=F union (F+1) union {k+1,k+3,k+5,k+6,k+8}; "
            "the x=k+3 seed omits k+1. Both have E^-={2r+2:r in F} union {2k+12}"
        ),
        "noninert_common_corner": (
            "row k is at distance 1 from every near-seed support and distance 3 "
            "from every far-seed support, so it is not a common inert row"
        ),
        "four_member_confluence": (
            "After adding row k, all four paths have Z=F union (F+1) union "
            "{k,k+1,k+3,k+5,k+6,k+8} and E={2r+2:r in F} union {2k+2,2k+12}"
        ),
        "deficit_gain": (
            "the four seed paths occupy two constructed keys, deficit 4-2=2; "
            "the four merged paths occupy one key, deficit 4-1=3, so confluence adds one"
        ),
        "legality_and_suspension": (
            "the order-ten decorations are checked against strict partitions; k "
            "NE-suspensions shift every core row by k, preserve area and shift "
            "signatures, while the pairwise nonconsecutive F rows are legally "
            "inserted as isolated positive-prefix corners"
        ),
        "quadruple_key_count": (
            "q_a(n)=binomial(n-a-2,a-8) for a>=8 and n>=2a-6; otherwise q_a(n)=0"
        ),
        "fixed_order_area_band": (
            "at order n>=10, the construction hits every integer merged area "
            "8<=a<=floor((n+6)/2)"
        ),
        "minimum_order_unique_padding": (
            "at n=2a-6 the unique padding is F={0,2,4,...,2(a-8)-2}"
        ),
        "different_quadruple_paddings_give_different_keys": (
            "padding even descents are at most 2n-22, while core even descents "
            "are 2n-18 and 2n-8, so E recovers F"
        ),
        "binary_quadruple_separation": (
            "at fixed area a=8+m, Round 197 binary keys have m+5 even descents "
            "and the new quadruple keys have m+2; equality is impossible even "
            "though both have maximum even descent 2n-8"
        ),
        "ternary_quadruple_separation": (
            "HHH ternary keys have maximum even descent 2n-4, whereas quadruple "
            "keys have maximum 2n-8"
        ),
        "at_least_quadruple_key_lower_bound": "c_a^{(4+)}(n)>=q_a(n)",
        "collision_key_lower_bound": "c_a(n)>=b_a(n)+t_a(n)+q_a(n)",
        "cardinality_weighted_key_deficit": (
            "P_a(n)-K_a(n)>=b_a(n)+2t_a(n)+3q_a(n), because the three "
            "constructed key sets are pairwise disjoint and each quadruple key "
            "contributes at least three to sum_kappa(f_kappa-1)"
        ),
        "order_ten_exact_saturation": (
            "a separate complete census of all 184756 order-ten shifted ballot "
            "words proves that the two seed keys have exactly two global paths "
            "and the merged key has exactly four; this is only order ten, areas 7 and 8"
        ),
        "general_fibers_claimed_exactly_quadruple": False,
        "five_or_larger_actual_fibers_excluded": False,
        "area_seven_or_higher_arbitrary_order_classification_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 199, "section": 205, "date": "2026-12-08",
        "title": "Noninert core confluence and quadruple cardinality weighting",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "a noninert common-corner merger of two distinct binary signatures, "
            "NE-suspension, nonconsecutive-subset padding, even-descent cardinality "
            "separation, and a complete order-ten finite path census"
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
    census = order_ten_exact_census()
    theorem = arbitrary_order_theorem()
    saved = len(replays) + len(minimal) + len(high)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": theorem,
        "noninert_confluence_replays": replays,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "mixed_binary_ternary_quadruple_cell_separation": mixed,
        "order_ten_exact_path_census": census,
        "summary": {
            "noninert_confluence_records": len(replays),
            "noninert_confluence_cells": len({(row["order"], row["merged_area"])
                                               for row in replays}),
            "minimal_order_area_records": len(minimal),
            "high_order_selected_records": len(high),
            "saved_confluence_records_including_separate_replay_sections": saved,
            "saved_seed_member_path_records_including_separate_replay_sections": 4 * saved,
            "saved_merged_member_path_records_including_separate_replay_sections": 4 * saved,
            "saved_all_member_path_records_including_separate_replay_sections": 8 * saved,
            "strict_inverse_checks_in_replay_and_minimal_sections":
                8 * (len(replays) + len(minimal)),
            "mixed_cells_checked": len(mixed),
            "mixed_binary_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] for row in mixed),
            "mixed_ternary_constructed_keys_checked":
                sum(row["ternary_constructed_key_count"] for row in mixed),
            "mixed_quadruple_constructed_keys_checked":
                sum(row["quadruple_constructed_key_count"] for row in mixed),
            "mixed_all_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] +
                    row["ternary_constructed_key_count"] +
                    row["quadruple_constructed_key_count"] for row in mixed),
            "order_ten_complete_path_count": census["all_shifted_ballot_paths_at_order"],
            "order_ten_seed_keys_proved_exactly_binary": 2,
            "order_ten_merged_key_proved_exactly_quadruple": 1,
            "high_order_full_fibers_enumerated": False,
            "general_actual_fibers_claimed_exactly_quadruple": False,
            "arbitrary_area_at_least_quadruple_existence_proved": True,
            "arbitrary_area_weighted_deficit_lower_bound_proved": True,
            "area_seven_classified_for_arbitrary_order": False,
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
