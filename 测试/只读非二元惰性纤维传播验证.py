"""Read-only standard-library replay of the Round 198 formal witness.

No project module or repository file is imported or read.  Ballot words, area,
tableau descents, strict diagrams, inverse words, even-heavy decorations, HHH
paddings, binary/ternary key separation, and every JSON field are rebuilt here.
Normal and optimized bytes coincide.  Constructed triples are not full fibers.
"""
from __future__ import annotations

from collections import defaultdict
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


def triple_padding_replays() -> list[dict]:
    triples = []
    for n in TRIPLE_REPLAY_ORDERS:
        for added in range(TRIPLE_REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in triple_padding_choices(n, added):
                triples.append(padding_triple(n, choice, True, True))
    require(len(triples) == EXPECTED_TRIPLE_REPLAY_COUNT, len(triples))
    cells = {}
    for triple in triples:
        cells.setdefault((triple["order"], triple["area"]), []).append(triple)
    require(len(cells) == EXPECTED_MIXED_CELL_COUNT, len(cells))
    for (n, area), cell in cells.items():
        signatures = {tuple(triple["constructed_collision_key"]["descent_positions"])
                      for triple in cell}
        require(len(signatures) == len(cell) == triple_bound(n, area),
                (n, area, len(signatures), len(cell), triple_bound(n, area)))
        for triple in cell:
            even = triple["common_even_descent_positions"]
            padding_even = {2 * row + 2 for row in triple["padding_rows"]}
            require(set(even) - padding_even ==
                    {2 * n - 16, 2 * n - 10, 2 * n - 4} and
                    all(2 * row + 2 <= 2 * n - 20
                        for row in triple["padding_rows"]),
                    (n, area, triple["padding_rows"], even))
    return triples


def minimal_area_replays() -> list[dict]:
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 3
        triple = padding_triple(n, canonical_triple_padding_rows(area), True, True)
        require(triple["padding_rows"] == list(canonical_triple_padding_rows(area)) and
                len(triple_padding_choices(n, area - 6)) == 1 and
                triple_bound(n, area) == 1, (n, area))
        triple["minimal_order_for_this_general_construction"] = True
        result.append(triple)
    return result


def high_order_replays() -> list[dict]:
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            triple = padding_triple(n, canonical_triple_padding_rows(area), False, False)
            triple["arithmetic_triple_bound"] = triple_bound(n, area)
            triple["full_area_fiber_enumerated"] = False
            triple["strict_partition_inverse_replayed"] = False
            result.append(triple)
    return result


def mixed_cell_separation(triples: list[dict]) -> list[dict]:
    cells = {}
    for triple in triples:
        cells.setdefault((triple["order"], triple["area"]), []).append(triple)
    rows = []
    total_binary = 0
    for (n, area), cell in sorted(cells.items()):
        binary_keys = set()
        for choice in padding_choices(n, area - 4):
            pair = padding_pair(n, choice, False, False)
            signature = tuple(pair["constructed_collision_key"]["descent_positions"])
            require(max(pair["common_even_descent_positions"]) == 2 * n - 8,
                    (n, area, choice, pair["common_even_descent_positions"]))
            binary_keys.add(signature)
        ternary_keys = {tuple(triple["constructed_collision_key"]["descent_positions"])
                        for triple in cell}
        require(all(max(triple["common_even_descent_positions"]) == 2 * n - 4
                    for triple in cell), (n, area))
        require(len(binary_keys) == padding_bound(n, area) and
                len(ternary_keys) == len(cell) == triple_bound(n, area) and
                binary_keys.isdisjoint(ternary_keys),
                (n, area, len(binary_keys), len(ternary_keys), len(cell)))
        total_binary += len(binary_keys)
        rows.append({
            "order": n, "area": area,
            "binary_constructed_key_count": len(binary_keys),
            "ternary_constructed_key_count": len(ternary_keys),
            "binary_maximum_even_descent": 2 * n - 8,
            "ternary_maximum_even_descent": 2 * n - 4,
            "constructed_key_sets_disjoint": True,
            "collision_key_lower_bound_in_cell": len(binary_keys) + len(ternary_keys),
            "cardinality_weighted_deficit_lower_bound_in_cell":
                len(binary_keys) + 2 * len(ternary_keys),
            "actual_full_fibers_enumerated": False,
        })
    require(total_binary == EXPECTED_MIXED_BINARY_KEY_COUNT, total_binary)
    return rows


def area_six_consistency_checks() -> list[dict]:
    rows = []
    for n in AREA_SIX_CONSISTENCY_ORDERS:
        binary_constructed = padding_bound(n, 6)
        ternary_constructed = triple_bound(n, 6)
        exact_binary = (3 * n * n - 25 * n + 44) // 2
        require(ternary_constructed == 1 and
                exact_binary - binary_constructed == (n - 6) * (n + 1),
                (n, binary_constructed, ternary_constructed, exact_binary))
        rows.append({
            "order": n, "area": 6,
            "binary_constructed_key_lower_bound": binary_constructed,
            "ternary_constructed_key_lower_bound": ternary_constructed,
            "combined_collision_key_lower_bound": binary_constructed + 1,
            "combined_weighted_deficit_lower_bound": binary_constructed + 2,
            "proved_exact_binary_collision_class_count": exact_binary,
            "proved_exact_nonbinary_collision_class_count": 1,
            "proved_exact_collision_class_count": exact_binary + 1,
            "proved_exact_key_deficit": exact_binary + 2,
            "exact_collision_count_minus_new_bound": exact_binary - binary_constructed,
            "exact_deficit_minus_new_bound": exact_binary - binary_constructed,
            "old_exact_formulas_replaced": False,
        })
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "finite_family_inert_propagation": (
            "For any finite family of pairwise distinct legal even-heavy decorations "
            "with one common complete descent signature, every common legally "
            "augmentable nonterminal row at distance at least two from every support "
            "adds {r,r+1} to every Z set and 2r+2 to every E set; distinctness, "
            "signature equality and family cardinality persist, and every area rises by one"
        ),
        "independent_repetition": (
            "The augmentation can be repeated at pairwise nonadjacent rows isolated "
            "from the original cores; no saved target or actual fiber census is read"
        ),
        "hhh_seed": (
            "For n>=9, S={n-9,n-6,n-3}, h in {n-8,n-5,n-2}, "
            "R_h={h,h+1} union S and A={h} give the unique area-six HHH triple"
        ),
        "padding_choices": "nonconsecutive subsets F of {0,...,n-11} of size m",
        "padded_support": "R_h(F)=F union {h,h+1} union S; A={h}",
        "padded_common_zero_formula": (
            "Z_3(F)=F union (F+1) union "
            "{n-9,n-8,n-6,n-5,n-3,n-2}"
        ),
        "padded_common_even_formula": (
            "E_3(F)={2r+2:r in F} union {2n-16,2n-10,2n-4}"
        ),
        "ternary_constructed_key_bound": (
            "t_a(n)=binomial(n-a-3,a-6) for a>=6 and n>=2a-3; otherwise t_a(n)=0"
        ),
        "fixed_order_area_band": (
            "at order n>=9, the HHH construction hits every integer area "
            "6<=a<=floor((n+3)/2)"
        ),
        "minimum_order_unique_padding": (
            "at n=2a-3 the unique padding is F={0,2,4,...,2(a-6)-2}"
        ),
        "different_ternary_paddings_give_different_keys": (
            "padding even descents are at most 2n-20 while core even descents "
            "start at 2n-16, so E_3(F) recovers F"
        ),
        "binary_ternary_key_separation": (
            "Round 197 binary keys have max E_b=2n-8, whereas HHH ternary keys "
            "have max E_3=2n-4; their constructed key sets are disjoint"
        ),
        "collision_key_lower_bound": (
            "c_a(n)>=b_a(n)+t_a(n), where b_a(n)=binomial(n-a-1,a-4)"
        ),
        "at_least_ternary_key_lower_bound": "c_a^{(3+)}(n)>=t_a(n)",
        "cardinality_weighted_key_deficit": (
            "P_a(n)-K_a(n)=sum_kappa(f_kappa-1)>=b_a(n)+2t_a(n), "
            "because each binary constructed key contributes at least one and each "
            "disjoint ternary constructed key contributes at least two"
        ),
        "area_six_exact_minus_combined_bounds": "(n-6)(n+1) for n>=9",
        "constructed_fibers_are_not_claimed_to_be_exactly_ternary": True,
        "larger_actual_fibers_excluded": False,
        "area_seven_or_higher_complete_classification_claimed": False,
        "old_area_six_exact_formulas_replaced": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 198, "section": 204, "date": "2026-12-08",
        "title": "Nonbinary inert-fiber propagation and cardinality-weighted key deficit",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "finite-family isolated-corner propagation, the HHH three-heavy-row "
            "interface, nonconsecutive-subset stars and bars, maximum even-descent "
            "key separation, and fiber-cardinality weighting"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "packaging_deferred_until_after_round_205": True,
    }


def build_analysis() -> dict:
    triples = triple_padding_replays()
    minimal = minimal_area_replays()
    high = high_order_replays()
    mixed = mixed_cell_separation(triples)
    consistency = area_six_consistency_checks()
    theorem = arbitrary_order_theorem()
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": theorem,
        "nonconsecutive_hhh_padding_replays": triples,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "mixed_binary_ternary_cell_separation": mixed,
        "old_area_six_exact_formula_consistency": consistency,
        "summary": {
            "hhh_padding_triples": len(triples),
            "hhh_padding_cells": len({(row["order"], row["area"]) for row in triples}),
            "minimal_order_area_triples": len(minimal),
            "high_order_selected_triples": len(high),
            "saved_constructed_triple_records_including_separate_replay_sections":
                len(triples) + len(minimal) + len(high),
            "saved_member_path_records_including_separate_replay_sections":
                3 * (len(triples) + len(minimal) + len(high)),
            "mixed_cells_checked": len(mixed),
            "mixed_binary_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] for row in mixed),
            "mixed_ternary_constructed_keys_checked":
                sum(row["ternary_constructed_key_count"] for row in mixed),
            "mixed_all_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] +
                    row["ternary_constructed_key_count"] for row in mixed),
            "area_six_consistency_rows": len(consistency),
            "strict_inverse_checks_in_padding_and_minimal_sections":
                3 * (len(triples) + len(minimal)),
            "high_order_full_fibers_enumerated": False,
            "actual_fibers_claimed_exactly_ternary": False,
            "arbitrary_area_at_least_ternary_existence_proved": True,
            "arbitrary_area_weighted_deficit_lower_bound_proved": True,
            "area_seven_classified": False,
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


# ROUND 198 INDEPENDENT CONSTRUCTION END


if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
