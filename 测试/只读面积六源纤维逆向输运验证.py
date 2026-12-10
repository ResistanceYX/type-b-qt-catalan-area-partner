"""Read-only standard-library replay of the Round 210 formal witness.

No project module or repository file is imported or read. Path enumeration,
area, descents, strict partitions, loss reduction and augmentation are rebuilt
independently, including the complete seven-family area-six decoder.
Normal and optimized runs emit identical canonical bytes; no file is read or written.
"""
from __future__ import annotations
import collections
import functools
import hashlib
import itertools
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


word_area = independent_area


def enumerate_all_words(n: int) -> list[str]:
    require(type(n) is int and n >= 1, n)
    out = []
    def visit(x: int, y: int, prefix: str) -> None:
        if len(prefix) == 2 * n:
            out.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")
    visit(0, 0, "")
    return out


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
    require(type(n) is int and n >= 1, n)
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
    for r, part in enumerate(mu):
        require(all((r, r + offset) in shifted for offset in range(part)), mu)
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
    require(type(n) is int and n >= 1, n)
    return tuple(range(2 * n - 1, 0, -2))


def strict_losses(n: int, word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    partition = root_filter_partition(n, word)
    delta = staircase(n)
    losses = tuple(delta[row] - (partition[row] if row < len(partition) else 0)
                   for row in range(n))
    require(sum(losses) == independent_area(word), (n, word, partition, losses))
    return partition, losses


def reduced_loss_word(n: int, word: str, row: int) -> str | None:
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
    delta = staircase(n)
    if any(candidate[i] > delta[i] for i in range(len(candidate))):
        return None
    try:
        source = path_from_partition(n, tuple(candidate))
    except VerificationError:
        return None
    require(independent_area(source) == independent_area(word) - 1,
            (n, word, row, source))
    return source


def augmented_loss_word(n: int, word: str, row: int) -> tuple[str | None, str]:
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
    try:
        target = path_from_partition(n, tuple(candidate))
    except VerificationError as error:
        return None, "strict_inverse_" + str(error.args[0])
    require(independent_area(target) == independent_area(word) + 1,
            (n, word, row, target))
    return target, "legal"


# Independent complete area-six seven-family decoder.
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


def area_six_signature_from_components(components: tuple[set[int], set[int]]) -> list[int]:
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
    return area_six_signature_from_components(six_corner_components(n, rows))


def heavy_signature(n: int, h: int, singles: tuple[int, int, int]) -> list[int]:
    return area_six_signature_from_components(heavy_components(n, h, singles))


def double_signature(n: int, i: int, k: int) -> list[int]:
    return area_six_signature_from_components(double_components(n, i, k))


def separated_signature(n: int, h: int, k: int) -> list[int]:
    return area_six_signature_from_components(separated_components(n, h, k))


def triple_signature(n: int, i: int) -> list[int]:
    return area_six_signature_from_components(triple_components(n, i))


def terminal_signature(n: int, k: int, l: int) -> list[int]:
    return area_six_signature_from_components(terminal_components(n, k, l))


def exceptional_signature(n: int) -> list[int]:
    return area_six_signature_from_components(exceptional_components(n))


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

def area_six_path_count(n: int) -> int:
    validate_order(n)
    return (binomial(n, 6) + 4 * binomial(n - 1, 4) + (n - 2) ** 2
            + 2 * binomial(n - 2, 2) + int(n >= 3))


def area_six_binary_collision_class_count(n: int) -> int:
    validate_order(n)
    if n <= 5:
        return 0
    if n in (6, 7, 8):
        return (3, 11, 21)[n - 6]
    return (3 * n * n - 25 * n + 44) // 2


def area_six_collision_class_count(n: int) -> int:
    return area_six_binary_collision_class_count(n) + int(n >= 9)


def area_six_key_count(n: int) -> int:
    return (area_six_path_count(n) - area_six_binary_collision_class_count(n)
            - 2 * int(n >= 9))


# Shared Round-210 mathematical body, with no project imports.
ROUND209_SOURCE_FIBERS = (('zs001',
  (1, 3, 5, 7, 9, 11, 13, 16, 19, 23),
  ('NENENENENENENENNEENENNNENN', 'NENENENENENENENNENNEENNEEE')),
 ('zs002', (1, 3, 5, 7, 9, 11, 14, 16, 18, 20, 23), ('NENENENENENENNENENENENNEEE',)),
 ('zs003',
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 22),
  ('NENENENENENENNENEENENNENNN', 'NENENENENENENNENENNEENEENN')),
 ('zs004', (1, 3, 5, 7, 9, 11, 14, 16, 19, 22, 24), ('NENENENENENENNENENNEENENEE',)),
 ('zs005', (1, 3, 5, 7, 9, 11, 14, 16, 19, 23, 25), ('NENENENENENENNENEENENNNENE',)),
 ('zs006',
  (1, 3, 5, 7, 9, 11, 14, 17, 19, 23),
  ('NENENENENENENNEENENENNNENN', 'NENENENENENENNENNENEEENENN')),
 ('zs007', (1, 3, 5, 7, 9, 11, 14, 19, 23), ('NENENENENENENNEENNNEENNEEE',)),
 ('zs008', (1, 3, 5, 7, 9, 11, 15, 17, 20, 23), ('NENENENENENENNNENEENEENENN',)),
 ('zs009', (1, 3, 5, 7, 9, 11, 15, 18, 20, 22), ('NENENENENENENNNEENENENEENN',)),
 ('zs010', (1, 3, 5, 7, 9, 11, 15, 18, 20, 22, 24), ('NENENENENENENNNEENENENENEE',)),
 ('zs011', (1, 3, 5, 7, 9, 11, 15, 18, 23), ('NENENENENENENNNEENEENNNEEE',)),
 ('zs012', (1, 3, 5, 7, 9, 11, 15, 19, 21), ('NENENENENENENNNEEENENENNNN',)),
 ('zs013',
  (1, 3, 5, 7, 9, 11, 15, 19, 22, 25),
  ('NENENENENENENNNEEENENNENNE', 'NENENENENENENNNEENNEENEENE')),
 ('zs014',
  (1, 3, 5, 7, 9, 11, 15, 19, 23),
  ('NENENENENENENNNEEENENNNEEN', 'NENENENENENENNNEENNEEENENN')),
 ('zs015', (1, 3, 5, 7, 9, 11, 15, 19, 24), ('NENENENENENENNNEENNEEENNEE',)),
 ('zs016', (1, 3, 5, 7, 9, 11, 15, 20, 23), ('NENENENENENENNNEEENNENNEEE',)),
 ('zs017',
  (1, 3, 5, 7, 9, 12, 15, 18, 20, 23),
  ('NENENENENENNEENENNENENNEEN', 'NENENENENENNENNEENENEENENN')),
 ('zs018',
  (1, 3, 5, 7, 9, 12, 15, 19, 22, 24),
  ('NENENENENENNEENENNNEENENEN', 'NENENENENENNENNEEENENNENEN')),
 ('zs019', (1, 3, 5, 7, 9, 12, 15, 19, 23, 25), ('NENENENENENNENNEENNEEENENE',)),
 ('zs020', (1, 3, 5, 7, 9, 13, 15, 18, 20, 23, 25), ('NENENENENENNNENEENENEENENE',)),
 ('zs021', (1, 3, 5, 7, 9, 13, 15, 18, 21, 23), ('NENENENENENNNENEENEENENENN',)),
 ('zs022', (1, 3, 5, 7, 9, 13, 15, 19, 21, 24), ('NENENENENENNNENEEENENENNEN',)),
 ('zs023', (1, 3, 5, 7, 9, 13, 15, 19, 22), ('NENENENENENNNENEEENENNEENN',)),
 ('zs024', (1, 3, 5, 7, 9, 13, 15, 19, 22, 24), ('NENENENENENNNENEEENENNENEE',)),
 ('zs025', (1, 3, 5, 7, 9, 13, 15, 20, 23), ('NENENENENENNNENEEENNEENENN',)),
 ('zs026', (1, 3, 5, 7, 9, 13, 16, 18, 20, 23), ('NENENENENENNNEENENENEENENN',)),
 ('zs027', (1, 3, 5, 7, 9, 13, 16, 19, 22, 24), ('NENENENENENNNEENEENENNENEN',)),
 ('zs028', (1, 3, 5, 7, 10, 13, 15, 19, 23), ('NENENENENNEENENENNNEENNEEE',)),
 ('zs029', (1, 3, 5, 8, 10, 13, 15, 18, 20, 23), ('NENENENNENEENENENNENENNEEE',)),
 ('zs030', (1, 3, 5, 8, 10, 13, 15, 19, 22, 24), ('NENENENNENEENENENNNEENENEE',)),
 ('zs031', (1, 3, 5, 8, 11, 13, 15, 19, 23), ('NENENENNEENENENENNNEENNEEE',)),
 ('zs032',
  (1, 3, 5, 8, 11, 15, 18, 20, 23),
  ('NENENENNEENENNNEENENEENENN', 'NENENENNENNEEENENNENEENENN')),
 ('zs033',
  (1, 3, 5, 8, 11, 15, 19, 23, 25),
  ('NENENENNEENENNNEENNEEENENE', 'NENENENNENNEEENENNNEEENENE')),
 ('zs034', (1, 3, 5, 9, 11, 15, 17, 20, 23), ('NENENENNNENEEENENENNEENENN',)),
 ('zs035', (1, 3, 5, 9, 11, 15, 18, 20, 23, 25), ('NENENENNNENEEENENNENEENENE',)),
 ('zs036', (1, 3, 5, 9, 11, 15, 18, 21, 23), ('NENENENNNENEEENENNEENENENN',)),
 ('zs037', (1, 3, 5, 9, 12, 15, 18, 20, 23), ('NENENENNNEENEENENNENEENENN',)),
 ('zs038', (1, 3, 5, 9, 12, 15, 19, 23, 25), ('NENENENNNEENEENENNNEEENENE',)),
 ('zs039', (1, 3, 5, 9, 13, 15, 17, 20, 23), ('NENENENNNEEENENENENNENNEEE',)),
 ('zs040', (1, 3, 5, 9, 13, 15, 18, 20, 22, 24), ('NENENENNNEEENENENNENENENEE',)),
 ('zs041', (1, 3, 5, 9, 13, 15, 18, 23), ('NENENENNNEEENENENNEENNNEEE',)),
 ('zs042', (1, 3, 5, 9, 13, 15, 19, 22, 25), ('NENENENNNEEENENENNNEENEENE',)),
 ('zs043', (1, 3, 5, 9, 13, 15, 19, 24), ('NENENENNNEEENENENNNEEENNEE',)),
 ('zs044', (1, 3, 5, 9, 13, 16, 18, 20, 23), ('NENENENNNEEENENNENENEENENN',)),
 ('zs045', (1, 3, 5, 9, 13, 16, 19, 22, 24), ('NENENENNNEEENENNEENENNENEN',)),
 ('zs046', (1, 3, 6, 8, 10, 12, 15, 18, 20, 23), ('NENENNENENENEENENNENEENENN',)),
 ('zs047', (1, 3, 6, 8, 10, 12, 15, 19, 23, 25), ('NENENNENENENEENENNNEEENENE',)),
 ('zs048', (1, 3, 6, 8, 10, 13, 15, 17, 20, 23), ('NENENNENENEENENENENNENNEEE',)),
 ('zs049', (1, 3, 6, 8, 10, 13, 15, 18, 20, 22, 24), ('NENENNENENEENENENNENENENEE',)),
 ('zs050', (1, 3, 6, 8, 10, 13, 15, 18, 23), ('NENENNENENEENENENNEENNNEEE',)),
 ('zs051', (1, 3, 6, 8, 10, 13, 15, 19, 22, 25), ('NENENNENENEENENENNNEENEENE',)),
 ('zs052', (1, 3, 6, 8, 10, 13, 15, 19, 24), ('NENENNENENEENENENNNEEENNEE',)),
 ('zs053', (1, 3, 6, 8, 10, 13, 16, 18, 20, 23), ('NENENNENENEENENNENENEENENN',)),
 ('zs054', (1, 3, 6, 8, 10, 13, 16, 19, 22, 24), ('NENENNENENEENENNEENENNENEN',)),
 ('zs055', (1, 3, 6, 8, 11, 13, 15, 18, 20, 23), ('NENENNENEENENENENNENENNEEE',)),
 ('zs056', (1, 3, 6, 8, 11, 13, 15, 19, 22, 24), ('NENENNENEENENENENNNEENENEE',)),
 ('zs057', (1, 3, 6, 8, 11, 14, 16, 18, 20, 23), ('NENENNENEENENNENENENEENENN',)),
 ('zs058', (1, 3, 6, 8, 11, 14, 16, 19, 23, 25), ('NENENNENEENENNENENNEEENENE',)),
 ('zs059', (1, 3, 6, 8, 11, 15, 17, 20, 23), ('NENENNENENNEEENENENNEENENN',)),
 ('zs060',
  (1, 3, 6, 8, 11, 15, 18, 20, 23, 25),
  ('NENENNENEENENNNEENENEENENE', 'NENENNENENNEEENENNENEENENE')),
 ('zs061',
  (1, 3, 6, 8, 11, 15, 18, 21, 23),
  ('NENENNENEENENNNEENEENENENN', 'NENENNENENNEEENENNEENENENN')),
 ('zs062', (1, 3, 6, 8, 11, 15, 20, 23), ('NENENNENEENENNNEEENNEENENN',)),
 ('zs063', (1, 3, 6, 9, 11, 13, 15, 17, 19, 23), ('NENENNEENENENENENENENNNENN',)),
 ('zs064', (1, 3, 6, 9, 11, 13, 15, 18, 20, 23), ('NENENNEENENENENENNENENNEEN',)),
 ('zs065', (1, 3, 6, 9, 11, 13, 15, 19, 22, 24), ('NENENNEENENENENENNNEENENEN',)),
 ('zs066', (1, 3, 6, 9, 11, 13, 15, 19, 23), ('NENENNEENENENENENNNEENNEEE',)),
 ('zs067', (1, 3, 6, 9, 11, 13, 16, 18, 20, 23), ('NENENNEENENENENNENENENNEEE',)),
 ('zs068',
  (1, 3, 6, 9, 11, 13, 16, 19, 22),
  ('NENENNEENENENENNEENENNENNN', 'NENENNEENENENENNENNEENEENN')),
 ('zs069', (1, 3, 6, 9, 11, 13, 16, 19, 22, 24), ('NENENNEENENENENNENNEENENEE',)),
 ('zs070', (1, 3, 6, 9, 11, 13, 16, 19, 23, 25), ('NENENNEENENENENNEENENNNENE',)),
 ('zs071', (1, 3, 6, 9, 11, 13, 17, 19, 23), ('NENENNEENENENENNNENEEENENN',)),
 ('zs072', (1, 3, 6, 9, 11, 14, 16, 18, 20, 22), ('NENENNEENENENNENENENENEENN',)),
 ('zs073', (1, 3, 6, 9, 11, 14, 16, 18, 20, 22, 24), ('NENENNEENENENNENENENENENEE',)),
 ('zs074', (1, 3, 6, 9, 11, 14, 16, 18, 23), ('NENENNEENENENNENENEENNNEEE',)),
 ('zs075', (1, 3, 6, 9, 11, 14, 16, 19, 21), ('NENENNEENENENNENEENENENNNN',)),
 ('zs076',
  (1, 3, 6, 9, 11, 14, 16, 19, 22, 25),
  ('NENENNEENENENNENEENENNENNE', 'NENENNEENENENNENENNEENEENE')),
 ('zs077',
  (1, 3, 6, 9, 11, 14, 16, 19, 23),
  ('NENENNEENENENNENEENENNNEEN', 'NENENNEENENENNENENNEEENENN')),
 ('zs078', (1, 3, 6, 9, 11, 14, 16, 19, 24), ('NENENNEENENENNENENNEEENNEE',)),
 ('zs079', (1, 3, 6, 9, 11, 14, 16, 20, 23), ('NENENNEENENENNENEENNENNEEE',)),
 ('zs080', (1, 3, 6, 9, 11, 14, 17, 19, 22), ('NENENNEENENENNEENENENNENNN',)),
 ('zs081',
  (1, 3, 6, 9, 11, 14, 17, 19, 23, 25),
  ('NENENNEENENENNEENENENNNENE', 'NENENNEENENENNENNENEEENENE')),
 ('zs082',
  (1, 3, 6, 9, 11, 14, 17, 20, 23),
  ('NENENNEENENENNEENENNENNEEN', 'NENENNEENENENNENNEENEENENN')),
 ('zs083', (1, 3, 6, 9, 11, 14, 18, 20, 23), ('NENENNEENENENNEENNENENNEEE',)),
 ('zs084', (1, 3, 6, 9, 11, 14, 19, 22), ('NENENNEENENENNEENNNEENEENN',)),
 ('zs085', (1, 3, 6, 9, 11, 14, 19, 22, 24), ('NENENNEENENENNEENNNEENENEE',)),
 ('zs086', (1, 3, 6, 9, 11, 15, 17, 19, 21, 23), ('NENENNENNENEEENENENENENENN',)),
 ('zs087',
  (1, 3, 6, 9, 11, 15, 17, 20, 23, 25),
  ('NENENNEENENENNNENEENEENENE', 'NENENNENNENEEENENENNEENENE')),
 ('zs088', (1, 3, 6, 9, 11, 15, 17, 21, 23), ('NENENNEENENENNNENEEENENENN',)),
 ('zs089', (1, 3, 6, 9, 11, 15, 18, 20, 22, 25), ('NENENNEENENENNNEENENENEENE',)),
 ('zs090', (1, 3, 6, 9, 11, 15, 18, 20, 23), ('NENENNEENENENNNEENENEENENN',)),
 ('zs091', (1, 3, 6, 9, 11, 15, 18, 20, 24), ('NENENNEENENENNNEENENEENNEE',)),
 ('zs092', (1, 3, 6, 9, 11, 15, 18, 21, 23, 25), ('NENENNENNENEEENENNEENENENE',)),
 ('zs093', (1, 3, 6, 9, 11, 15, 18, 22, 24), ('NENENNEENENENNNEENEENNENEE',)),
 ('zs094', (1, 3, 6, 9, 11, 15, 19, 21, 25), ('NENENNEENENENNNEEENENENNNE',)),
 ('zs095', (1, 3, 6, 9, 11, 15, 19, 22, 24), ('NENENNEENENENNNEEENENNENEN',)),
 ('zs096', (1, 3, 6, 9, 11, 15, 19, 23), ('NENENNEENENENNNEEENENNNEEE',)),
 ('zs097', (1, 3, 6, 9, 11, 15, 19, 23, 25), ('NENENNEENENENNNEENNEEENENE',)),
 ('zs098', (1, 3, 6, 9, 11, 15, 20, 22, 24), ('NENENNEENENENNNEEENNENENEE',)),
 ('zs099', (1, 3, 6, 9, 12, 14, 16, 18, 20, 23), ('NENENNEENENNENENENENEENENN',)),
 ('zs100', (1, 3, 6, 9, 12, 14, 16, 19, 22, 24), ('NENENNEENENNENENEENENNENEN',)),
 ('zs101', (1, 3, 6, 9, 12, 14, 16, 19, 23, 25), ('NENENNEENENNENENENNEEENENE',)),
 ('zs102',
  (1, 3, 6, 9, 12, 15, 17, 20, 23),
  ('NENENNEENENNEENENENNENNEEN', 'NENENNENNEENEENENENNEENENN')),
 ('zs103', (1, 3, 6, 9, 12, 15, 18, 20, 22, 24), ('NENENNEENENNEENENNENENENEN',)),
 ('zs104', (1, 3, 6, 9, 12, 15, 18, 20, 23), ('NENENNEENENNEENENNENENNEEE',)),
 ('zs105',
  (1, 3, 6, 9, 12, 15, 18, 20, 23, 25),
  ('NENENNEENENNENNEENENEENENE', 'NENENNENNEENEENENNENEENENE')),
 ('zs106',
  (1, 3, 6, 9, 12, 15, 18, 21, 23),
  ('NENENNEENENNENNEENEENENENN', 'NENENNENNEENEENENNEENENENN')),
 ('zs107', (1, 3, 6, 9, 12, 15, 18, 23), ('NENENNEENENNEENENNEENNNEEN',)),
 ('zs108', (1, 3, 6, 9, 12, 15, 19, 21, 24), ('NENENNEENENNENNEEENENENNEN',)),
 ('zs109',
  (1, 3, 6, 9, 12, 15, 19, 22),
  ('NENENNEENENNEENENNNEENEENN', 'NENENNEENENNENNEEENENNEENN')),
 ('zs110',
  (1, 3, 6, 9, 12, 15, 19, 22, 24),
  ('NENENNEENENNEENENNNEENENEE', 'NENENNEENENNENNEEENENNENEE')),
 ('zs111', (1, 3, 6, 9, 12, 15, 19, 24), ('NENENNEENENNEENENNNEEENNEN',)),
 ('zs112', (1, 3, 6, 9, 12, 15, 20, 23), ('NENENNEENENNENNEEENNEENENN',)),
 ('zs113', (1, 3, 6, 9, 13, 15, 17, 19, 22, 24), ('NENENNENNEEENENENENENNENEN',)),
 ('zs114', (1, 3, 6, 9, 13, 15, 17, 19, 23), ('NENENNENNEEENENENENENNNEEE',)),
 ('zs115', (1, 3, 6, 9, 13, 15, 17, 20, 22, 24), ('NENENNENNEEENENENENNENENEE',)),
 ('zs116', (1, 3, 6, 9, 13, 15, 18, 20, 22, 25), ('NENENNENNEEENENENNENENEENE',)),
 ('zs117', (1, 3, 6, 9, 13, 15, 18, 20, 23), ('NENENNENNEEENENENNENEENENN',)),
 ('zs118', (1, 3, 6, 9, 13, 15, 18, 20, 24), ('NENENNENNEEENENENNENEENNEE',)),
 ('zs119', (1, 3, 6, 9, 13, 15, 18, 21, 23, 25), ('NENENNEENENNNENEENEENENENE',)),
 ('zs120', (1, 3, 6, 9, 13, 15, 18, 22, 24), ('NENENNENNEEENENENNEENNENEE',)),
 ('zs121', (1, 3, 6, 9, 13, 15, 19, 21, 23), ('NENENNEENENNNENEEENENENENN',)),
 ('zs122', (1, 3, 6, 9, 13, 15, 19, 21, 24), ('NENENNEENENNNENEEENENENNEE',)),
 ('zs123', (1, 3, 6, 9, 13, 15, 19, 22, 25), ('NENENNEENENNNENEEENENNEENE',)),
 ('zs124', (1, 3, 6, 9, 13, 15, 19, 23, 25), ('NENENNENNEEENENENNNEEENENE',)),
 ('zs125', (1, 3, 6, 9, 13, 15, 20, 23, 25), ('NENENNEENENNNENEEENNEENENE',)),
 ('zs126',
  (1, 3, 6, 9, 13, 16, 18, 20, 23, 25),
  ('NENENNEENENNNEENENENEENENE', 'NENENNENNEEENENNENENEENENE')),
 ('zs127',
  (1, 3, 6, 9, 13, 16, 18, 21, 23),
  ('NENENNEENENNNEENENEENENENN', 'NENENNENNEEENENNENEENENENN')),
 ('zs128',
  (1, 3, 6, 9, 13, 16, 19, 21, 24),
  ('NENENNEENENNNEENEENENENNEN', 'NENENNENNEEENENNEENENENNEN')),
 ('zs129',
  (1, 3, 6, 9, 13, 16, 19, 22),
  ('NENENNEENENNNEENEENENNEENN', 'NENENNENNEEENENNEENENNEENN')),
 ('zs130',
  (1, 3, 6, 9, 13, 16, 19, 22, 24),
  ('NENENNEENENNNEENEENENNENEE', 'NENENNENNEEENENNEENENNENEE')),
 ('zs131',
  (1, 3, 6, 9, 13, 16, 20, 23),
  ('NENENNEENENNNEENEENNEENENN', 'NENENNENNEEENENNEENNEENENN')),
 ('zs132', (1, 3, 6, 9, 13, 17, 19, 22, 24), ('NENENNEENENNNEEENENENNENEN',)),
 ('zs133', (1, 3, 6, 9, 13, 18, 20, 23), ('NENENNEENENNNEEENNENEENENN',)),
 ('zs134', (1, 3, 6, 10, 13, 15, 18, 20, 23), ('NENENNEENNEENENENNENENNEEE',)),
 ('zs135', (1, 3, 6, 10, 13, 15, 19, 22, 24), ('NENENNEENNEENENENNNEENENEE',)),
 ('zs136', (1, 3, 6, 11, 15, 18, 20, 23), ('NENENNEENNNEEENENNENEENENN',)),
 ('zs137', (1, 3, 6, 11, 15, 19, 23, 25), ('NENENNEENNNEEENENNNEEENENE',)))

ROUND208_SOURCE_SIGNATURES = (('ys01', (1, 3, 5, 7, 9, 11, 14, 16, 19, 23)),
 ('ys02', (1, 3, 5, 7, 9, 11, 15, 18, 20, 23)),
 ('ys03', (1, 3, 5, 7, 9, 11, 15, 19, 22)),
 ('ys04', (1, 3, 5, 7, 9, 11, 15, 19, 22, 24)),
 ('ys05', (1, 3, 5, 7, 9, 11, 15, 19, 23, 25)),
 ('ys06', (1, 3, 5, 7, 9, 13, 15, 18, 20, 23)),
 ('ys07', (1, 3, 5, 7, 9, 13, 15, 19, 22, 24)),
 ('ys08', (1, 3, 5, 8, 10, 13, 15, 19, 23)),
 ('ys09', (1, 3, 5, 9, 11, 15, 18, 20, 23)),
 ('ys10', (1, 3, 5, 9, 11, 15, 19, 23, 25)),
 ('ys11', (1, 3, 5, 9, 13, 15, 18, 20, 23)),
 ('ys12', (1, 3, 5, 9, 13, 15, 19, 22, 24)),
 ('ys13', (1, 3, 6, 8, 10, 13, 15, 18, 20, 23)),
 ('ys14', (1, 3, 6, 8, 10, 13, 15, 19, 22, 24)),
 ('ys15', (1, 3, 6, 8, 11, 13, 15, 19, 23)),
 ('ys16', (1, 3, 6, 8, 11, 15, 18, 20, 23)),
 ('ys17', (1, 3, 6, 8, 11, 15, 19, 23, 25)),
 ('ys18', (1, 3, 6, 9, 11, 13, 16, 19, 23)),
 ('ys19', (1, 3, 6, 9, 11, 14, 16, 18, 20, 23)),
 ('ys20', (1, 3, 6, 9, 11, 14, 16, 19, 22)),
 ('ys21', (1, 3, 6, 9, 11, 14, 16, 19, 22, 24)),
 ('ys22', (1, 3, 6, 9, 11, 14, 16, 19, 23, 25)),
 ('ys23', (1, 3, 6, 9, 11, 14, 17, 19, 23)),
 ('ys24', (1, 3, 6, 9, 11, 14, 19, 23)),
 ('ys25', (1, 3, 6, 9, 11, 15, 17, 20, 23)),
 ('ys26', (1, 3, 6, 9, 11, 15, 18, 20, 22, 24)),
 ('ys27', (1, 3, 6, 9, 11, 15, 18, 20, 23, 25)),
 ('ys28', (1, 3, 6, 9, 11, 15, 18, 21, 23)),
 ('ys29', (1, 3, 6, 9, 11, 15, 18, 23)),
 ('ys30', (1, 3, 6, 9, 11, 15, 19, 22, 25)),
 ('ys31', (1, 3, 6, 9, 11, 15, 19, 23)),
 ('ys32', (1, 3, 6, 9, 11, 15, 19, 24)),
 ('ys33', (1, 3, 6, 9, 11, 15, 20, 23)),
 ('ys34', (1, 3, 6, 9, 12, 15, 18, 20, 23)),
 ('ys35', (1, 3, 6, 9, 12, 15, 19, 22, 24)),
 ('ys36', (1, 3, 6, 9, 12, 15, 19, 23, 25)),
 ('ys37', (1, 3, 6, 9, 13, 15, 17, 20, 23)),
 ('ys38', (1, 3, 6, 9, 13, 15, 18, 20, 22, 24)),
 ('ys39', (1, 3, 6, 9, 13, 15, 18, 20, 23, 25)),
 ('ys40', (1, 3, 6, 9, 13, 15, 18, 21, 23)),
 ('ys41', (1, 3, 6, 9, 13, 15, 18, 23)),
 ('ys42', (1, 3, 6, 9, 13, 15, 19, 21, 24)),
 ('ys43', (1, 3, 6, 9, 13, 15, 19, 22)),
 ('ys44', (1, 3, 6, 9, 13, 15, 19, 22, 24)),
 ('ys45', (1, 3, 6, 9, 13, 15, 19, 22, 25)),
 ('ys46', (1, 3, 6, 9, 13, 15, 19, 24)),
 ('ys47', (1, 3, 6, 9, 13, 15, 20, 23)),
 ('ys48', (1, 3, 6, 9, 13, 16, 18, 20, 23)),
 ('ys49', (1, 3, 6, 9, 13, 16, 19, 22, 24)),
 ('ys50', (1, 3, 6, 10, 13, 15, 19, 23)))

OLD_SOURCE_KEYS_41 = (('sk00', (1, 3, 5, 7, 9, 12, 15, 19, 22)),
 ('sk01', (1, 3, 5, 7, 9, 13, 17, 21, 25)),
 ('sk02', (1, 3, 5, 7, 10, 13, 16, 19, 22, 25)),
 ('sk03', (1, 3, 5, 9, 12, 15, 19, 22)),
 ('sk04', (1, 3, 5, 9, 13, 17, 21, 25)),
 ('sk05', (1, 3, 6, 8, 10, 12, 15, 19, 22)),
 ('sk06', (1, 3, 6, 8, 10, 13, 17, 21, 25)),
 ('sk07', (1, 3, 6, 9, 11, 13, 15, 19, 22)),
 ('sk08', (1, 3, 6, 9, 11, 15, 19, 22)),
 ('sk09', (1, 3, 6, 9, 12, 14, 16, 19, 22)),
 ('sk10', (1, 3, 6, 9, 12, 14, 17, 21, 25)),
 ('sk11', (1, 3, 6, 9, 12, 15, 18, 20, 22)),
 ('sk12', (1, 3, 6, 9, 12, 15, 18, 22)),
 ('sk13', (1, 3, 6, 9, 12, 15, 19)),
 ('sk14', (1, 3, 6, 9, 12, 15, 19, 21)),
 ('sk15', (1, 3, 6, 9, 12, 15, 19, 21, 23)),
 ('sk16', (1, 3, 6, 9, 12, 15, 19, 22, 25)),
 ('sk17', (1, 3, 6, 9, 12, 15, 19, 23)),
 ('sk18', (1, 3, 6, 9, 13, 15, 19, 22)),
 ('sk19', (1, 3, 6, 9, 13, 16, 18, 21, 25)),
 ('sk20', (1, 3, 6, 9, 13, 17, 20, 22, 25)),
 ('sk21', (1, 3, 6, 9, 13, 17, 21, 24)),
 ('sk22', (1, 3, 6, 9, 15, 19, 22)),
 ('sk23', (1, 3, 7, 10, 13, 16, 19, 22, 25)),
 ('sk24', (1, 4, 6, 8, 10, 13, 16, 19, 22, 25)),
 ('sk25', (1, 4, 7, 9, 11, 13, 16, 19, 22, 25)),
 ('sk26', (1, 4, 7, 9, 13, 16, 19, 22, 25)),
 ('sk27', (1, 4, 7, 10, 12, 14, 16, 19, 22, 25)),
 ('sk28', (1, 4, 7, 10, 13, 15, 17, 19, 22, 25)),
 ('sk29', (1, 4, 7, 10, 13, 15, 19, 22, 25)),
 ('sk30', (1, 4, 7, 10, 13, 16, 18, 20, 22, 25)),
 ('sk31', (1, 4, 7, 10, 13, 16, 19, 21, 23, 25)),
 ('sk32', (1, 4, 7, 10, 13, 16, 19, 21, 25)),
 ('sk33', (1, 4, 7, 10, 13, 16, 19, 22, 24)),
 ('sk34', (1, 4, 7, 10, 13, 16, 19, 23, 25)),
 ('sk35', (1, 4, 7, 10, 13, 16, 19, 25)),
 ('sk36', (1, 4, 7, 10, 13, 17, 19, 22, 25)),
 ('sk37', (1, 4, 7, 10, 13, 19, 22, 25)),
 ('sk38', (1, 4, 7, 11, 13, 16, 19, 22, 25)),
 ('sk39', (1, 4, 7, 13, 16, 19, 22, 25)),
 ('satellite_singleton', (1, 3, 6, 9, 12, 15, 17, 19, 23)))

ROUND207_NEW_SOURCE_SIGNATURES = ((1, 3, 5, 7, 9, 11, 15, 19, 23),
 (1, 3, 5, 9, 13, 15, 19, 23),
 (1, 3, 6, 8, 10, 13, 15, 19, 23),
 (1, 3, 6, 9, 11, 14, 16, 19, 23),
 (1, 3, 6, 9, 11, 15, 18, 20, 23),
 (1, 3, 6, 9, 11, 15, 19, 22, 24),
 (1, 3, 6, 9, 11, 15, 19, 23, 25),
 (1, 3, 6, 9, 13, 15, 18, 20, 23),
 (1, 3, 6, 9, 13, 15, 19, 22, 24))

ROUND205_TARGET_BASE_SIGNATURES = ((1, 3, 6, 8, 12, 15, 19, 21, 23),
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
 (2, 6, 9, 12, 15, 19, 23))

ROUND206_LOW_ROW_BASE_SIGNATURES = ((1, 3, 6, 9, 12, 15, 19, 21, 23), (1, 3, 6, 9, 12, 15, 19, 23), (1, 3, 6, 9, 12, 15, 17, 19, 23))

OLD_BASE_SPECS = (('binary', 5, 4, (2, 5, 9)),
 ('ternary', 9, 6, (2, 5, 8, 11, 14, 17)),
 ('quadruple_output', 10, 8, (2, 5, 9, 12, 15, 19)),
 ('quintuple_output', 11, 9, (2, 5, 9, 12, 15, 18, 21)),
 ('two_heavy_output', 13, 10, (1, 4, 7, 10, 13, 16, 19, 22, 25)),
 ('three_heavy_output', 13, 10, (1, 3, 6, 9, 13, 17, 21, 25)),
 ('terminal_compression_output', 13, 10, (1, 3, 6, 9, 12, 15, 19, 22)),
 ('two_heavy_near_seed', 13, 9, (1, 3, 7, 10, 13, 16, 19, 22, 25)),
 ('two_heavy_far_seed', 13, 9, (1, 3, 5, 7, 10, 13, 16, 19, 22, 25)),
 ('three_heavy_near_seed', 13, 9, (1, 3, 5, 9, 13, 17, 21, 25)),
 ('three_heavy_far_seed', 13, 9, (1, 3, 5, 7, 9, 13, 17, 21, 25)),
 ('terminal_compression_near_seed', 13, 9, (1, 3, 5, 9, 12, 15, 19, 22)),
 ('terminal_compression_far_seed', 13, 9, (1, 3, 5, 7, 9, 12, 15, 19, 22)),
 ('round199_near_seed', 10, 7, (1, 5, 9, 12, 15, 19)),
 ('round199_far_seed', 10, 7, (1, 3, 5, 9, 12, 15, 19)),
 ('round200_near_seed', 11, 8, (1, 5, 9, 12, 15, 18, 21)),
 ('round200_far_seed', 11, 8, (1, 3, 5, 9, 12, 15, 18, 21)))

EXPECTED_BASE_INDEGREES = (3,
 3,
 5,
 4,
 5,
 5,
 4,
 3,
 4,
 3,
 4,
 5,
 5,
 3,
 2,
 3,
 3,
 3,
 3,
 3,
 3,
 5,
 5,
 5,
 5,
 3,
 4,
 4,
 4,
 4,
 4,
 4,
 5,
 5,
 3,
 5,
 5,
 3,
 5,
 5,
 3,
 3,
 4,
 4,
 4,
 5,
 3,
 3,
 5,
 3,
 3,
 3,
 5,
 5,
 7,
 5,
 5,
 7,
 5,
 5,
 5,
 7,
 7,
 5,
 5,
 7,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 3,
 5,
 5,
 3,
 5,
 4,
 5,
 5,
 4,
 4,
 7,
 7,
 5,
 4,
 5,
 5,
 5,
 5,
 5,
 5,
 4,
 4,
 4,
 5,
 5,
 5,
 5,
 5,
 4,
 4,
 4,
 4,
 5,
 5,
 5,
 4,
 5,
 3,
 5,
 3,
 3,
 5,
 7,
 7,
 5,
 5,
 5,
 7,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 3,
 5,
 5,
 5,
 5,
 4,
 5,
 4,
 4,
 4,
 3,
 4,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 3)

EXPECTED_AREA_SIX_ORDER_THIRTEEN = (3928, 3813, 114, 115)
EXPECTED_BASE_SOURCE_FAMILY_COUNTS = {
    "six_corners": 66,
    "two_one_three_singles": 179,
    "two_two_one_one": 19,
    "separated_two_one_blocks": 7,
    "three_two_one": 0,
    "terminal_three_one_two_singles": 6,
    "terminal_two_three_one": 1,
}
HIGH_ORDER_CASES = (
    (50, (6, 7, 8, 9, 10, 11, 12, 13, 20, 25)),
    (1000, (6, 7, 8, 9, 10, 11, 12, 13, 25, 100)),
)



def sha(value: object) -> str:
    if type(value) is str:
        return hashlib.sha256(value.encode("ascii")).hexdigest()
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and n >= 0 and 0 <= r <= n else 0


def nonadjacent(rows: tuple[int, ...]) -> bool:
    return list(rows) == sorted(set(rows)) and all(b - a >= 2 for a, b in zip(rows, rows[1:]))


def target_padding_choices(k: int, m: int) -> list[tuple[int, ...]]:
    require(type(k) is int and k >= 0 and type(m) is int and m >= 0, (k, m))
    return [choice for choice in itertools.combinations(range(max(0, k - 1)), m)
            if nonadjacent(choice)]


def padding_choices(k: int, m: int) -> list[tuple[int, ...]]:
    return target_padding_choices(k, m) if m >= 0 else []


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


def low_even_rows(k: int, signature: tuple[int, ...]) -> tuple[int, ...]:
    return tuple((position - 2) // 2 for position in signature
                 if position % 2 == 0 and 2 <= position <= 2 * k)


def high_tail_above_3(signature: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(position for position in signature if position > 3)


def reachable_low_row_G(k: int, m: int) -> list[tuple[int, ...]]:
    require(type(k) is int and k >= 0 and type(m) is int and m >= 0, (k, m))
    grouped = set()
    for F in target_padding_choices(k, m):
        for row in range(k):
            if row not in F:
                grouped.add(tuple(sorted(F + (row,))))
    return sorted(grouped)


def reachable_low_rows(k: int, m: int) -> list[tuple[int, ...]]:
    return reachable_low_row_G(k, m) if m >= 0 else []


def normalize_core_signature(base_order: int, signature: tuple[int, ...]) -> tuple[int, ...]:
    shift = 13 - base_order
    require(type(base_order) is int and 1 <= base_order <= 13 and
            type(signature) is tuple, (base_order, signature))
    return tuple(sorted({2 * row + 1 for row in range(shift)} |
                        {position + 2 * shift for position in signature}))


def nonconsecutive_choices(candidate_count: int, added: int) -> list[tuple[int, ...]]:
    if added < 0:
        return []
    return [choice for choice in itertools.combinations(range(max(0, candidate_count)), added)
            if nonadjacent(choice)]


def signature_from_components(n: int, zero: set[int], even: set[int]) -> tuple[int, ...]:
    require(type(n) is int and n >= 1 and
            all(type(row) is int and 0 <= row < n for row in zero), (n, zero))
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(odd | set(even)))


@functools.lru_cache(maxsize=1)
def base_reverse_graph() -> dict:
    targets = []
    for key_code, signature, words in ROUND209_SOURCE_FIBERS:
        for word in sorted(words):
            actual = path_record(word)
            partition, losses = strict_losses(13, word)
            require(actual["area"] == 7 and tuple(actual["descent_positions"]) == signature and
                    path_from_partition(13, partition) == word, word)
            targets.append({"target_code": f"{key_code}-{sum(t['round209_source_key_code'] == key_code for t in targets) + 1}",
                            "round209_source_key_code": key_code, "word": word, "area": 7,
                            "descent_positions": actual["descent_positions"],
                            "strict_partition": list(partition),
                            "nonzero_losses": [[row, loss] for row, loss in enumerate(losses) if loss]})
    require(len(targets) == 165 and len({row["word"] for row in targets}) == 165, targets)
    edges = []
    for target_index, target in enumerate(targets):
        for row in range(13):
            source = reduced_loss_word(13, target["word"], row)
            if source is None:
                continue
            actual = path_record(source)
            signature = tuple(actual["descent_positions"])
            replay, reason = augmented_loss_word(13, source, row)
            require(actual["area"] == 6 and reason == "legal" and replay == target["word"],
                    (target["target_code"], row, reason))
            edges.append({"target_index": target_index, "target_code": target["target_code"],
                          "row": row, "source_word": source, "source_area": 6,
                          "source_signature": list(signature),
                          "source_strict_partition": list(root_filter_partition(13, source))})
    indegrees = [sum(row["target_index"] == index for row in edges) for index in range(165)]
    require(len(edges) == 754 and len({row["source_word"] for row in edges}) == 278 and
            tuple(indegrees) == EXPECTED_BASE_INDEGREES, (len(edges), indegrees))
    signatures = tuple(sorted({tuple(row["source_signature"]) for row in edges}))
    require(len(signatures) == 259 and
            len({high_tail_above_3(signature) for signature in signatures}) == 259, signatures)
    code_by_signature = {signature: f"ws{index:03d}" for index, signature in enumerate(signatures, 1)}
    for edge in edges:
        signature = tuple(edge["source_signature"])
        edge["source_key_code"] = code_by_signature[signature]
        edge["edge_code"] = edge["target_code"] + f":row{edge['row']:02d}"
    source_keys = []
    for signature in signatures:
        incident = [row for row in edges if tuple(row["source_signature"]) == signature]
        words = sorted({row["source_word"] for row in incident})
        source_keys.append({"source_key_code": code_by_signature[signature],
                            "descent_positions": list(signature),
                            "base_high_tail_above_3": list(high_tail_above_3(signature)),
                            "constructed_source_words": words,
                            "constructed_source_word_count": len(words),
                            "incoming_edge_count": len(incident),
                            "incoming_edge_codes": [row["edge_code"] for row in incident]})
    require(sum(row["constructed_source_word_count"] for row in source_keys) == 278 and
            sum(row["constructed_source_word_count"] == 1 for row in source_keys) == 240 and
            sum(row["constructed_source_word_count"] == 2 for row in source_keys) == 19 and
            sum(row["constructed_source_word_count"] - 1 for row in source_keys) == 19,
            source_keys)
    return {"order": 13, "source_area": 6, "target_area": 7, "targets": targets,
            "incoming_edges": edges, "incoming_edge_count": 754,
            "incoming_edges_per_target": indegrees, "distinct_source_word_count": 278,
            "distinct_source_key_count": 259, "source_keys": source_keys,
            "constructed_collision_key_count": 19, "constructed_key_deficit": 19,
            "all_edges_forward_replayed": True,
            "complete_actual_one_step_incoming_graph_at_order_thirteen": True}



def source_base_invariants(positions: tuple[int, ...]) -> dict:
    even = [position for position in positions if position % 2 == 0]
    return {"odd_constant_O": sum(position % 2 for position in positions),
            "even_constant_C": len(even),
            "high_tail_above_14": tuple(position for position in even if position > 14)}


@functools.lru_cache(maxsize=1)
def old_family_invariants() -> tuple[dict, ...]:
    """Normalize all seventeen old output/seed families at source area 6+m."""
    rows = []
    for code, base_order, base_area, raw_signature in OLD_BASE_SPECS:
        signature = normalize_core_signature(base_order, raw_signature)
        core = source_base_invariants(signature)
        rows.append({"family_code": code, "base_order": base_order, "base_area": base_area,
                     "normalized_base_signature": signature,
                     "odd_constant_O": core["odd_constant_O"] + 2 * (base_area - 6),
                     "even_constant_C": core["even_constant_C"] + 6 - base_area,
                     "high_tail_above_14": core["high_tail_above_14"],
                     "padding_count_minus_new_m": 6 - base_area})
    require(len(rows) == 17 and len({row["family_code"] for row in rows}) == 17, rows)
    return tuple(rows)


def normalized_signature_invariants(n: int, area: int, positions: tuple[int, ...]) -> tuple:
    k, m = n - 13, area - 6
    odd = sum(position % 2 for position in positions)
    even = [position for position in positions if position % 2 == 0]
    return (odd - k + 2 * m, len(even) - m,
            tuple(position - 2 * k for position in even if position > 2 * k + 14))


def residual_components(family: str, n: int, padding: tuple[int, ...], key_code: str) -> tuple[set[int], set[int]]:
    require(family in ("three_heavy", "terminal_compression") and
            key_code in ("near_seed", "far_seed", "merged"), (family, key_code))
    k = n - 13
    zero = set(padding) | {row + 1 for row in padding}
    even = {2 * row + 2 for row in padding}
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
        even |= {2 * k + 12, 2 * k + 22}
    return zero, even


def old_output_and_seed_batches(n: int, area: int) -> list[dict]:
    """Every earlier output/seed key, now including the base area-six cell."""
    require(type(n) is int and n >= 13 and type(area) is int and area >= 6, (n, area))
    records = []
    def add(code: str, padding: tuple[int, ...], zero: set[int], even: set[int]) -> None:
        records.append({"family_code": code, "padding_rows": list(padding),
                        "descent_positions": list(signature_from_components(n, zero, even))})
    for padding in nonconsecutive_choices(n - 6, area - 4):
        add("binary", padding, set(padding) | {row + 1 for row in padding} | {n - 5, n - 4, n - 2},
            {2 * row + 2 for row in padding} | {2 * n - 8})
    for padding in nonconsecutive_choices(n - 10, area - 6):
        add("ternary", padding, set(padding) | {row + 1 for row in padding} |
            {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2},
            {2 * row + 2 for row in padding} | {2 * n - 16, 2 * n - 10, 2 * n - 4})
    for padding in nonconsecutive_choices(n - 11, area - 8):
        k = n - 10
        add("quadruple_output", padding, set(padding) | {row + 1 for row in padding} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8},
            {2 * row + 2 for row in padding} | {2 * k + 2, 2 * k + 12})
    for padding in nonconsecutive_choices(n - 12, area - 9):
        k = n - 11
        add("quintuple_output", padding, set(padding) | {row + 1 for row in padding} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8, k + 9},
            {2 * row + 2 for row in padding} | {2 * k + 2, 2 * k + 12, 2 * k + 18})
    for padding in padding_choices(n - 13, area - 10):
        k = n - 13
        add("two_heavy_output", padding, set(padding) | {row + 1 for row in padding} |
            {k + 1, k + 2, k + 4, k + 5, k + 7, k + 8, k + 10, k + 11},
            {2 * row + 2 for row in padding} | {2 * k + 4, 2 * k + 10, 2 * k + 16, 2 * k + 22})
        for family in ("three_heavy", "terminal_compression"):
            zero, even = residual_components(family, n, padding, "merged")
            add(family + "_output", padding, zero, even)
    for padding in padding_choices(n - 13, area - 9):
        k = n - 13
        for near in (True, False):
            zero = (set(padding) | {row + 1 for row in padding} |
                    {k + 4, k + 5, k + 7, k + 8, k + 10, k + 11})
            if near:
                zero.add(k + 2)
            add("two_heavy_near_seed" if near else "two_heavy_far_seed", padding, zero,
                {2 * row + 2 for row in padding} | {2 * k + 10, 2 * k + 16, 2 * k + 22})
        for family in ("three_heavy", "terminal_compression"):
            for group in ("near_seed", "far_seed"):
                zero, even = residual_components(family, n, padding, group)
                add(f"{family}_{group}", padding, zero, even)
    for padding in nonconsecutive_choices(n - 11, area - 7):
        k = n - 10
        for x_offset, code in ((1, "round199_near_seed"), (3, "round199_far_seed")):
            zero = set(padding) | {row + 1 for row in padding} | {k + 3, k + 5, k + 6, k + 8}
            if x_offset == 1:
                zero.add(k + 1)
            add(code, padding, zero, {2 * row + 2 for row in padding} | {2 * k + 12})
    for padding in nonconsecutive_choices(n - 12, area - 8):
        k = n - 11
        for branch in ("near", "far"):
            zero = set(padding) | {row + 1 for row in padding} | {k + 3, k + 5, k + 6, k + 8, k + 9}
            if branch == "near":
                zero.add(k + 1)
            add("round200_" + branch + "_seed", padding, zero,
                {2 * row + 2 for row in padding} | {2 * k + 12, 2 * k + 18})
    by_code = {row["family_code"]: row for row in old_family_invariants()}
    for row in records:
        expected = by_code[row["family_code"]]
        actual = normalized_signature_invariants(n, area, tuple(row["descent_positions"]))
        require(actual == (expected["odd_constant_O"], expected["even_constant_C"],
                           expected["high_tail_above_14"]), (n, area, row, actual, expected))
    return records


def old_output_and_seed_signatures(n: int, area: int) -> set[tuple[int, ...]]:
    return {tuple(row["descent_positions"]) for row in old_output_and_seed_batches(n, area)}


@functools.lru_cache(maxsize=1)
def exact_order_thirteen_source_census() -> dict:
    """Use the proved complete area-six decoder, not a finite path enumeration."""
    graph = base_reverse_graph()
    fibers = []
    family_counts = collections.Counter()
    for key in graph["source_keys"]:
        signature = tuple(key["descent_positions"])
        readings = decode_area_six_signature(13, list(signature))
        members = [record_from_family(13, reading, True) for reading in readings]
        actual = sorted(row["word"] for row in members)
        constructed = sorted(key["constructed_source_words"])
        require(actual == constructed and len(actual) == len(readings),
                (key["source_key_code"], readings, actual, constructed))
        for row in members:
            require(tuple(row["descent_positions"]) == signature and row["area"] == 6 and
                    row["strict_inverse_checked"], (key["source_key_code"], row))
            family_counts[row["family"]] += 1
        fibers.append({"source_key_code": key["source_key_code"],
                       "descent_positions": key["descent_positions"],
                       "constructed_source_words": constructed,
                       "constructed_source_word_count": len(constructed),
                       "actual_words": actual, "actual_global_fiber_size": len(actual),
                       "actual_key_deficit": len(actual) - 1,
                       "is_actual_collision_key": len(actual) >= 2,
                       "additional_actual_source_words": [],
                       "additional_actual_source_word_count": 0,
                       "complete_area_six_readings": [
                           {"family": row["family"], "parameters": row["parameters"],
                            "word": row["word"]} for row in members],
                       "exact_for_order_thirteen_only": True})
    actual_histogram = collections.Counter(row["actual_global_fiber_size"] for row in fibers)
    require(tuple(sorted(actual_histogram.items())) == ((1, 240), (2, 19)) and
            sum(row["actual_global_fiber_size"] for row in fibers) == 278 and
            sum(row["is_actual_collision_key"] for row in fibers) == 19 and
            sum(row["actual_key_deficit"] for row in fibers) == 19 and
            {family: family_counts[family] for family in EXPECTED_BASE_SOURCE_FAMILY_COUNTS} == EXPECTED_BASE_SOURCE_FAMILY_COUNTS,
            (actual_histogram, family_counts))
    full_counts = (area_six_path_count(13), area_six_key_count(13),
                   area_six_collision_class_count(13))
    require(full_counts == (3928, 3813, 114) and
            area_six_binary_collision_class_count(13) == 113 and
            full_counts[0] - full_counts[1] == 115, full_counts)
    old_base = old_output_and_seed_batches(13, 6)
    old_base_signatures = {tuple(row["descent_positions"]) for row in old_base}
    require(collections.Counter(row["family_code"] for row in old_base) ==
            {"binary": 15, "ternary": 1} and len(old_base_signatures) == 16, old_base)
    ternary = [row for row in old_base if row["family_code"] == "ternary"]
    require(len(decode_area_six_signature(13, ternary[0]["descent_positions"])) == 3, ternary)
    new_signatures = {tuple(row["descent_positions"]) for row in graph["source_keys"]}
    require(new_signatures.isdisjoint(old_base_signatures), new_signatures & old_base_signatures)
    collision_signatures = {tuple(row["descent_positions"]) for row in fibers
                            if row["is_actual_collision_key"]}
    require(len(collision_signatures) == 19 and
            collision_signatures.isdisjoint(old_base_signatures), collision_signatures)
    return {"order": 13, "complete_area_six_decoder_used": True,
            "complete_path_enumeration_performed": False,
            "area_six_complete_path_count_at_order": full_counts[0],
            "area_six_complete_key_count_at_order": full_counts[1],
            "area_six_complete_collision_class_count_at_order": full_counts[2],
            "area_six_complete_binary_collision_class_count_at_order": 113,
            "area_six_complete_unique_triple_count_at_order": 1,
            "area_six_complete_key_deficit_at_order": 115,
            "source_key_fibers": fibers, "source_actual_word_count": 278,
            "source_actual_collision_key_count": 19, "source_actual_key_deficit": 19,
            "source_actual_fiber_size_histogram": [
                {"fiber_size": size, "key_count": actual_histogram[size]}
                for size in sorted(actual_histogram)],
            "source_family_counts": {family: family_counts[family] for family in EXPECTED_BASE_SOURCE_FAMILY_COUNTS},
            "additional_actual_source_word_count": 0, "additional_actual_source_words": [],
            "constructed_sources_exactly_saturate_selected_fibers_at_order_thirteen": True,
            "nineteen_collision_keys_belong_to_round196_complete_area_six_classification": True,
            "nineteen_collision_keys_overlap_previous_propagated_lower_bound_at_base": False,
            "all_259_keys_overlap_previous_propagated_lower_bound_at_base": False,
            "previous_base_lower_bound_key_counts": {"binary": 15, "ternary": 1},
            "arbitrary_order_actual_saturation_claimed": False}



def old_structured_signatures(n: int, m: int) -> dict[str, set[tuple[int, ...]]]:
    k = n - 13
    require(type(n) is int and n >= 13 and type(m) is int and m >= 0, (n, m))
    return {
        "old41": {generalized_signature(k, signature, H)
                  for H in padding_choices(k, m - 3) for _, signature in OLD_SOURCE_KEYS_41},
        "round207": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 3)
                     for signature in ROUND207_NEW_SOURCE_SIGNATURES},
        "round208": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 2)
                     for _, signature in ROUND208_SOURCE_SIGNATURES},
        "round209": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 1)
                     for _, signature, _words in ROUND209_SOURCE_FIBERS},
        "round205": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 4)
                     for signature in ROUND205_TARGET_BASE_SIGNATURES},
        "round206": {generalized_signature(k, signature, G)
                     for G in reachable_low_rows(k, m - 4)
                     for signature in ROUND206_LOW_ROW_BASE_SIGNATURES},
    }


@functools.lru_cache(maxsize=1)
def symbolic_separation_certificates() -> dict:
    graph = base_reverse_graph()
    census = exact_order_thirteen_source_census()
    old_base = old_output_and_seed_batches(13, 6)
    old_by_signature = collections.defaultdict(list)
    for row in old_base:
        old_by_signature[tuple(row["descent_positions"])].append(row["family_code"])
    fiber_sizes = {tuple(row["descent_positions"]): row["actual_global_fiber_size"]
                   for row in census["source_key_fibers"]}
    certificates = []
    for key in graph["source_keys"]:
        signature = tuple(key["descent_positions"])
        matches = old_by_signature.get(signature, [])
        require(not matches, (key["source_key_code"], matches))
        certificates.append({"source_key_code": key["source_key_code"],
                             "base_high_tail_above_3": key["base_high_tail_above_3"],
                             "base_order_thirteen_old_binary_or_ternary_matches": matches,
                             "complete_area_six_fiber_size_at_base": fiber_sizes[signature],
                             "new_low_even_padding_count": "m",
                             "separated_at_base_by_complete_area_six_decoder": True,
                             "separated_for_positive_k_by_padding_count_or_base_tail": True})
    structured_offsets = {"round203_41_source_keys": -3, "round207_nine_source_keys": -3,
                          "round208_fifty_source_keys": -2, "round209_137_source_keys": -1,
                          "round205_33_target_keys": -4, "round206_low_row_images": -3}
    require(all(offset != 0 for offset in structured_offsets.values()), structured_offsets)
    output_offsets = {row["family_code"]: row["padding_count_minus_new_m"]
                      for row in old_family_invariants()}
    require([code for code, offset in output_offsets.items() if offset == 0] == ["ternary"],
            output_offsets)
    return {"new_key_count": len(certificates),
            "base_old_binary_key_count": 15, "base_old_ternary_key_count": 1,
            "base_old_intersection_count": 0,
            "structured_low_even_count_minus_new_m": structured_offsets,
            "old_output_seed_padding_count_minus_new_m": output_offsets,
            "only_old_family_with_equal_padding_count": "ternary",
            "ternary_normalized_base_signature": list(next(
                row["normalized_base_signature"] for row in old_family_invariants()
                if row["family_code"] == "ternary")),
            "ternary_base_signature_is_not_one_of_the_259": True,
            "positive_k_rule": (
                "For k>0, low even descents recover the padding rows. Every structured family has "
                "count m-1,m-2,m-3 or m-4, and every old output/seed except the ternary has count "
                "different from m. The ternary has count m, but equality would force the same padding "
                "set and the same normalized base tail, excluded by the complete base comparison"),
            "base_k_zero_rule": (
                "At k=0 the source area is six; only the fifteen old binary keys and one old ternary "
                "key are nonempty. The complete seven-family decoder compares all 259 new keys and "
                "finds no intersection"),
            "certificates": certificates,
            "all_259_separated_from_every_counted_old_family": True}


def lifted_reverse_replay(n: int, F: tuple[int, ...]) -> dict:
    """Exhaust actual incoming edges and lift all 278 exact base representatives."""
    require(type(n) is int and n >= 13 and type(F) is tuple, (n, F))
    k, m = n - 13, len(F)
    require(F in target_padding_choices(k, m), (n, F))
    graph = base_reverse_graph()
    census = exact_order_thirteen_source_census()
    base_by_target = collections.defaultdict(list)
    for edge in graph["incoming_edges"]:
        base_by_target[edge["target_index"]].append(edge)
    actual_edges = []
    expected_edges = []
    target_ledger = []
    for target_index, target in enumerate(graph["targets"]):
        target_word = generalized_word(n, target["word"], F)
        target_partition = generalized_partition(n, tuple(target["strict_partition"]), F)
        require(root_filter_partition(n, target_word) == target_partition and
                path_from_partition(n, target_partition) == target_word, (n, F, target))
        target_actual = path_record(target_word)
        require(target_actual["area"] == 7 + m and
                tuple(target_actual["descent_positions"]) == generalized_signature(
                    k, tuple(target["descent_positions"]), F), (n, F, target))
        for row in range(n):
            source = reduced_loss_word(n, target_word, row)
            if source is not None:
                actual_edges.append((target_index, row, source))
        base_edges = base_by_target[target_index]
        for edge in base_edges:
            source = generalized_word(n, edge["source_word"], F)
            source_partition = generalized_partition(n, tuple(edge["source_strict_partition"]), F)
            require(root_filter_partition(n, source) == source_partition and
                    path_from_partition(n, source_partition) == source, (n, F, edge))
            expected_edges.append((target_index, k + edge["row"], source))
        for row in F:
            reduced_F = tuple(value for value in F if value != row)
            source = generalized_word(n, target["word"], reduced_F)
            source_partition = generalized_partition(n, tuple(target["strict_partition"]), reduced_F)
            require(root_filter_partition(n, source) == source_partition and
                    path_from_partition(n, source_partition) == source, (n, F, target, row))
            expected_edges.append((target_index, row, source))
        target_ledger.append({"target_code": target["target_code"],
                              "base_indegree": len(base_edges),
                              "core_incoming_edge_count": len(base_edges),
                              "padding_deletion_incoming_edge_count": m,
                              "actual_total_incoming_edge_count": len(base_edges) + m,
                              "target_word_sha256": sha(target_word)})
    require(sorted(actual_edges) == sorted(expected_edges) and
            len(actual_edges) == len(expected_edges) == 754 + 165 * m,
            (n, F, len(actual_edges), len(expected_edges)))
    require(len({row[2] for row in actual_edges}) == 278 + 165 * m, (n, F))
    source_signature_cache = {}
    for target_index, row, source in actual_edges:
        replay, reason = augmented_loss_word(n, source, row)
        if source not in source_signature_cache:
            actual = path_record(source)
            require(actual["area"] == 6 + m, (n, F, source, actual))
            source_signature_cache[source] = tuple(actual["descent_positions"])
        require(reason == "legal" and
                replay == generalized_word(n, graph["targets"][target_index]["word"], F),
                (n, F, target_index, row, reason))
    actual_source_signatures = set(source_signature_cache.values())
    core_signatures = {generalized_signature(k, tuple(key["descent_positions"]), F)
                       for key in graph["source_keys"]}
    deletion_signatures = set()
    for target in graph["targets"]:
        for row in F:
            reduced_F = tuple(value for value in F if value != row)
            deletion_signatures.add(generalized_signature(
                k, tuple(target["descent_positions"]), reduced_F))
    require(len(core_signatures) == 259 and len(deletion_signatures) == 137 * m and
            core_signatures.isdisjoint(deletion_signatures) and
            actual_source_signatures == core_signatures | deletion_signatures and
            len(actual_source_signatures) == 259 + 137 * m, (n, F))
    round209_signatures = {generalized_signature(k, signature, H)
                           for H in padding_choices(k, m - 1)
                           for _, signature, _words in ROUND209_SOURCE_FIBERS}
    require(deletion_signatures <= round209_signatures, (n, F))

    new_actual_words = set()
    new_actual_signatures = set()
    for fiber in census["source_key_fibers"]:
        base_signature = tuple(fiber["descent_positions"])
        signature = generalized_signature(k, base_signature, F)
        require(low_even_rows(k, signature) == F, (n, F, fiber))
        new_actual_signatures.add(signature)
        for base_word in fiber["actual_words"]:
            word = generalized_word(n, base_word, F)
            actual = path_record(word)
            require(actual["area"] == 6 + m and
                    tuple(actual["descent_positions"]) == signature and
                    path_from_partition(n, root_filter_partition(n, word)) == word,
                    (n, F, fiber["source_key_code"], base_word))
            new_actual_words.add(word)
    require(len(new_actual_signatures) == 259 and len(new_actual_words) == 278 and
            new_actual_signatures == core_signatures, (n, F))
    groups = old_structured_signatures(n, m)
    groups["old_outputs_seeds"] = old_output_and_seed_signatures(n, 6 + m)
    for name, old in groups.items():
        require(new_actual_signatures.isdisjoint(old), (n, F, name, new_actual_signatures & old))
    early_signatures = {tuple(row["descent_positions"])
                        for row in old_output_and_seed_batches(n, 6 + m)
                        if row["family_code"].startswith(("round199_", "round200_"))}
    return {"order": n, "padding_rows": list(F), "padding_size": m,
            "source_area": 6 + m, "target_area": 7 + m,
            "actual_incoming_edge_count": len(actual_edges),
            "distinct_actual_source_word_count": len({row[2] for row in actual_edges}),
            "distinct_actual_source_key_count": len(actual_source_signatures),
            "core_source_key_count": len(core_signatures),
            "padding_deletion_source_key_count": len(deletion_signatures),
            "padding_deletion_sources_belong_to_round209_old_source_keys": True,
            "complete_actual_reverse_classification_at_this_unit": True,
            "all_actual_edges_forward_replayed": True,
            "new_actual_source_key_count": 259, "new_actual_representative_count": 278,
            "new_actual_collision_key_lower_bound": 19,
            "new_actual_key_deficit_lower_bound": 19,
            "old_41_source_signatures_compared": len(groups["old41"]),
            "round207_same_area_source_signatures_compared": len(groups["round207"]),
            "round208_same_area_source_signatures_compared": len(groups["round208"]),
            "round209_same_area_source_signatures_compared": len(groups["round209"]),
            "round205_same_area_target_signatures_compared": len(groups["round205"]),
            "round206_same_area_low_row_signatures_compared": len(groups["round206"]),
            "old_output_and_seed_signatures_compared": len(groups["old_outputs_seeds"]),
            "round199_200_seed_signatures_compared": len(early_signatures),
            "all_seven_cross_family_separations_hold": True,
            "all_old_batch_symbolic_invariants_replayed": True,
            "reverse_edge_ledger_sha256": sha(sorted(
                [graph["targets"][target_index]["target_code"], row, source]
                for target_index, row, source in actual_edges)),
            "new_actual_representative_set_sha256": sha(sorted(new_actual_words)),
            "new_actual_signature_set_sha256": sha(sorted(map(list, new_actual_signatures))),
            "target_ledger": target_ledger,
            "core_actual_fibers_exact_at_this_unit": n == 13,
            "actual_global_fibers_enumerated_at_this_order": n == 13,
            "arbitrary_order_saturation_claimed": False}


def lifted_replays() -> list[dict]:
    records = []
    for n in range(13, 19):
        for m in range(4):
            for F in target_padding_choices(n - 13, m):
                records.append(lifted_reverse_replay(n, F))
    # The usual twenty cells have no Round-205/206 comparisons at this lowered area.
    # This minimum four-padding directed cell makes both comparisons nonvacuous.
    records.append(lifted_reverse_replay(21, (0, 2, 4, 6)))
    require(len(records) == 21 and
            sum(row["actual_incoming_edge_count"] for row in records) == 19464 and
            sum(row["distinct_actual_source_word_count"] for row in records) == 9468 and
            sum(row["distinct_actual_source_key_count"] for row in records) == 8453 and
            sum(row["new_actual_representative_count"] for row in records) == 5838 and
            sum(row["old_41_source_signatures_compared"] for row in records) == 287 and
            sum(row["round207_same_area_source_signatures_compared"] for row in records) == 63 and
            sum(row["round208_same_area_source_signatures_compared"] for row in records) == 950 and
            sum(row["round209_same_area_source_signatures_compared"] for row in records) == 4795 and
            sum(row["round205_same_area_target_signatures_compared"] for row in records) == 33 and
            sum(row["round206_same_area_low_row_signatures_compared"] for row in records) == 24 and
            sum(row["old_output_and_seed_signatures_compared"] for row in records) == 2305 and
            sum(row["round199_200_seed_signatures_compared"] for row in records) == 250,
            len(records))
    extra = records[-1]
    require((extra["order"], tuple(extra["padding_rows"])) == (21, (0, 2, 4, 6)) and
            (extra["actual_incoming_edge_count"], extra["distinct_actual_source_word_count"],
             extra["distinct_actual_source_key_count"]) == (1414, 938, 807) and
            extra["round205_same_area_target_signatures_compared"] == 33 and
            extra["round206_same_area_low_row_signatures_compared"] == 24, extra)
    return records



def old_output_bounds(n: int, area: int) -> dict[str, int]:
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1, (n, area))
    def term(base_area: int, minimum_order: int, top: int) -> int:
        return safe_binomial(top, area - base_area) if area >= base_area and n >= minimum_order else 0
    return {"b": term(4, 2 * area - 3, n - area - 1),
            "t": term(6, 2 * area - 3, n - area - 3),
            "q": term(8, 2 * area - 6, n - area - 2),
            "u": term(9, 2 * area - 7, n - area - 2),
            "v": term(10, 2 * area - 7, n - area - 3),
            "w": safe_binomial(n - area - 4, area - 9) if area >= 9 and n >= 2 * area - 5 else 0}


def generalized_new_cell_count(n: int, area: int) -> int:
    if area < 10 or n < 13:
        return 0
    k, m = n - 13, area - 10
    d = k - m
    return (m * safe_binomial(d - 1, m) +
            (m - 1) * safe_binomial(d - 1, m - 1) +
            (1 if k > 0 else 0) * safe_binomial(d, m))


def round208_cell_count(n: int, area: int) -> int:
    if area < 8 or n < 2 * area - 3:
        return 0
    return safe_binomial(n - area - 5, area - 8)


def round209_cell_count(n: int, area: int) -> int:
    if area < 7 or n < 2 * area - 1:
        return 0
    return safe_binomial(n - area - 6, area - 7)


def terminal_source_cell_count(n: int, area: int) -> int:
    """z_a(n)=s_(a+1)(n)=binomial(n-a-7,a-6), safely zero outside range."""
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1, (n, area))
    if area < 6 or n < 2 * area + 1:
        return 0
    return safe_binomial(n - area - 7, area - 6)


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    N = generalized_new_cell_count(n, area)
    r = round208_cell_count(n, area)
    s = round209_cell_count(n, area)
    z = terminal_source_cell_count(n, area)
    round205_collision = b + t + q + u + 17 * v + 29 * w
    round205_deficit = b + 2 * t + 3 * q + 4 * u + 39 * v + 54 * w
    round206_collision = round205_collision + 2 * N
    round206_deficit = round205_deficit + 4 * N
    round207_collision = round206_collision + 6 * w
    round207_deficit = round206_deficit + 6 * w
    round208_collision = round207_collision + 15 * r
    round208_deficit = round207_deficit + 16 * r
    round209_collision = round208_collision + 28 * s
    round209_deficit = round208_deficit + 28 * s
    return {"order": n, "area": area, **bounds, "N": N, "r": r, "s": s, "z": z,
            "round209_collision_key_lower_bound": round209_collision,
            "round209_cardinality_weighted_deficit_lower_bound": round209_deficit,
            "terminal_source_padding_cell_count": z,
            "terminal_source_cell_equals_s_at_next_area": z == round209_cell_count(n, area + 1),
            "new_actual_source_key_count_lower_bound": 259 * z,
            "new_actual_source_path_count_lower_bound": 278 * z,
            "new_source_collision_key_increment": 19 * z,
            "new_source_deficit_increment": 19 * z,
            "improved_collision_key_lower_bound": round209_collision + 19 * z,
            "improved_cardinality_weighted_deficit_lower_bound": round209_deficit + 19 * z,
            "new_shifted_s_coefficients": [19, 19],
            "round209_s_coefficients_unchanged": [28, 28],
            "v_coefficients_unchanged": [17, 39],
            "source_v_next_coefficients_unchanged": [35, 60],
            "generalized_N_coefficients_unchanged": [2, 4],
            "round208_r_coefficients_unchanged": [15, 16],
            "nineteen_are_existing_area_six_collisions_but_new_to_this_propagated_bound": True,
            "actual_fibers_are_lower_bounds_not_saturation_above_the_base": True}


def lower_bound_replays() -> list[dict]:
    records = []
    for n in range(13, 22):
        for area in range(6, 15):
            row = improved_lower_bound(n, area)
            require(row["z"] == (len(target_padding_choices(n - 13, area - 6))
                                 if area >= 6 else 0) and
                    row["z"] == round209_cell_count(n, area + 1) and
                    row["s"] == (len(target_padding_choices(n - 13, area - 7))
                                 if area >= 7 else 0) and
                    row["r"] == (len(target_padding_choices(n - 13, area - 8))
                                 if area >= 8 else 0) and
                    row["w"] == (len(target_padding_choices(n - 13, area - 9))
                                 if area >= 9 else 0) and
                    row["v"] == (len(target_padding_choices(n - 13, area - 10))
                                 if area >= 10 else 0) and
                    row["N"] == generalized_new_cell_count(n, area), (n, area, row))
            records.append(row)
    require(len(records) == 81, len(records))
    expected_examples = {
        (13, 6): (16, 17, 35, 36), (14, 6): (22, 23, 41, 42),
        (15, 6): (29, 30, 48, 49), (15, 7): (68, 73, 87, 92),
        (16, 7): (90, 96, 128, 134), (17, 8): (185, 203, 204, 222),
        (13, 7): (41, 44, 41, 44), (14, 7): (52, 56, 52, 56),
        (15, 8): (65, 74, 65, 74), (13, 9): (38, 70, 38, 70),
        (13, 10): (18, 43, 18, 43), (14, 10): (22, 54, 22, 54),
    }
    for (n, area), expected in expected_examples.items():
        row = improved_lower_bound(n, area)
        actual = (row["round209_collision_key_lower_bound"],
                  row["round209_cardinality_weighted_deficit_lower_bound"],
                  row["improved_collision_key_lower_bound"],
                  row["improved_cardinality_weighted_deficit_lower_bound"])
        require(actual == expected, (n, area, actual, expected))
    return records


def arbitrary_order_theorem() -> dict:
    return {
        "base_complete_reverse_graph": (
            "Apply reduced_loss_word at every row of the 165 Round-209 actual target words. There "
            "are exactly 754 legal edges, 278 distinct source words and 259 source keys ws001 through "
            "ws259 in full-signature order. Every edge is forward replayed. The indegree histogram for "
            "2,3,4,5,7 is 1,29,30,95,10; constructed collisions and deficit are both 19"),
        "strict_partition_reverse_lemma": (
            "Write k=n-13 and let F be nonadjacent in {0,...,k-2}, m=|F|. Suspension prepends "
            "2n-1,2n-3,...,27 and padding subtracts one at each row of F. At a low row outside F the "
            "loss is zero. At r in F reduction uniquely restores that staircase part and gives the "
            "same target with padding F minus {r}. At core row k+r all legality conditions are those "
            "of the base row r; the preceding part 27 adds no restriction because every legal base "
            "candidate has first part at most 25"),
        "arbitrary_order_complete_incoming_classification": (
            "Each lifted target has its base indegree plus m. The 165 targets have 754+165m edges and "
            "278+165m distinct source words. Core sources retain 259 keys. Each deleted padding row "
            "gives 165 words in the 137 old Round-209 keys, hence 137 keys per row. Core keys have m "
            "low even descents and deletion keys have m-1, so the explicit incoming source-key total "
            "is 259+137m. Deletion sources add no global increment"),
        "complete_area_six_terminal_fibers": (
            "At order thirteen the proved seven-family area-six decoder, not a new path enumeration, "
            "decodes every one of the 259 source signatures. The resulting exact fibers are precisely "
            "the 278 constructed source words: 240 singleton keys and 19 doubletons, no additional "
            "actual word, 19 collision keys and deficit 19. The six nonzero family counts are Q=66, "
            "H=179, D=19, S=7, T=6, U=1. The full area-six order-thirteen classification has 3928 "
            "paths, 3813 keys, 114 collision classes and deficit 115"),
        "nineteen_are_not_new_area_six_collisions": (
            "All 19 doubletons already belong to the Round-196 exact area-six classification. At the "
            "base cell the earlier propagated lower bound uses fifteen binary keys and one ternary "
            "key; none equals any of the 259 new keys. Thus the 19 are new to the propagated lower "
            "bound, not newly discovered area-six collisions"),
        "actual_representative_lifting": (
            "Lift all 278 exact base representatives by the same F. Suspension and padding preserve "
            "area, distinct words and complete descent keys. Low even descents recover F and the 259 "
            "pairwise distinct base tails above three distinguish keys within each cell. Each cell "
            "therefore has at least 259 keys, 278 paths, 19 collision keys and deficit 19. Above the "
            "base this is not an arbitrary-order fiber saturation claim"),
        "seven_family_separations": (
            "At source area 6+m, Round-203 and Round-207 use m-3 paddings, Round-208 uses m-2, "
            "Round-209 uses m-1, Round-205 uses m-4, and Round-206 low-row images have m-3 low even "
            "descents. All differ from the new core count m. Among the seventeen old output/seed "
            "families only the area-six ternary has padding count m. For k>0, a ternary coincidence "
            "would force the same padding set and normalized base tail, which the base decoder "
            "excludes. At k=0 only the old binary and ternary are nonempty and direct complete "
            "comparison excludes both. All old outputs and seeds are therefore separated"),
        "improved_formulas": (
            "Let z_a(n)=s_(a+1)(n)=binomial(n-a-7,a-6), with safe binomial conventions, a>=6 and "
            "n>=2a+1. Then c_a(n)>=b_a+t_a+q_a+u_a+17*v_a+35*v_(a+1)+2*N_a(n)+15*r_a(n)+28*s_a(n)"
            "+19*s_(a+1)(n), and P_a(n)-K_a(n)>=b_a+2*t_a+3*q_a+4*u_a+39*v_a+60*v_(a+1)+4*N_a(n)"
            "+16*r_a(n)+28*s_a(n)+19*s_(a+1)(n). All earlier coefficients are unchanged"),
        "corrected_examples": (
            "At n=13,a=6 the old 16/17 gains 19/19 and becomes 35/36. At n=14,a=6 the old 22/23 "
            "becomes 41/42; at n=15,a=7 the old 68/73 becomes 87/92; at n=16,a=7 it becomes 128/134; "
            "at n=17,a=8 it becomes 204/222. The previous values 41/44 at n=13,a=7, 52/56 at "
            "n=14,a=7, 65/74 at n=15,a=8, 38/70 at n=13,a=9, 18/43 at n=13,a=10 and 22/54 at "
            "n=14,a=10 remain unchanged"),
        "finite_replay_scope": (
            "Twenty ordinary cells plus the directed cell (21,(0,2,4,6)) replay 19464 actual edges. "
            "The extra cell is the minimum four-padding cell used to make the Round-205 and Round-206 "
            "comparisons nonzero (33 and 24). Finite replay supports but does not replace the proof"),
        "scope_boundary": (
            "Only the 165 explicit targets have their arbitrary-order one-step incoming edges "
            "completely classified. Exact 278-word source fibers are proved at order thirteen through "
            "the complete area-six decoder. No arbitrary-order source or target fiber saturation, "
            "natural area partner, actual individual second exponent, saved-target identity, complete "
            "target decomposition, or solution of the original problem is asserted"),
    }


def metadata() -> dict:
    return {"round": 210, "section": 216, "date": "2026-12-09",
            "title": "面积六源纤维逆向输运与新增19/19下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": (
                "all one-step strict-partition reverse edges of 165 Round-209 representatives and "
                "the proved complete seven-family area-six decoder of their 259 source keys"),
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round209_witness_sha256": "3372144ff3243385c0a91721afb2a229b914f1c2367e722a941e5e25bee08c44",
            "round208_witness_sha256": "db2e6172c533bf03daff98c91b6d5abe5da36a97c564188ee123dca13db8c976",
            "round207_witness_sha256": "ddc8a7c8e762f08da08b6a1aaad398e15cd7a32b5db29bccb5e92c1be1dcbda5",
            "round196_witness_sha256": "1f61479f28e024384e25d46364dbc8b620a6d3f9e3a012787fbb25d56d61be6b",
            "round195_witness_sha256": "d1f7b2e368d9fe7030564841cc4acb9a73e7c91fff83a0f66b034fe4a9990390"}


def build_analysis() -> dict:
    graph = base_reverse_graph()
    census = exact_order_thirteen_source_census()
    separation = symbolic_separation_certificates()
    replays = lifted_replays()
    bounds = lower_bound_replays()
    high = [improved_lower_bound(n, area) for n, areas in HIGH_ORDER_CASES for area in areas]
    return {"metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
            "order_thirteen_complete_reverse_graph": graph,
            "order_thirteen_exact_source_census": census,
            "symbolic_old_family_separation": separation,
            "lifted_reverse_replays": replays,
            "improved_lower_bound_replays": bounds,
            "high_order_formula_replays": high,
            "summary": {
                "round209_actual_target_word_count": 165,
                "base_incoming_edge_count": 754, "base_distinct_source_word_count": 278,
                "base_source_key_count": 259, "base_constructed_collision_key_count": 19,
                "base_constructed_key_deficit": 19,
                "base_indegree_histogram": {"2": 1, "3": 29, "4": 30, "5": 95, "7": 10},
                "area_six_complete_path_count_at_order_thirteen": 3928,
                "area_six_complete_key_count_at_order_thirteen": 3813,
                "area_six_complete_collision_class_count_at_order_thirteen": 114,
                "area_six_complete_key_deficit_at_order_thirteen": 115,
                "source_actual_word_count": 278, "source_actual_collision_key_count": 19,
                "source_actual_key_deficit": 19, "additional_actual_source_word_count": 0,
                "source_actual_fiber_histogram": {"1": 240, "2": 19},
                "source_family_counts": EXPECTED_BASE_SOURCE_FAMILY_COUNTS,
                "nineteen_existing_area_six_collisions_new_to_propagated_bound": True,
                "base_old_binary_or_ternary_intersection_count": 0,
                "lifted_replay_count": len(replays),
                "lifted_actual_incoming_edge_count": sum(row["actual_incoming_edge_count"] for row in replays),
                "lifted_distinct_source_word_count": sum(row["distinct_actual_source_word_count"] for row in replays),
                "lifted_explicit_source_key_count": sum(row["distinct_actual_source_key_count"] for row in replays),
                "lifted_new_actual_representative_count": sum(row["new_actual_representative_count"] for row in replays),
                "old_41_source_signatures_compared": sum(row["old_41_source_signatures_compared"] for row in replays),
                "round207_source_signatures_compared": sum(row["round207_same_area_source_signatures_compared"] for row in replays),
                "round208_source_signatures_compared": sum(row["round208_same_area_source_signatures_compared"] for row in replays),
                "round209_source_signatures_compared": sum(row["round209_same_area_source_signatures_compared"] for row in replays),
                "round205_target_signatures_compared": sum(row["round205_same_area_target_signatures_compared"] for row in replays),
                "round206_low_row_signatures_compared": sum(row["round206_same_area_low_row_signatures_compared"] for row in replays),
                "old_output_and_seed_signatures_compared": sum(row["old_output_and_seed_signatures_compared"] for row in replays),
                "round199_200_seed_signatures_compared": sum(row["round199_200_seed_signatures_compared"] for row in replays),
                "lower_bound_replay_count": len(bounds), "high_order_formula_replay_count": len(high),
                "new_shifted_s_coefficients": [19, 19], "round209_s_coefficients_unchanged": [28, 28],
                "v_coefficients_unchanged": [17, 39], "source_v_next_coefficients_unchanged": [35, 60],
                "N_coefficients_unchanged": [2, 4], "round208_r_coefficients_unchanged": [15, 16],
                "order_thirteen_area_six_bounds": [35, 36],
                "order_fourteen_area_six_bounds": [41, 42],
                "order_fifteen_area_seven_bounds": [87, 92],
                "order_sixteen_area_seven_bounds": [128, 134],
                "order_seventeen_area_eight_bounds": [204, 222],
                "order_thirteen_area_seven_bounds": [41, 44],
                "order_fourteen_area_seven_bounds": [52, 56],
                "order_fifteen_area_eight_bounds": [65, 74],
                "order_thirteen_area_nine_bounds": [38, 70],
                "order_thirteen_area_ten_bounds": [18, 43],
                "order_fourteen_area_ten_bounds": [22, 54],
                "165_targets_all_single_step_incoming_sources_classified_arbitrary_order": True,
                "order_thirteen_259_source_fibers_completely_decoded": True,
                "arbitrary_order_259_source_fibers_saturated": False,
                "general_actual_target_saturation_claimed": False,
                "area_six_arbitrary_order_classification_newly_claimed": False,
                "saved_target_coefficients_used": False, "solver_used": False,
                "natural_area_partner_constructed": False, "natural_area_partner_excluded": False,
                "actual_individual_second_exponent_identified": False,
                "arbitrary_order_saved_target_proved": False,
                "complete_target_decomposition_constructed": False,
                "original_problem_solved": False,
            }}



if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
