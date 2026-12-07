#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 194 formal witness.

No project module or repository file is imported or read.  Shifted-ballot
enumeration, area, tableau descents, strict diagrams, inverse words, all four
families, zero-set decoders, censuses, and every JSON field are rebuilt here.
Normal and optimized bytes coincide.
"""
from __future__ import annotations

from collections import defaultdict
import itertools
import json
import math
import sys

EXHAUSTIVE_MAX_ORDER = 8
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (20,)
COLLISION_REPLAY_ORDERS = tuple(range(5, 13)) + (20,)
HIGH_ORDER_REPLAY_ORDERS = (50, 1000)
EXPECTED_AREA_FIVE_COUNTS = {1: 0, 2: 0, 3: 2, 4: 7, 5: 19, 6: 44, 7: 91, 8: 173}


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




def independent_staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def independent_maximal_runs(rows: tuple[int, ...]) -> list[tuple[int, int]]:
    rows = tuple(rows)
    require(rows and list(rows) == sorted(set(rows)) and
            all(type(row) is int and row >= 0 for row in rows), rows)
    result = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result


def independent_corner_word(n: int, rows: tuple[int, ...]) -> str:
    validate_order(n)
    rows = tuple(rows)
    require(rows and list(rows) == sorted(set(rows)) and
            0 <= rows[0] <= rows[-1] < n, (n, rows))
    pieces = []
    position = 0
    for number, (start, length) in enumerate(independent_maximal_runs(rows)):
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


class VerificationError(ValueError):
    """A loss composition, word, signature, inverse, census, or witness failed."""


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
    return independent_staircase(n)


def maximal_runs(rows: tuple[int, ...]) -> list[tuple[int, int]]:
    return independent_maximal_runs(rows)


def path_record(word: str) -> dict:
    return independent_path_record(word)


def loss_vector(n: int, losses: dict[int, int]) -> list[int]:
    return [losses.get(row, 0) for row in range(n)]


def partition_from_losses(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    """Subtract a total-loss-five vector and trim its zero tail."""
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n and
                type(loss) is int and loss >= 0 for row, loss in losses.items()),
            (n, losses))
    require(sum(losses.values()) == 5, (n, losses))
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
    losses = {h: 2, h + 1: 1, singles[0]: 1, singles[1]: 1}
    return partition_from_losses(n, losses)


def double_partition(n: int, i: int) -> tuple[int, ...]:
    validate_order(n, 3)
    require(type(i) is int and 0 <= i <= n - 3, (n, i))
    return partition_from_losses(n, {i: 2, i + 1: 2, i + 2: 1})


def terminal_partition(n: int, k: int) -> tuple[int, ...]:
    validate_order(n, 3)
    require(type(k) is int and 0 <= k <= n - 3, (n, k))
    return partition_from_losses(n, {k: 1, n - 2: 3, n - 1: 1})


def corner_word(n: int, rows: tuple[int, ...]) -> str:
    return independent_corner_word(n, rows)


def replace_en_with_ne(word: str, heavy_row: int) -> str:
    """Add the second unit loss at a row whose successor is also a corner."""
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
    """Odd descent positions and even descents of a one-corner-per-row word."""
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
    """The proved exhaustive collision list, without constructing any path."""
    validate_order(n)
    specs: list[dict] = []
    if n >= 5:
        specs.append({
            "kind": "mixed", "parameter": None,
            "left": ("terminal_three_one_one", (n - 5,)),
            "right": ("two_one_one_one", (n - 4, n - 5, n - 1)),
        })
    if n >= 6:
        for a in range(1, n - 4):
            specs.append({
                "kind": "moving_pair", "parameter": a,
                "left": ("two_one_one_one", (a, a - 1, a + 4)),
                "right": ("two_one_one_one", (a + 2, a - 1, a + 4)),
            })
        for b in range(n - 5):
            specs.append({
                "kind": "terminal_sweep", "parameter": b,
                "left": ("two_one_one_one", (n - 4, b, n - 5)),
                "right": ("two_one_one_one", (n - 2, b, n - 5)),
            })
        specs.append({
            "kind": "terminal_exception", "parameter": None,
            "left": ("two_one_one_one", (n - 5, n - 6, n - 3)),
            "right": ("two_one_one_one", (n - 2, n - 6, n - 3)),
        })
    return specs


def normalized_reading(reading: tuple[str, tuple[int, ...]]) -> tuple[str, tuple[int, ...]]:
    return reading[0], tuple(reading[1])


def decode_area_five_signature(n: int, signature: list[int]) -> list[tuple[str, tuple[int, ...]]]:
    """Return every area-five reading and reject every other signature.

    Even descents recover the ordinary single corners.  Only the heavy row is
    then searched; every candidate must reproduce the complete signature.  A
    two-reading output is checked against the proved exhaustive collision list.
    """
    validate_order(n, 3)
    require(type(signature) is list and
            all(type(position) is int for position in signature), (n, signature))
    require(signature == sorted(set(signature)), (n, signature))
    require(all(1 <= position < 2 * n for position in signature), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    candidates: list[tuple[str, tuple[int, ...]]] = []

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
        possible: set[int] = set()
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


def base_record(n: int, family: str, parameters: tuple[int, ...],
                losses: dict[int, int], partition: tuple[int, ...], word: str,
                signature: list[int], check_strict_inverse: bool) -> dict:
    actual = path_record(word)
    require(actual["area"] == 5, (n, family, parameters, actual))
    require(actual["descent_positions"] == signature,
            (n, family, parameters, actual, signature))
    require(partition_from_losses(n, losses) == partition, (n, family, parameters))
    checked_strict_inverse(n, partition, word, check_strict_inverse)
    decoded = decode_area_five_signature(n, signature)
    require((family, parameters) in decoded, (n, family, parameters, decoded))
    return {
        "family": family, "parameters": list(parameters),
        "strict_partition": list(partition),
        "strict_inverse_checked": check_strict_inverse,
        "loss_vector": loss_vector(n, losses),
        "support_rows": sorted(losses),
        "even_descent_positions": [position for position in signature if position % 2 == 0],
        "odd_zero_rows": odd_zero_rows(n, signature),
        **actual,
    }


def five_corner_record(n: int, rows: tuple[int, ...],
                       check_strict_inverse: bool = True) -> dict:
    rows = validate_rows(n, rows, 5)
    partition = five_corner_partition(n, rows)
    return base_record(n, "five_corners", rows, {row: 1 for row in rows},
                       partition, five_corner_word(n, rows),
                       five_corner_signature(n, rows), check_strict_inverse)


def heavy_record(n: int, h: int, singles: tuple[int, int],
                 check_strict_inverse: bool = True) -> dict:
    singles = validate_heavy_parameters(n, h, singles)
    partition = heavy_partition(n, h, singles)
    losses = {h: 2, h + 1: 1, singles[0]: 1, singles[1]: 1}
    row = base_record(n, "two_one_one_one", (h, *singles), losses, partition,
                      heavy_word(n, h, singles), heavy_signature(n, h, singles),
                      check_strict_inverse)
    row.update({"heavy_row": h, "ordinary_single_rows": list(singles),
                "forced_successor_row": h + 1,
                "terminal_ordinary_single": singles[1] == n - 1,
                "terminal_heavy_pair": h == n - 2})
    return row


def double_record(n: int, i: int, check_strict_inverse: bool = True) -> dict:
    partition = double_partition(n, i)
    row = base_record(n, "two_two_one", (i,), {i: 2, i + 1: 2, i + 2: 1},
                      partition, double_word(n, i), double_signature(n, i),
                      check_strict_inverse)
    row.update({"index_i": i, "terminal_run": i == n - 3})
    return row


def terminal_record(n: int, k: int, check_strict_inverse: bool = True) -> dict:
    partition = terminal_partition(n, k)
    row = base_record(n, "terminal_three_one_one", (k,),
                      {k: 1, n - 2: 3, n - 1: 1}, partition,
                      terminal_word(n, k), terminal_signature(n, k),
                      check_strict_inverse)
    row.update({"index_k": k, "ordinary_single_adjacent_to_terminal": k == n - 3})
    return row


def record_from_family(n: int, reading: tuple[str, tuple[int, ...]],
                       check_strict_inverse: bool = False) -> dict:
    family, parameters = reading
    if family == "five_corners":
        return five_corner_record(n, parameters, check_strict_inverse)
    if family == "two_one_one_one":
        return heavy_record(n, parameters[0], (parameters[1], parameters[2]),
                            check_strict_inverse)
    if family == "two_two_one":
        return double_record(n, parameters[0], check_strict_inverse)
    if family == "terminal_three_one_one":
        return terminal_record(n, parameters[0], check_strict_inverse)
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


def area_five_path_count(n: int) -> int:
    validate_order(n)
    return binomial(n, 5) + 3 * binomial(n - 1, 3) + 2 * max(0, n - 2)


def area_five_collision_class_count(n: int) -> int:
    validate_order(n)
    if n <= 4:
        return 0
    return 1 if n == 5 else 2 * n - 8


def area_five_key_count(n: int) -> int:
    return area_five_path_count(n) - area_five_collision_class_count(n)


def collision_pair_record(n: int, kind: str, parameter: int | None = None,
                          check_strict_inverse: bool = False) -> dict:
    matches = [spec for spec in expected_collision_specs(n)
               if spec["kind"] == kind and spec["parameter"] == parameter]
    require(len(matches) == 1, (n, kind, parameter))
    spec = matches[0]
    first = record_from_family(n, spec["left"], check_strict_inverse)
    second = record_from_family(n, spec["right"], check_strict_inverse)
    require(first["word"] != second["word"], (n, spec))
    require(first["descent_positions"] == second["descent_positions"], (n, spec))
    classes = collision_classes([first, second])
    require(len(classes) == 1 and classes[0]["fiber_size"] == 2, (n, spec, classes))
    decoded = decode_area_five_signature(n, first["descent_positions"])
    require(set(decoded) == {spec["left"], spec["right"]}, (n, spec, decoded))
    return {
        "order": n, "collision_kind": kind, "family_parameter": parameter,
        "first": first, "second": second, "collision_class": classes[0],
        "suspension_of_the_order_five_area_five_collision": kind == "mixed",
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def expected_collision_pairs(n: int, check_strict_inverse: bool = False) -> list[dict]:
    pairs = [collision_pair_record(n, spec["kind"], spec["parameter"],
                                   check_strict_inverse)
             for spec in expected_collision_specs(n)]
    pairs.sort(key=lambda row: row["collision_class"]["descent_positions"])
    require(len(pairs) == area_five_collision_class_count(n), n)
    require(len({tuple(row["collision_class"]["descent_positions"]) for row in pairs}) ==
            len(pairs), n)
    return pairs


def expected_collision_classes(n: int) -> list[dict]:
    return [pair["collision_class"] for pair in expected_collision_pairs(n)]


def area_five_records(n: int, check_strict_inverse: bool = True) -> list[dict]:
    """The complete four-family area-five fiber, built from proved formulas."""
    validate_order(n)
    records: list[dict] = []
    if n >= 5:
        records.extend(five_corner_record(n, rows, check_strict_inverse)
                       for rows in itertools.combinations(range(n), 5))
    if n >= 4:
        for h in range(n - 1):
            remaining = [row for row in range(n) if row not in (h, h + 1)]
            records.extend(heavy_record(n, h, singles, check_strict_inverse)
                           for singles in itertools.combinations(remaining, 2))
    records.extend(double_record(n, i, check_strict_inverse)
                   for i in range(max(0, n - 2)))
    records.extend(terminal_record(n, k, check_strict_inverse)
                   for k in range(max(0, n - 2)))
    records.sort(key=lambda row: row["word"])
    expected_count = area_five_path_count(n)
    require(len(records) == expected_count, (n, len(records), expected_count))
    require(len({row["word"] for row in records}) == expected_count, n)
    actual_collisions = collision_classes(records)
    require(actual_collisions == expected_collision_classes(n), (n, actual_collisions))
    require(len({tuple(row["descent_positions"]) for row in records}) ==
            area_five_key_count(n), n)
    return records


def family_counts(records: list[dict]) -> dict:
    return {family: sum(row["family"] == family for row in records)
            for family in ("five_corners", "two_one_one_one", "two_two_one",
                           "terminal_three_one_one")}


def formula_replay(n: int) -> dict:
    records = area_five_records(n)
    collisions = collision_classes(records)
    counts = family_counts(records)
    require(counts == {
        "five_corners": binomial(n, 5),
        "two_one_one_one": 3 * binomial(n - 1, 3),
        "two_two_one": max(0, n - 2),
        "terminal_three_one_one": max(0, n - 2),
    }, (n, counts))
    return {
        "order": n, "family_counts": counts,
        "area_five_path_count": len(records),
        "area_five_key_count": len(records) - len(collisions),
        "collision_class_count": len(collisions), "collision_classes": collisions,
        "records": records,
        "closed_form_replay_not_full_path_enumeration": True,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def census_order(n: int) -> dict:
    """Exhaust the whole order, then compare its area-five fiber to the formulas."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    paths = [path_record(word) for word in sorted(shifted_ballot_words(n))]
    require(len(paths) == math.comb(2 * n, n), n)
    actual = [row for row in paths if row["area"] == 5]
    for row in actual:
        partition = root_filter_partition(n, row["word"])
        row["strict_partition"] = list(partition)
        delta = staircase(n)
        row["loss_vector"] = [delta[i] - (partition[i] if i < len(partition) else 0)
                              for i in range(n)]
    expected = area_five_records(n)
    require([coordinate_record(row) for row in actual] ==
            [coordinate_record(row) for row in expected], (n, actual, expected))
    collisions = collision_classes(actual)
    require(collisions == expected_collision_classes(n), (n, collisions))
    require(len(actual) == EXPECTED_AREA_FIVE_COUNTS[n] == area_five_path_count(n),
            (n, len(actual)))
    return {
        "order": n, "all_paths_checked": len(paths),
        "area_five_path_count": len(actual),
        "area_five_key_count": len(actual) - len(collisions),
        "area_five_collision_class_count": len(collisions),
        "area_five_collision_classes": collisions, "area_five_records": actual,
        "matches_complete_closed_form_classification": True,
        "exhaustive_for_this_order_only": True,
    }


def high_order_boundary_replay(n: int) -> dict:
    """Explicit representatives only; never materialize the full area-five fiber."""
    validate_order(n, 7)
    records = [
        five_corner_record(n, (0, 1, 2, 3, 4), False),
        five_corner_record(n, (0, 1, 2, 3, n - 1), False),
        heavy_record(n, 0, (2, 3), False),
        heavy_record(n, n - 2, (0, 1), False),
        double_record(n, 0, False), double_record(n, n - 3, False),
        terminal_record(n, 0, False), terminal_record(n, n - 3, False),
    ]
    selected_specs = [
        ("mixed", None), ("moving_pair", 1), ("moving_pair", n - 5),
        ("terminal_sweep", 0), ("terminal_sweep", n - 6),
        ("terminal_exception", None),
    ]
    for kind, parameter in selected_specs:
        pair = collision_pair_record(n, kind, parameter, False)
        records.extend((pair["first"], pair["second"]))
    by_word = {row["word"]: row for row in records}
    require(len(by_word) == 20, (n, len(by_word)))
    records = [by_word[word] for word in sorted(by_word)]
    require(all(row["area"] == 5 and not row["strict_inverse_checked"]
                for row in records), n)
    collisions = collision_classes(records)
    require(len(collisions) == 6 and all(row["fiber_size"] == 2 for row in collisions),
            (n, collisions))
    return {
        "order": n, "arithmetic_area_five_path_count": area_five_path_count(n),
        "arithmetic_area_five_key_count": area_five_key_count(n),
        "arithmetic_collision_class_count": area_five_collision_class_count(n),
        "representatives": records, "representative_collision_classes": collisions,
        "full_fiber_enumerated": False,
        "strict_partition_bijection_replayed_at_this_order": False,
    }


def metadata() -> dict:
    return {
        "round": 194, "section": 200, "date": "2026-12-07",
        "title": "Exact arbitrary-order area-five full-descent-set collisions",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=5",
        "independent_structure_source": (
            "shifted-staircase loss compositions, maximal-run corner words, local "
            "EN-to-NE replacements, and zero sets on odd descent positions; "
            "independently replayed using only the standard library"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "complete_strict_diagram_classification": (
            "Write beta_i=delta_(n,i)-mu_i with sum(beta_i)=5.  Before the zero tail, "
            "strictness is beta_i<=beta_(i+1)+1.  A loss at least 4 is impossible: it "
            "would either create an internal zero or force a further loss at least 3.  "
            "A positive-part row of loss 3 can only occur in the terminal erasure of "
            "the last two rows.  Each loss 2 forces its successor to have positive loss.  "
            "The legal types are therefore exactly five single corners on any five rows; "
            "one loss 2 at h, a forced loss 1 at h+1, and two further single corners; "
            "a contiguous (2,2,1) block; and terminal (3,1) together with one earlier "
            "single corner.  All other compositions fail strictness, positivity, or the "
            "terminal condition."
        ),
        "uniform_corner_run_and_replacement_words": (
            "For a support R, C(n,R) is the maximal-run corner word.  Its even descents "
            "are 2r+2 for nonterminal r in R.  Its missing odd positions are 2r+1 for "
            "r in R, together with 2e+3 for every nonterminal run end e.  The heavy "
            "family H(n,h;S) is obtained from C(n,{h,h+1} union S) by replacing the EN "
            "at zero-based offset 2h+2 by NE.  This removes even descents 2h+2 and "
            "2h+4 and restores odd position 2h+3.  The (2,2,1) word applies the same "
            "replacement at i and i+1.  The terminal (3,1,1) word changes the final EN "
            "of C(n,{k,n-2,n-1}) to NN and removes even descent 2n-2."
        ),
        "zero_set_formulas": (
            "For H(n,h;S), let R={h,h+1} union S.  The zero set on odd positions, "
            "indexed by r for position 2r+1, is Z=S union {h} union {e+1:e is a "
            "nonterminal run end of R}.  Its even descents are indexed by the "
            "nonterminal rows of S.  For the (2,2,1) family there are no even descents; "
            "the odd zero rows are {i,i+3} when i<n-3 and {n-3} when i=n-3.  For the "
            "terminal family the unique even descent is 2k+2; its odd zero rows are "
            "{k,k+1,n-2,n-1} when k<n-3 and {n-3,n-2,n-1} when k=n-3."
        ),
        "heavy_family_collision_equation": (
            "Fix the two ordinary singles S.  Even descents recover S, including whether "
            "the terminal row belongs to S, so only h can vary.  If the heavy pair is "
            "nonadjacent to S, h is not a fixed run-successor zero and is recovered from "
            "Z.  Hence a nonidentity equality contains a heavy pair adjacent to S.  For "
            "fixed S there are at most four such left or right contact positions; direct "
            "comparison of the displayed run-successor sets, including the terminal "
            "heavy pair h=n-2, leaves exactly three families: (i) H(a;{a-1,a+4}) equals "
            "H(a+2;{a-1,a+4}) for 1<=a<=n-5; (ii) H(n-4;{b,n-5}) equals "
            "H(n-2;{b,n-5}) for 0<=b<=n-6; and (iii) H(n-5;{n-6,n-3}) equals "
            "H(n-2;{n-6,n-3}).  The three families are pairwise disjoint."
        ),
        "mixed_collision_and_other_families": (
            "A mixed collision must compare T(k) with H(h;{k,n-1}).  If k=n-3, the "
            "heavy zero h cannot fit the three-element terminal zero set.  If k<n-3, "
            "membership of h forces h=k+1.  For k<n-4 the remaining zero equality is "
            "k+3=n-2, hence k=n-5; the case k=n-4 has different zero-set sizes.  The "
            "only mixed equality is therefore T(n-5)=H(n-4;{n-5,n-1}) for n>=5.  "
            "Five-corner paths have four or five even descents and are internally "
            "decoded by their fixed cardinality.  Double paths have no even descents "
            "and their zero formulas recover i.  Terminal paths have one even descent "
            "recovering k.  No other internal or cross-family equality remains."
        ),
        "exact_collision_conclusion": (
            "All collision classes have size two.  There are none for n<=4, exactly one "
            "for n=5, and exactly 2n-8 for n>=6: one mixed class and 2n-9 heavy-family "
            "classes.  The mixed class is precisely the order-five area-five collision "
            "from Round 191 and its NE suspensions.  The other classes explain every "
            "additional area-five collision."
        ),
        "area_five_path_count": "C(n,5)+3C(n-1,3)+2(n-2) for n>=3; zero for n<=2",
        "area_five_key_count": (
            "C(n,5)+3C(n-1,3)+2(n-2)-c_n for n>=3, where c_5=1 and "
            "c_n=2n-8 for n>=6; equivalently C(n,5)+3C(n-1,3)+4 for n>=6"
        ),
        "areas_proved_complete_at_every_order": [0, 1, 2, 3],
        "area_four_exactly_classified_at_every_order": True,
        "area_five_exactly_classified_at_every_order": True,
        "area_five_complete_at_every_order": False,
        "global_key_injective_claimed": False,
        "global_collision_classification_claimed": False,
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "partner_excluded": False, "partner_constructed": False,
        "saved_target_used": False, "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [census_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    collisions = [pair for n in COLLISION_REPLAY_ORDERS
                  for pair in expected_collision_pairs(n)]
    high = [high_order_boundary_replay(n) for n in HIGH_ORDER_REPLAY_ORDERS]
    require(sum(row["all_paths_checked"] for row in finite) == 17576, finite)
    require(sum(row["area_five_path_count"] for row in finite) == 336, finite)
    require(sum(row["area_five_collision_class_count"] for row in finite) == 19, finite)
    require([row["area_five_path_count"] for row in finite] ==
            [EXPECTED_AREA_FIVE_COUNTS[n] for n in range(1, 9)], finite)
    require(sum(row["area_five_path_count"] for row in formulas) == 21758, formulas)
    require(sum(row["collision_class_count"] for row in formulas) == 103, formulas)
    require(len(collisions) == 103, collisions)
    require(sum(len(row["representatives"]) for row in high) == 40, high)
    require([row["arithmetic_area_five_path_count"] for row in high] ==
            [2174128, 8250788257693], high)
    require([row["arithmetic_area_five_key_count"] for row in high] ==
            [2174036, 8250788255701], high)
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_area_five_censuses": finite,
        "closed_form_area_five_replays": formulas,
        "closed_form_collision_replays": collisions,
        "high_order_boundary_replays": high,
        "summary": {
            "areas_with_arbitrary_order_descent_set_completeness": [0, 1, 2, 3],
            "area_five_count_formula": "C(n,5)+3C(n-1,3)+2(n-2) for n>=3",
            "area_five_key_formula": (
                "C(n,5)+3C(n-1,3)+4 for n>=6; 18 at n=5; "
                "7 at n=4; 2 at n=3; zero below"
            ),
            "area_five_collision_classes_for_n_at_most_four": 0,
            "area_five_collision_classes_for_n_equal_five": 1,
            "area_five_collision_classes_for_n_at_least_six": "2n-8",
            "area_five_collision_fiber_sizes": [2],
            "mixed_collision_classes_for_each_n_at_least_five": 1,
            "heavy_family_collision_classes_for_each_n_at_least_six": "2n-9",
            "global_key_injective_claimed": False,
            "global_collision_classification_claimed": False,
            "area_five_collision_is_partner_nonexistence_proof": False,
            "other_area_five_paths_are_partner_existence_proof": False,
            "partner_constructed": False, "partner_excluded": False,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "all_paths_checked_per_order_sum": 17576,
            "finite_area_five_records": 336,
            "finite_area_five_collision_classes": 19,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_area_five_records": 21758,
            "closed_form_collision_replay_orders": list(COLLISION_REPLAY_ORDERS),
            "closed_form_collision_classes": 103,
            "closed_form_collision_replay_records": 206,
            "high_order_replay_orders": list(HIGH_ORDER_REPLAY_ORDERS),
            "high_order_explicit_representatives": 40,
            "high_order_representative_collision_classes": 12,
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
                "The loss-composition classification, uniform replacement words, odd "
                "zero-set equations, and parity/run exclusions prove the result at every "
                "order.  No finite enumeration is a logical premise."
            ),
            "finite_census": (
                "Orders one through eight enumerate 17576 paths in total and 336 "
                "area-five paths.  Collision counts by order are 0,0,0,0,1,4,6,8.  "
                "These are finite facts."
            ),
            "closed_form_and_high_order_replay": (
                "The 21758 closed-form records and 103 separately listed collision "
                "pairs replay proved formulas.  Orders 50 and 1000 use 20 explicit "
                "representatives each; their full area-five fibers are not enumerated."
            ),
            "global_boundary": (
                "This theorem classifies only area five.  Round 191 also found an "
                "area-eight collision, and collisions outside area five or at higher "
                "areas are not claimed exhaustive.  Global noninjectivity from order "
                "five is unchanged."
            ),
            "partner_meaning": (
                "The collisions identify precise information loss in this one key; they "
                "do not exclude every natural area partner.  Unique decoding of all "
                "other area-five paths likewise does not construct a natural partner or "
                "prove preservation of the saved target."
            ),
            "original_problem": (
                "No natural area partner, actual individual second exponent, "
                "arbitrary-order saved target, or complete target decomposition is "
                "obtained.  The original problem remains unsolved."
            ),
        },
    }




def main() -> None:
    result = build_analysis()
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
