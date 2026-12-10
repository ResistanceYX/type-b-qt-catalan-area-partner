#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 212 formal witness.

No project module or repository file is imported or read. Shifted-ballot
enumeration, area, tableau descents, strict diagrams, inverse words, the complete
area-four decoder, reverse transport, normalized separation invariants, and every
JSON field are rebuilt here. Normal and optimized bytes coincide.
"""
from __future__ import annotations

from collections import defaultdict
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


def partition_from_losses(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n and
                type(loss) is int and loss >= 0
                for row, loss in losses.items()), (n, losses))
    partition = list(staircase(n))
    for row, loss in losses.items():
        partition[row] -= loss
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition), (n, losses, partition))
    require(all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)), (n, losses, partition))
    require(sum(partition) == n * n - 4, (n, losses, partition))
    return tuple(partition)


def four_corner_partition(n: int, rows: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n, 4)
    require(len(rows) == 4, (n, rows))
    return corner_partition(n, rows)


def four_corner_word(n: int, rows: tuple[int, ...]) -> str:
    four_corner_partition(n, rows)
    return corner_word(n, rows)


def a_partition(n: int, i: int, k: int) -> tuple[int, ...]:
    validate_order(n, 3)
    require(all(type(value) is int for value in (i, k)) and
            0 <= i and i + 2 <= k < n, (n, i, k))
    return partition_from_losses(n, {i: 2, i + 1: 1, k: 1})


def b_partition(n: int, i: int, j: int) -> tuple[int, ...]:
    validate_order(n, 3)
    require(all(type(value) is int for value in (i, j)) and
            0 <= i < j <= n - 2, (n, i, j))
    return partition_from_losses(n, {i: 1, j: 2, j + 1: 1})


def terminal_partition(n: int) -> tuple[int, ...]:
    validate_order(n, 2)
    return partition_from_losses(n, {n - 2: 3, n - 1: 1})


def a_word(n: int, i: int, k: int) -> str:
    a_partition(n, i, k)
    suffix = "NE" * max(0, n - k - 2)
    if k == i + 2:
        core = "NNNEEN" if k == n - 1 else "NNNEENEE"
        return "NE" * i + core + suffix
    return ("NE" * i + "NNNEEE" + "NE" * (k - i - 3) +
            ("NN" if k == n - 1 else "NNEE") + suffix)


def b_word(n: int, i: int, j: int) -> str:
    b_partition(n, i, j)
    suffix = "NE" * max(0, n - j - 3)
    if j == i + 1:
        core = "NNENNE" if j == n - 2 else "NNENNEEE"
        return "NE" * i + core + suffix
    return ("NE" * i + "NNEE" + "NE" * (j - i - 2) +
            ("NNNE" if j == n - 2 else "NNNEEE") + suffix)


def terminal_word(n: int) -> str:
    terminal_partition(n)
    return "NE" * (n - 2) + "NNNN"


def a_signature(n: int, i: int, k: int) -> list[int]:
    a_partition(n, i, k)
    return sorted(odd_positions(1, 2 * i - 1) + [2 * i + 3] +
                  odd_positions(2 * i + 7, 2 * k - 1) +
                  ([2 * k + 2] if k < n - 1 else []) +
                  odd_positions(2 * k + 5, 2 * n - 1))


def b_signature(n: int, i: int, j: int) -> list[int]:
    b_partition(n, i, j)
    return sorted(odd_positions(1, 2 * i - 1) + [2 * i + 2] +
                  odd_positions(2 * i + 5, 2 * j - 1) + [2 * j + 3] +
                  odd_positions(2 * j + 7, 2 * n - 1))


def terminal_signature(n: int) -> list[int]:
    terminal_partition(n)
    return odd_positions(1, 2 * n - 5)


def code_from_length_distance(length: int, distance: int) -> str:
    require(type(length) is int and type(distance) is int and
            length >= 3 and 1 <= distance <= length - 2, (length, distance))
    code = ["0"] * length
    for position in range(2, distance):
        code[position] = "1"
    code[distance + 1] = "1"
    for position in range(distance + 3, length):
        code[position] = "1"
    return "".join(code)


def b_code(n: int, i: int, j: int) -> str:
    signature = set(b_signature(n, i, j))
    length = n - i
    code = "".join("1" if 2 * i + 2 * position + 1 in signature else "0"
                   for position in range(length))
    require(code == code_from_length_distance(length, j - i), (n, i, j, code))
    return code


def first_missing_odd(n: int, signature: list[int]) -> int | None:
    validate_order(n)
    missing = sorted(set(odd_positions(1, 2 * n - 1)) - set(signature))
    return missing[0] if missing else None


def decode_area_four_signature(n: int, signature: list[int]) -> list[tuple[str, tuple[int, ...]]]:
    validate_order(n, 2)
    require(type(signature) is list and
            all(type(position) is int for position in signature), (n, signature))
    require(signature == sorted(set(signature)), (n, signature))
    require(all(1 <= position < 2 * n for position in signature), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    candidates: list[tuple[str, tuple[int, ...]]] = []
    signature_set = set(signature)
    gap = first_missing_odd(n, signature)
    if len(even) in (3, 4):
        rows = [(position - 2) // 2 for position in even]
        if len(rows) == 3:
            rows.append(n - 1)
        if (len(rows) == 4 and 0 <= rows[0] and
                all(rows[t] < rows[t + 1] for t in range(3)) and rows[-1] < n):
            rows_tuple = tuple(rows)
            expected = path_record(four_corner_word(n, rows_tuple))["descent_positions"]
            if signature == expected:
                candidates.append(("four_corners", rows_tuple))
    elif len(even) == 1:
        recovered = (even[0] - 2) // 2
        if gap is not None and gap % 2 == 1:
            i = (gap - 1) // 2
            k = recovered
            if 0 <= i and i + 2 <= k < n - 1 and signature == a_signature(n, i, k):
                candidates.append(("two_one_one", (i, k)))
        i = recovered
        if 0 <= i <= n - 3:
            length = n - i
            code = "".join(
                "1" if 2 * i + 2 * position + 1 in signature_set else "0"
                for position in range(length)
            )
            distances = set()
            if code == code_from_length_distance(length, length - 2):
                distances.add(length - 2)
            zero_positions = [position for position, bit in enumerate(code) if bit == "0"]
            if zero_positions:
                distance = max(zero_positions) - 2
                if (1 <= distance <= length - 3 and
                        code == code_from_length_distance(length, distance)):
                    distances.add(distance)
            for distance in sorted(distances):
                j = i + distance
                if signature == b_signature(n, i, j):
                    candidates.append(("one_two_one", (i, j)))
    elif not even:
        if gap is not None and gap % 2 == 1:
            i = (gap - 1) // 2
            if 0 <= i <= n - 3 and signature == a_signature(n, i, n - 1):
                candidates.append(("two_one_one", (i, n - 1)))
        if signature == terminal_signature(n):
            candidates.append(("terminal_three_one", ()))
    candidates = sorted(set(candidates))
    require(candidates, (n, signature, "not an area-four signature"))
    require(len(candidates) == 1 or
            (len(candidates) == 2 and
             all(family == "one_two_one" for family, _ in candidates)),
            (n, signature, candidates, "unexpected cross-family or larger collision"))
    return candidates


def checked_strict_inverse(n: int, partition: tuple[int, ...], word: str,
                           enabled: bool) -> None:
    if enabled:
        require(path_from_partition(n, partition) == word, (n, partition, word))
        require(root_filter_partition(n, word) == partition, (n, partition, word))


def base_record(n: int, family: str, parameters: tuple[int, ...],
                partition: tuple[int, ...], word: str,
                check_strict_inverse: bool) -> dict:
    actual = path_record(word)
    require(actual["area"] == 4, (n, family, parameters, actual))
    checked_strict_inverse(n, partition, word, check_strict_inverse)
    decoded = decode_area_four_signature(n, actual["descent_positions"])
    require((family, parameters) in decoded, (n, family, parameters, decoded))
    return {"family": family, "parameters": list(parameters),
            "strict_partition": list(partition),
            "strict_inverse_checked": check_strict_inverse, **actual}


def four_corner_record(n: int, rows: tuple[int, ...],
                       check_strict_inverse: bool = True) -> dict:
    partition = four_corner_partition(n, rows)
    word = four_corner_word(n, rows)
    row = base_record(n, "four_corners", rows, partition, word, check_strict_inverse)
    even = [2 * value + 2 for value in rows if value < n - 1]
    require([d for d in row["descent_positions"] if d % 2 == 0] == even,
            (n, rows, row, even))
    row.update({"deleted_corner_rows": list(rows), "terminal_corner": rows[-1] == n - 1,
                "even_descent_positions": even})
    return row


def a_record(n: int, i: int, k: int, check_strict_inverse: bool = True) -> dict:
    partition = a_partition(n, i, k)
    word = a_word(n, i, k)
    row = base_record(n, "two_one_one", (i, k), partition, word, check_strict_inverse)
    signature = a_signature(n, i, k)
    require(row["descent_positions"] == signature, (n, i, k, row, signature))
    even = [2 * k + 2] if k < n - 1 else []
    require([d for d in signature if d % 2 == 0] == even, (n, i, k, signature))
    require(first_missing_odd(n, signature) == 2 * i + 1, (n, i, k, signature))
    row.update({"index_i": i, "index_k": k, "terminal_single_corner": k == n - 1,
                "even_descent_positions": even,
                "first_missing_odd_position": 2 * i + 1})
    return row


def b_record(n: int, i: int, j: int, check_strict_inverse: bool = True) -> dict:
    partition = b_partition(n, i, j)
    word = b_word(n, i, j)
    row = base_record(n, "one_two_one", (i, j), partition, word, check_strict_inverse)
    signature = b_signature(n, i, j)
    require(row["descent_positions"] == signature, (n, i, j, row, signature))
    require([d for d in signature if d % 2 == 0] == [2 * i + 2],
            (n, i, j, signature))
    code = b_code(n, i, j)
    row.update({"index_i": i, "index_j": j, "code_length": n - i,
                "code_distance": j - i, "odd_membership_code": code,
                "adjacent_heavy_block": j == i + 1,
                "terminal_heavy_block": j == n - 2,
                "even_descent_positions": [2 * i + 2]})
    return row


def terminal_record(n: int, check_strict_inverse: bool = True) -> dict:
    partition = terminal_partition(n)
    word = terminal_word(n)
    row = base_record(n, "terminal_three_one", (), partition, word, check_strict_inverse)
    signature = terminal_signature(n)
    require(row["descent_positions"] == signature, (n, row, signature))
    require(not [d for d in signature if d % 2 == 0], (n, signature))
    require(first_missing_odd(n, signature) == 2 * n - 3, (n, signature))
    row.update({"even_descent_positions": [],
                "first_missing_odd_position": 2 * n - 3})
    return row


def coordinate_record(row: dict) -> dict:
    return {key: row[key] for key in
            ("word", "area", "descent_positions", "strict_partition")}


def collision_classes(records: list[dict]) -> list[dict]:
    fibers: dict[tuple[int, ...], list[str]] = defaultdict(list)
    for row in records:
        fibers[tuple(row["descent_positions"])].append(row["word"])
    return [{"descent_positions": list(signature), "words": sorted(words),
             "fiber_size": len(words)}
            for signature, words in sorted(fibers.items()) if len(words) > 1]


def area_four_path_count(n: int) -> int:
    validate_order(n)
    return math.comb(n, 4) + 2 * math.comb(n - 1, 2) + int(n >= 2)


def area_four_key_count(n: int) -> int:
    return area_four_path_count(n) - int(n >= 5)


def collision_pair_record(n: int, check_strict_inverse: bool = False) -> dict:
    validate_order(n, 5)
    i = n - 5
    first = b_record(n, i, i + 1, check_strict_inverse)
    second = b_record(n, i, n - 2, check_strict_inverse)
    require(first["word"] != second["word"], n)
    require(first["descent_positions"] == second["descent_positions"], n)
    require((first["odd_membership_code"], second["odd_membership_code"]) ==
            ("00101", "00101"), n)
    require(first["word"] == "NE" * i + "NNENNEEENE", (n, first))
    require(second["word"] == "NE" * i + "NNEENENNNE", (n, second))
    expected_signature = sorted(odd_positions(1, 2 * i - 1) +
                                [2 * i + 2, 2 * i + 5, 2 * i + 9])
    require(first["descent_positions"] == expected_signature, (n, first, expected_signature))
    decoded = decode_area_four_signature(n, expected_signature)
    require(decoded == [("one_two_one", (i, i + 1)),
                        ("one_two_one", (i, n - 2))], (n, decoded))
    return {
        "order": n, "index_i": i, "code_length": 5, "code_distances": [1, 3],
        "odd_membership_code": "00101", "first": first, "second": second,
        "collision_class": collision_classes([first, second])[0],
        "suspension_of_the_order_five_collision": True,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }



def area_four_collision_class_count(n: int) -> int:
    validate_order(n)
    return int(n >= 5)


def record_from_family(n: int, reading: tuple[str, tuple[int, ...]], check: bool) -> dict:
    family, parameters = reading
    if family == "four_corners":
        return four_corner_record(n, parameters, check)
    if family == "two_one_one":
        return a_record(n, *parameters, check)
    if family == "one_two_one":
        return b_record(n, *parameters, check)
    require(family == "terminal_three_one" and parameters == (), reading)
    return terminal_record(n, check)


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



# Shared Round-212 mathematical body, with no project imports.
ROUND211_SOURCE_FIBERS = (('xs001', (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 22), ('NENENENENENENENENENENNENNN',)),
 ('xs002', (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25), ('NENENENENENENENENENENNNENE',)),
 ('xs003', (1, 3, 5, 7, 9, 11, 13, 15, 17, 20, 23), ('NENENENENENENENENENNENNEEN',)),
 ('xs004', (1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 22, 24), ('NENENENENENENENENNENENENEN',)),
 ('xs005', (1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 23), ('NENENENENENENENENNENENNEEE',)),
 ('xs006', (1, 3, 5, 7, 9, 11, 13, 15, 18, 23), ('NENENENENENENENENNEENNNEEN',)),
 ('xs007', (1, 3, 5, 7, 9, 11, 13, 15, 19, 22), ('NENENENENENENENENNNEENEENN',)),
 ('xs008', (1, 3, 5, 7, 9, 11, 13, 15, 19, 22, 24), ('NENENENENENENENENNNEENENEE',)),
 ('xs009', (1, 3, 5, 7, 9, 11, 13, 15, 19, 24), ('NENENENENENENENENNNEEENNEN',)),
 ('xs010', (1, 3, 5, 7, 9, 11, 13, 16, 18, 20, 22), ('NENENENENENENENNENENENEENN',)),
 ('xs011', (1, 3, 5, 7, 9, 11, 13, 16, 18, 20, 22, 24), ('NENENENENENENENNENENENENEE',)),
 ('xs012', (1, 3, 5, 7, 9, 11, 13, 16, 18, 23), ('NENENENENENENENNENEENNNEEE',)),
 ('xs013', (1, 3, 5, 7, 9, 11, 13, 16, 19, 21), ('NENENENENENENENNEENENENNNN',)),
 ('xs014',
  (1, 3, 5, 7, 9, 11, 13, 16, 19, 22, 25),
  ('NENENENENENENENNEENENNENNE', 'NENENENENENENENNENNEENEENE')),
 ('xs015',
  (1, 3, 5, 7, 9, 11, 13, 16, 19, 23),
  ('NENENENENENENENNEENENNNEEN', 'NENENENENENENENNENNEEENENN')),
 ('xs016', (1, 3, 5, 7, 9, 11, 13, 16, 19, 24), ('NENENENENENENENNENNEEENNEE',)),
 ('xs017', (1, 3, 5, 7, 9, 11, 13, 16, 20, 23), ('NENENENENENENENNEENNENNEEE',)),
 ('xs018', (1, 3, 5, 7, 9, 11, 13, 17, 19, 23, 25), ('NENENENENENENENNNENEEENENE',)),
 ('xs019', (1, 3, 5, 7, 9, 11, 13, 17, 20, 23), ('NENENENENENENENNNEENEENENN',)),
 ('xs020', (1, 3, 5, 7, 9, 11, 14, 16, 18, 20, 22, 25), ('NENENENENENENNENENENENEENE',)),
 ('xs021', (1, 3, 5, 7, 9, 11, 14, 16, 18, 20, 23), ('NENENENENENENNENENENEENENN',)),
 ('xs022', (1, 3, 5, 7, 9, 11, 14, 16, 18, 20, 24), ('NENENENENENENNENENENEENNEE',)),
 ('xs023', (1, 3, 5, 7, 9, 11, 14, 16, 18, 22), ('NENENENENENENNENENEENNEENN',)),
 ('xs024', (1, 3, 5, 7, 9, 11, 14, 16, 18, 22, 24), ('NENENENENENENNENENEENNENEE',)),
 ('xs025', (1, 3, 5, 7, 9, 11, 14, 16, 19, 21, 25), ('NENENENENENENNENEENENENNNE',)),
 ('xs026', (1, 3, 5, 7, 9, 11, 14, 16, 19, 22, 24), ('NENENENENENENNENEENENNENEN',)),
 ('xs027', (1, 3, 5, 7, 9, 11, 14, 16, 19, 23), ('NENENENENENENNENEENENNNEEE',)),
 ('xs028', (1, 3, 5, 7, 9, 11, 14, 16, 19, 23, 25), ('NENENENENENENNENENNEEENENE',)),
 ('xs029', (1, 3, 5, 7, 9, 11, 14, 16, 20, 22), ('NENENENENENENNENEENNENEENN',)),
 ('xs030', (1, 3, 5, 7, 9, 11, 14, 16, 20, 22, 24), ('NENENENENENENNENEENNENENEE',)),
 ('xs031', (1, 3, 5, 7, 9, 11, 14, 17, 19, 21), ('NENENENENENENNEENENENENNNN',)),
 ('xs032', (1, 3, 5, 7, 9, 11, 14, 17, 19, 22, 25), ('NENENENENENENNEENENENNENNE',)),
 ('xs033', (1, 3, 5, 7, 9, 11, 14, 17, 19, 23), ('NENENENENENENNEENENENNNEEN',)),
 ('xs034', (1, 3, 5, 7, 9, 11, 14, 17, 20, 22, 24), ('NENENENENENENNEENENNENENEN',)),
 ('xs035', (1, 3, 5, 7, 9, 11, 14, 17, 20, 23), ('NENENENENENENNEENENNENNEEE',)),
 ('xs036', (1, 3, 5, 7, 9, 11, 14, 17, 20, 23, 25), ('NENENENENENENNENNEENEENENE',)),
 ('xs037', (1, 3, 5, 7, 9, 11, 14, 17, 21, 23), ('NENENENENENENNENNEEENENENN',)),
 ('xs038', (1, 3, 5, 7, 9, 11, 14, 18, 20, 22), ('NENENENENENENNEENNENENEENN',)),
 ('xs039', (1, 3, 5, 7, 9, 11, 14, 18, 20, 22, 24), ('NENENENENENENNEENNENENENEE',)),
 ('xs040', (1, 3, 5, 7, 9, 11, 14, 18, 23), ('NENENENENENENNEENNEENNNEEE',)),
 ('xs041', (1, 3, 5, 7, 9, 11, 14, 19, 22, 25), ('NENENENENENENNEENNNEENEENE',)),
 ('xs042', (1, 3, 5, 7, 9, 11, 14, 19, 23), ('NENENENENENENNEENNNEEENENN',)),
 ('xs043', (1, 3, 5, 7, 9, 11, 14, 19, 24), ('NENENENENENENNEENNNEEENNEE',)),
 ('xs044', (1, 3, 5, 7, 9, 11, 15, 17, 21, 23, 25), ('NENENENENENENNNENEEENENENE',)),
 ('xs045', (1, 3, 5, 7, 9, 11, 15, 18, 20, 23, 25), ('NENENENENENENNNEENENEENENE',)),
 ('xs046', (1, 3, 5, 7, 9, 11, 15, 18, 21, 23), ('NENENENENENENNNEENEENENENN',)),
 ('xs047', (1, 3, 5, 7, 9, 11, 15, 18, 21, 24), ('NENENENENENENNNEENEENENNEE',)),
 ('xs048', (1, 3, 5, 7, 9, 11, 15, 18, 22, 25), ('NENENENENENENNNEENEENNEENE',)),
 ('xs049', (1, 3, 5, 7, 9, 11, 15, 19, 21, 24), ('NENENENENENENNNEEENENENNEN',)),
 ('xs050', (1, 3, 5, 7, 9, 11, 15, 19, 22), ('NENENENENENENNNEEENENNEENN',)),
 ('xs051', (1, 3, 5, 7, 9, 11, 15, 19, 22, 24), ('NENENENENENENNNEEENENNENEE',)),
 ('xs052', (1, 3, 5, 7, 9, 11, 15, 20, 22, 25), ('NENENENENENENNNEEENNENEENE',)),
 ('xs053', (1, 3, 5, 7, 9, 11, 15, 20, 23), ('NENENENENENENNNEEENNEENENN',)),
 ('xs054', (1, 3, 5, 7, 9, 11, 15, 20, 24), ('NENENENENENENNNEEENNEENNEE',)),
 ('xs055', (1, 3, 5, 7, 9, 12, 14, 16, 18, 20, 23, 25), ('NENENENENENNENENENENEENENE',)),
 ('xs056', (1, 3, 5, 7, 9, 12, 14, 16, 18, 21, 23), ('NENENENENENNENENENEENENENN',)),
 ('xs057', (1, 3, 5, 7, 9, 12, 14, 16, 19, 21, 24), ('NENENENENENNENENEENENENNEN',)),
 ('xs058', (1, 3, 5, 7, 9, 12, 14, 16, 19, 22), ('NENENENENENNENENEENENNEENN',)),
 ('xs059', (1, 3, 5, 7, 9, 12, 14, 16, 19, 22, 24), ('NENENENENENNENENEENENNENEE',)),
 ('xs060', (1, 3, 5, 7, 9, 12, 14, 16, 20, 23), ('NENENENENENNENENEENNEENENN',)),
 ('xs061', (1, 3, 5, 7, 9, 12, 14, 17, 19, 22, 24), ('NENENENENENNENEENENENNENEN',)),
 ('xs062', (1, 3, 5, 7, 9, 12, 14, 18, 20, 23), ('NENENENENENNENEENNENEENENN',)),
 ('xs063', (1, 3, 5, 7, 9, 12, 14, 19, 23, 25), ('NENENENENENNENEENNNEEENENE',)),
 ('xs064', (1, 3, 5, 7, 9, 12, 15, 17, 19, 23), ('NENENENENENNEENENENENNNEEN',)),
 ('xs065', (1, 3, 5, 7, 9, 12, 15, 17, 20, 22, 24), ('NENENENENENNEENENENNENENEN',)),
 ('xs066', (1, 3, 5, 7, 9, 12, 15, 17, 20, 23), ('NENENENENENNEENENENNENNEEE',)),
 ('xs067', (1, 3, 5, 7, 9, 12, 15, 18, 20, 22), ('NENENENENENNEENENNENENEENN',)),
 ('xs068', (1, 3, 5, 7, 9, 12, 15, 18, 20, 22, 24), ('NENENENENENNEENENNENENENEE',)),
 ('xs069', (1, 3, 5, 7, 9, 12, 15, 18, 20, 24), ('NENENENENENNEENENNENEENNEN',)),
 ('xs070', (1, 3, 5, 7, 9, 12, 15, 18, 21, 23, 25), ('NENENENENENNENNEENEENENENE',)),
 ('xs071', (1, 3, 5, 7, 9, 12, 15, 18, 22, 24), ('NENENENENENNEENENNEENNENEN',)),
 ('xs072', (1, 3, 5, 7, 9, 12, 15, 18, 23), ('NENENENENENNEENENNEENNNEEE',)),
 ('xs073', (1, 3, 5, 7, 9, 12, 15, 19, 21, 23), ('NENENENENENNENNEEENENENENN',)),
 ('xs074', (1, 3, 5, 7, 9, 12, 15, 19, 21, 24), ('NENENENENENNENNEEENENENNEE',)),
 ('xs075',
  (1, 3, 5, 7, 9, 12, 15, 19, 22, 25),
  ('NENENENENENNEENENNNEENEENE', 'NENENENENENNENNEEENENNEENE')),
 ('xs076', (1, 3, 5, 7, 9, 12, 15, 19, 23), ('NENENENENENNEENENNNEEENENN',)),
 ('xs077', (1, 3, 5, 7, 9, 12, 15, 19, 24), ('NENENENENENNEENENNNEEENNEE',)),
 ('xs078', (1, 3, 5, 7, 9, 12, 15, 20, 23, 25), ('NENENENENENNENNEEENNEENENE',)),
 ('xs079', (1, 3, 5, 7, 9, 12, 16, 18, 20, 23), ('NENENENENENNEENNENENEENENN',)),
 ('xs080', (1, 3, 5, 7, 9, 12, 16, 19, 22, 24), ('NENENENENENNEENNEENENNENEN',)),
 ('xs081', (1, 3, 5, 7, 9, 12, 16, 19, 23, 25), ('NENENENENENNEENNENNEEENENE',)),
 ('xs082', (1, 3, 5, 7, 9, 13, 15, 19, 21, 23, 25), ('NENENENENENNNENEEENENENENE',)),
 ('xs083', (1, 3, 5, 7, 9, 13, 16, 18, 21, 23, 25), ('NENENENENENNNEENENEENENENE',)),
 ('xs084', (1, 3, 5, 7, 9, 13, 16, 19, 21, 23), ('NENENENENENNNEENEENENENENN',)),
 ('xs085', (1, 3, 5, 7, 9, 13, 16, 19, 21, 24), ('NENENENENENNNEENEENENENNEE',)),
 ('xs086', (1, 3, 5, 7, 9, 13, 16, 19, 22, 25), ('NENENENENENNNEENEENENNEENE',)),
 ('xs087', (1, 3, 5, 7, 9, 13, 16, 20, 23, 25), ('NENENENENENNNEENEENNEENENE',)),
 ('xs088', (1, 3, 5, 7, 9, 13, 17, 19, 21, 24), ('NENENENENENNNEEENENENENNEN',)),
 ('xs089', (1, 3, 5, 7, 9, 13, 17, 19, 22), ('NENENENENENNNEEENENENNEENN',)),
 ('xs090', (1, 3, 5, 7, 9, 13, 17, 19, 22, 24), ('NENENENENENNNEEENENENNENEE',)),
 ('xs091', (1, 3, 5, 7, 9, 13, 17, 20, 23), ('NENENENENENNNEEENENNEENENN',)),
 ('xs092', (1, 3, 5, 7, 9, 13, 18, 20, 23, 25), ('NENENENENENNNEEENNENEENENE',)),
 ('xs093', (1, 3, 5, 7, 9, 13, 18, 21, 23), ('NENENENENENNNEEENNEENENENN',)),
 ('xs094', (1, 3, 5, 7, 10, 12, 15, 18, 20, 23), ('NENENENENNENEENENNENEENENN',)),
 ('xs095', (1, 3, 5, 7, 10, 12, 15, 19, 23, 25), ('NENENENENNENEENENNNEEENENE',)),
 ('xs096', (1, 3, 5, 7, 10, 13, 15, 17, 20, 23), ('NENENENENNEENENENENNENNEEE',)),
 ('xs097', (1, 3, 5, 7, 10, 13, 15, 18, 20, 22, 24), ('NENENENENNEENENENNENENENEE',)),
 ('xs098', (1, 3, 5, 7, 10, 13, 15, 18, 23), ('NENENENENNEENENENNEENNNEEE',)),
 ('xs099', (1, 3, 5, 7, 10, 13, 15, 19, 22, 25), ('NENENENENNEENENENNNEENEENE',)),
 ('xs100', (1, 3, 5, 7, 10, 13, 15, 19, 24), ('NENENENENNEENENENNNEEENNEE',)),
 ('xs101', (1, 3, 5, 7, 10, 13, 16, 18, 20, 23), ('NENENENENNEENENNENENEENENN',)),
 ('xs102', (1, 3, 5, 7, 10, 13, 16, 19, 22, 24), ('NENENENENNEENENNEENENNENEN',)),
 ('xs103', (1, 3, 5, 7, 11, 15, 17, 20, 23), ('NENENENENNNEEENENENNEENENN',)),
 ('xs104', (1, 3, 5, 7, 11, 15, 18, 20, 23, 25), ('NENENENENNNEEENENNENEENENE',)),
 ('xs105', (1, 3, 5, 7, 11, 15, 18, 21, 23), ('NENENENENNNEEENENNEENENENN',)),
 ('xs106', (1, 3, 5, 8, 10, 12, 15, 17, 20, 23), ('NENENENNENENEENENENNEENENN',)),
 ('xs107', (1, 3, 5, 8, 10, 12, 15, 18, 20, 23, 25), ('NENENENNENENEENENNENEENENE',)),
 ('xs108', (1, 3, 5, 8, 10, 12, 15, 18, 21, 23), ('NENENENNENENEENENNEENENENN',)),
 ('xs109', (1, 3, 5, 8, 10, 13, 15, 17, 19, 22, 24), ('NENENENNENEENENENENENNENEN',)),
 ('xs110', (1, 3, 5, 8, 10, 13, 15, 17, 19, 23), ('NENENENNENEENENENENENNNEEE',)),
 ('xs111', (1, 3, 5, 8, 10, 13, 15, 17, 20, 22, 24), ('NENENENNENEENENENENNENENEE',)),
 ('xs112', (1, 3, 5, 8, 10, 13, 15, 18, 20, 22, 25), ('NENENENNENEENENENNENENEENE',)),
 ('xs113', (1, 3, 5, 8, 10, 13, 15, 18, 20, 23), ('NENENENNENEENENENNENEENENN',)),
 ('xs114', (1, 3, 5, 8, 10, 13, 15, 18, 20, 24), ('NENENENNENEENENENNENEENNEE',)),
 ('xs115', (1, 3, 5, 8, 10, 13, 15, 18, 22, 24), ('NENENENNENEENENENNEENNENEE',)),
 ('xs116', (1, 3, 5, 8, 10, 13, 15, 19, 23, 25), ('NENENENNENEENENENNNEEENENE',)),
 ('xs117', (1, 3, 5, 8, 10, 13, 16, 18, 20, 23, 25), ('NENENENNENEENENNENENEENENE',)),
 ('xs118', (1, 3, 5, 8, 10, 13, 16, 18, 21, 23), ('NENENENNENEENENNENEENENENN',)),
 ('xs119', (1, 3, 5, 8, 10, 13, 16, 19, 21, 24), ('NENENENNENEENENNEENENENNEN',)),
 ('xs120', (1, 3, 5, 8, 10, 13, 16, 19, 22), ('NENENENNENEENENNEENENNEENN',)),
 ('xs121', (1, 3, 5, 8, 10, 13, 16, 19, 22, 24), ('NENENENNENEENENNEENENNENEE',)),
 ('xs122', (1, 3, 5, 8, 10, 13, 16, 20, 23), ('NENENENNENEENENNEENNEENENN',)),
 ('xs123', (1, 3, 5, 8, 11, 13, 15, 17, 20, 23), ('NENENENNEENENENENENNENNEEE',)),
 ('xs124', (1, 3, 5, 8, 11, 13, 15, 18, 20, 22, 24), ('NENENENNEENENENENNENENENEE',)),
 ('xs125', (1, 3, 5, 8, 11, 13, 15, 18, 23), ('NENENENNEENENENENNEENNNEEE',)),
 ('xs126', (1, 3, 5, 8, 11, 13, 15, 19, 22, 25), ('NENENENNEENENENENNNEENEENE',)),
 ('xs127', (1, 3, 5, 8, 11, 13, 15, 19, 24), ('NENENENNEENENENENNNEEENNEE',)),
 ('xs128', (1, 3, 5, 8, 11, 13, 16, 18, 20, 23), ('NENENENNEENENENNENENEENENN',)),
 ('xs129', (1, 3, 5, 8, 11, 13, 16, 19, 22, 24), ('NENENENNEENENENNEENENNENEN',)),
 ('xs130', (1, 3, 5, 8, 11, 13, 16, 19, 23, 25), ('NENENENNEENENENNENNEEENENE',)),
 ('xs131', (1, 3, 5, 8, 11, 14, 16, 18, 20, 23, 25), ('NENENENNEENENNENENENEENENE',)),
 ('xs132', (1, 3, 5, 8, 11, 14, 16, 18, 21, 23), ('NENENENNEENENNENENEENENENN',)),
 ('xs133', (1, 3, 5, 8, 11, 14, 16, 20, 23), ('NENENENNEENENNENEENNEENENN',)),
 ('xs134', (1, 3, 5, 8, 11, 14, 18, 20, 23), ('NENENENNEENENNEENNENEENENN',)),
 ('xs135', (1, 3, 5, 8, 11, 14, 19, 23, 25), ('NENENENNEENENNEENNNEEENENE',)),
 ('xs136', (1, 3, 5, 8, 11, 15, 17, 19, 21, 23), ('NENENENNENNEEENENENENENENN',)),
 ('xs137', (1, 3, 5, 8, 11, 15, 17, 20, 23, 25), ('NENENENNENNEEENENENNEENENE',)),
 ('xs138',
  (1, 3, 5, 8, 11, 15, 18, 21, 23, 25),
  ('NENENENNEENENNNEENEENENENE', 'NENENENNENNEEENENNEENENENE')),
 ('xs139', (1, 3, 5, 8, 11, 15, 19, 21, 23), ('NENENENNEENENNNEEENENENENN',)),
 ('xs140', (1, 3, 5, 8, 11, 15, 20, 23, 25), ('NENENENNEENENNNEEENNEENENE',)),
 ('xs141', (1, 3, 5, 8, 12, 15, 18, 20, 23), ('NENENENNEENNEENENNENEENENN',)),
 ('xs142', (1, 3, 5, 8, 12, 15, 19, 23, 25), ('NENENENNEENNEENENNNEEENENE',)),
 ('xs143', (1, 3, 5, 9, 11, 15, 17, 19, 21, 23, 25), ('NENENENNNENEEENENENENENENE',)),
 ('xs144', (1, 3, 5, 9, 12, 15, 17, 19, 21, 23), ('NENENENNNEENEENENENENENENN',)),
 ('xs145', (1, 3, 5, 9, 12, 15, 17, 20, 23, 25), ('NENENENNNEENEENENENNEENENE',)),
 ('xs146', (1, 3, 5, 9, 12, 15, 18, 21, 23, 25), ('NENENENNNEENEENENNEENENENE',)),
 ('xs147', (1, 3, 5, 9, 13, 15, 17, 19, 21, 24), ('NENENENNNEEENENENENENENNEN',)),
 ('xs148', (1, 3, 5, 9, 13, 15, 17, 19, 22), ('NENENENNNEEENENENENENNEENN',)),
 ('xs149', (1, 3, 5, 9, 13, 15, 17, 19, 22, 24), ('NENENENNNEEENENENENENNENEE',)),
 ('xs150', (1, 3, 5, 9, 13, 15, 17, 20, 22, 25), ('NENENENNNEEENENENENNENEENE',)),
 ('xs151', (1, 3, 5, 9, 13, 15, 17, 20, 23), ('NENENENNNEEENENENENNEENENN',)),
 ('xs152', (1, 3, 5, 9, 13, 15, 17, 20, 24), ('NENENENNNEEENENENENNEENNEE',)),
 ('xs153', (1, 3, 5, 9, 13, 15, 18, 20, 23, 25), ('NENENENNNEEENENENNENEENENE',)),
 ('xs154', (1, 3, 5, 9, 13, 15, 18, 21, 23), ('NENENENNNEEENENENNEENENENN',)),
 ('xs155', (1, 3, 5, 9, 13, 15, 18, 21, 24), ('NENENENNNEEENENENNEENENNEE',)),
 ('xs156', (1, 3, 5, 9, 13, 15, 18, 22, 25), ('NENENENNNEEENENENNEENNEENE',)),
 ('xs157', (1, 3, 5, 9, 13, 16, 18, 21, 23, 25), ('NENENENNNEEENENNENEENENENE',)),
 ('xs158', (1, 3, 5, 9, 13, 16, 19, 21, 23), ('NENENENNNEEENENNEENENENENN',)),
 ('xs159', (1, 3, 5, 9, 13, 16, 19, 21, 24), ('NENENENNNEEENENNEENENENNEE',)),
 ('xs160', (1, 3, 5, 9, 13, 16, 19, 22, 25), ('NENENENNNEEENENNEENENNEENE',)),
 ('xs161', (1, 3, 5, 9, 13, 16, 20, 23, 25), ('NENENENNNEEENENNEENNEENENE',)),
 ('xs162', (1, 3, 6, 8, 10, 12, 15, 17, 19, 21, 23), ('NENENNENENENEENENENENENENN',)),
 ('xs163', (1, 3, 6, 8, 10, 12, 15, 17, 20, 23, 25), ('NENENNENENENEENENENNEENENE',)),
 ('xs164', (1, 3, 6, 8, 10, 12, 15, 18, 21, 23, 25), ('NENENNENENENEENENNEENENENE',)),
 ('xs165', (1, 3, 6, 8, 10, 13, 15, 17, 19, 21, 24), ('NENENNENENEENENENENENENNEN',)),
 ('xs166', (1, 3, 6, 8, 10, 13, 15, 17, 19, 22), ('NENENNENENEENENENENENNEENN',)),
 ('xs167', (1, 3, 6, 8, 10, 13, 15, 17, 19, 22, 24), ('NENENNENENEENENENENENNENEE',)),
 ('xs168', (1, 3, 6, 8, 10, 13, 15, 17, 20, 22, 25), ('NENENNENENEENENENENNENEENE',)),
 ('xs169', (1, 3, 6, 8, 10, 13, 15, 17, 20, 23), ('NENENNENENEENENENENNEENENN',)),
 ('xs170', (1, 3, 6, 8, 10, 13, 15, 17, 20, 24), ('NENENNENENEENENENENNEENNEE',)),
 ('xs171', (1, 3, 6, 8, 10, 13, 15, 18, 20, 23, 25), ('NENENNENENEENENENNENEENENE',)),
 ('xs172', (1, 3, 6, 8, 10, 13, 15, 18, 21, 23), ('NENENNENENEENENENNEENENENN',)),
 ('xs173', (1, 3, 6, 8, 10, 13, 15, 18, 21, 24), ('NENENNENENEENENENNEENENNEE',)),
 ('xs174', (1, 3, 6, 8, 10, 13, 15, 18, 22, 25), ('NENENNENENEENENENNEENNEENE',)),
 ('xs175', (1, 3, 6, 8, 10, 13, 16, 18, 21, 23, 25), ('NENENNENENEENENNENEENENENE',)),
 ('xs176', (1, 3, 6, 8, 10, 13, 16, 19, 21, 23), ('NENENNENENEENENNEENENENENN',)),
 ('xs177', (1, 3, 6, 8, 10, 13, 16, 19, 21, 24), ('NENENNENENEENENNEENENENNEE',)),
 ('xs178', (1, 3, 6, 8, 10, 13, 16, 19, 22, 25), ('NENENNENENEENENNEENENNEENE',)),
 ('xs179', (1, 3, 6, 8, 10, 13, 16, 20, 23, 25), ('NENENNENENEENENNEENNEENENE',)),
 ('xs180', (1, 3, 6, 8, 11, 13, 15, 17, 19, 22, 24), ('NENENNENEENENENENENENNENEN',)),
 ('xs181', (1, 3, 6, 8, 11, 13, 15, 17, 19, 23), ('NENENNENEENENENENENENNNEEE',)),
 ('xs182', (1, 3, 6, 8, 11, 13, 15, 17, 20, 22, 24), ('NENENNENEENENENENENNENENEE',)),
 ('xs183', (1, 3, 6, 8, 11, 13, 15, 18, 20, 22, 25), ('NENENNENEENENENENNENENEENE',)),
 ('xs184', (1, 3, 6, 8, 11, 13, 15, 18, 20, 23), ('NENENNENEENENENENNENEENENN',)),
 ('xs185', (1, 3, 6, 8, 11, 13, 15, 18, 20, 24), ('NENENNENEENENENENNENEENNEE',)),
 ('xs186', (1, 3, 6, 8, 11, 13, 15, 18, 22, 24), ('NENENNENEENENENENNEENNENEE',)),
 ('xs187', (1, 3, 6, 8, 11, 13, 15, 19, 23, 25), ('NENENNENEENENENENNNEEENENE',)),
 ('xs188', (1, 3, 6, 8, 11, 13, 16, 18, 20, 23, 25), ('NENENNENEENENENNENENEENENE',)),
 ('xs189', (1, 3, 6, 8, 11, 13, 16, 18, 21, 23), ('NENENNENEENENENNENEENENENN',)),
 ('xs190', (1, 3, 6, 8, 11, 13, 16, 19, 21, 24), ('NENENNENEENENENNEENENENNEN',)),
 ('xs191', (1, 3, 6, 8, 11, 13, 16, 19, 22), ('NENENNENEENENENNEENENNEENN',)),
 ('xs192', (1, 3, 6, 8, 11, 13, 16, 19, 22, 24), ('NENENNENEENENENNEENENNENEE',)),
 ('xs193', (1, 3, 6, 8, 11, 13, 16, 20, 23), ('NENENNENEENENENNEENNEENENN',)),
 ('xs194', (1, 3, 6, 8, 11, 14, 16, 18, 21, 23, 25), ('NENENNENEENENNENENEENENENE',)),
 ('xs195', (1, 3, 6, 8, 11, 14, 16, 19, 21, 23), ('NENENNENEENENNENEENENENENN',)),
 ('xs196', (1, 3, 6, 8, 11, 14, 16, 20, 23, 25), ('NENENNENEENENNENEENNEENENE',)),
 ('xs197', (1, 3, 6, 8, 11, 14, 17, 20, 23), ('NENENNENEENENNEENENNEENENN',)),
 ('xs198', (1, 3, 6, 8, 11, 14, 18, 20, 23, 25), ('NENENNENEENENNEENNENEENENE',)),
 ('xs199', (1, 3, 6, 8, 11, 14, 18, 21, 23), ('NENENNENEENENNEENNEENENENN',)),
 ('xs200', (1, 3, 6, 8, 11, 15, 17, 19, 21, 23, 25), ('NENENNENENNEEENENENENENENE',)),
 ('xs201', (1, 3, 6, 8, 11, 15, 19, 21, 23, 25), ('NENENNENEENENNNEEENENENENE',)),
 ('xs202', (1, 3, 6, 8, 12, 15, 17, 20, 23), ('NENENNENEENNEENENENNEENENN',)),
 ('xs203', (1, 3, 6, 8, 12, 15, 18, 20, 23, 25), ('NENENNENEENNEENENNENEENENE',)),
 ('xs204', (1, 3, 6, 8, 12, 15, 18, 21, 23), ('NENENNENEENNEENENNEENENENN',)),
 ('xs205', (1, 3, 6, 9, 11, 13, 15, 17, 19, 21), ('NENENNEENENENENENENENENNNN',)),
 ('xs206', (1, 3, 6, 9, 11, 13, 15, 17, 19, 22, 25), ('NENENNEENENENENENENENNENNE',)),
 ('xs207', (1, 3, 6, 9, 11, 13, 15, 17, 19, 23), ('NENENNEENENENENENENENNNEEN',)),
 ('xs208', (1, 3, 6, 9, 11, 13, 15, 17, 20, 22, 24), ('NENENNEENENENENENENNENENEN',)),
 ('xs209', (1, 3, 6, 9, 11, 13, 15, 17, 20, 23), ('NENENNEENENENENENENNENNEEE',)),
 ('xs210', (1, 3, 6, 9, 11, 13, 15, 18, 20, 22), ('NENENNEENENENENENNENENEENN',)),
 ('xs211', (1, 3, 6, 9, 11, 13, 15, 18, 20, 22, 24), ('NENENNEENENENENENNENENENEE',)),
 ('xs212', (1, 3, 6, 9, 11, 13, 15, 18, 20, 24), ('NENENNEENENENENENNENEENNEN',)),
 ('xs213', (1, 3, 6, 9, 11, 13, 15, 18, 22, 24), ('NENENNEENENENENENNEENNENEN',)),
 ('xs214', (1, 3, 6, 9, 11, 13, 15, 18, 23), ('NENENNEENENENENENNEENNNEEE',)),
 ('xs215', (1, 3, 6, 9, 11, 13, 15, 19, 22, 25), ('NENENNEENENENENENNNEENEENE',)),
 ('xs216', (1, 3, 6, 9, 11, 13, 15, 19, 23), ('NENENNEENENENENENNNEEENENN',)),
 ('xs217', (1, 3, 6, 9, 11, 13, 15, 19, 24), ('NENENNEENENENENENNNEEENNEE',)),
 ('xs218', (1, 3, 6, 9, 11, 13, 16, 18, 20, 22, 25), ('NENENNEENENENENNENENENEENE',)),
 ('xs219', (1, 3, 6, 9, 11, 13, 16, 18, 20, 23), ('NENENNEENENENENNENENEENENN',)),
 ('xs220', (1, 3, 6, 9, 11, 13, 16, 18, 20, 24), ('NENENNEENENENENNENENEENNEE',)),
 ('xs221', (1, 3, 6, 9, 11, 13, 16, 18, 22), ('NENENNEENENENENNENEENNEENN',)),
 ('xs222', (1, 3, 6, 9, 11, 13, 16, 18, 22, 24), ('NENENNEENENENENNENEENNENEE',)),
 ('xs223', (1, 3, 6, 9, 11, 13, 16, 19, 21, 25), ('NENENNEENENENENNEENENENNNE',)),
 ('xs224', (1, 3, 6, 9, 11, 13, 16, 19, 22, 24), ('NENENNEENENENENNEENENNENEN',)),
 ('xs225', (1, 3, 6, 9, 11, 13, 16, 19, 23), ('NENENNEENENENENNEENENNNEEE',)),
 ('xs226', (1, 3, 6, 9, 11, 13, 16, 19, 23, 25), ('NENENNEENENENENNENNEEENENE',)),
 ('xs227', (1, 3, 6, 9, 11, 13, 16, 20, 22), ('NENENNEENENENENNEENNENEENN',)),
 ('xs228', (1, 3, 6, 9, 11, 13, 16, 20, 22, 24), ('NENENNEENENENENNEENNENENEE',)),
 ('xs229', (1, 3, 6, 9, 11, 13, 17, 20, 23, 25), ('NENENNEENENENENNNEENEENENE',)),
 ('xs230', (1, 3, 6, 9, 11, 13, 17, 21, 23), ('NENENNEENENENENNNEEENENENN',)),
 ('xs231', (1, 3, 6, 9, 11, 14, 16, 18, 20, 23, 25), ('NENENNEENENENNENENENEENENE',)),
 ('xs232', (1, 3, 6, 9, 11, 14, 16, 18, 21, 23), ('NENENNEENENENNENENEENENENN',)),
 ('xs233', (1, 3, 6, 9, 11, 14, 16, 18, 21, 24), ('NENENNEENENENNENENEENENNEE',)),
 ('xs234', (1, 3, 6, 9, 11, 14, 16, 18, 22, 25), ('NENENNEENENENNENENEENNEENE',)),
 ('xs235', (1, 3, 6, 9, 11, 14, 16, 19, 21, 24), ('NENENNEENENENNENEENENENNEN',)),
 ('xs236', (1, 3, 6, 9, 11, 14, 16, 19, 22), ('NENENNEENENENNENEENENNEENN',)),
 ('xs237', (1, 3, 6, 9, 11, 14, 16, 19, 22, 24), ('NENENNEENENENNENEENENNENEE',)),
 ('xs238', (1, 3, 6, 9, 11, 14, 16, 20, 22, 25), ('NENENNEENENENNENEENNENEENE',)),
 ('xs239', (1, 3, 6, 9, 11, 14, 16, 20, 23), ('NENENNEENENENNENEENNEENENN',)),
 ('xs240', (1, 3, 6, 9, 11, 14, 16, 20, 24), ('NENENNEENENENNENEENNEENNEE',)),
 ('xs241', (1, 3, 6, 9, 11, 14, 17, 19, 21, 25), ('NENENNEENENENNEENENENENNNE',)),
 ('xs242', (1, 3, 6, 9, 11, 14, 17, 19, 22, 24), ('NENENNEENENENNEENENENNENEN',)),
 ('xs243', (1, 3, 6, 9, 11, 14, 17, 19, 23), ('NENENNEENENENNEENENENNNEEE',)),
 ('xs244', (1, 3, 6, 9, 11, 14, 17, 20, 22), ('NENENNEENENENNEENENNENEENN',)),
 ('xs245', (1, 3, 6, 9, 11, 14, 17, 20, 22, 24), ('NENENNEENENENNEENENNENENEE',)),
 ('xs246', (1, 3, 6, 9, 11, 14, 17, 20, 24), ('NENENNEENENENNEENENNEENNEN',)),
 ('xs247', (1, 3, 6, 9, 11, 14, 17, 21, 23, 25), ('NENENNEENENENNENNEEENENENE',)),
 ('xs248', (1, 3, 6, 9, 11, 14, 18, 20, 22, 25), ('NENENNEENENENNEENNENENEENE',)),
 ('xs249', (1, 3, 6, 9, 11, 14, 18, 20, 23), ('NENENNEENENENNEENNENEENENN',)),
 ('xs250', (1, 3, 6, 9, 11, 14, 18, 20, 24), ('NENENNEENENENNEENNENEENNEE',)),
 ('xs251', (1, 3, 6, 9, 11, 14, 18, 22), ('NENENNEENENENNEENNEENNEENN',)),
 ('xs252', (1, 3, 6, 9, 11, 14, 18, 22, 24), ('NENENNEENENENNEENNEENNENEE',)),
 ('xs253', (1, 3, 6, 9, 11, 14, 19, 23, 25), ('NENENNEENENENNEENNNEEENENE',)),
 ('xs254', (1, 3, 6, 9, 11, 15, 18, 21, 23, 25), ('NENENNEENENENNNEENEENENENE',)),
 ('xs255', (1, 3, 6, 9, 11, 15, 19, 21, 23), ('NENENNEENENENNNEEENENENENN',)),
 ('xs256', (1, 3, 6, 9, 11, 15, 19, 21, 24), ('NENENNEENENENNNEEENENENNEE',)),
 ('xs257', (1, 3, 6, 9, 11, 15, 19, 22, 25), ('NENENNEENENENNNEEENENNEENE',)),
 ('xs258', (1, 3, 6, 9, 11, 15, 20, 23, 25), ('NENENNEENENENNNEEENNEENENE',)),
 ('xs259', (1, 3, 6, 9, 12, 14, 16, 18, 21, 23, 25), ('NENENNEENENNENENENEENENENE',)),
 ('xs260', (1, 3, 6, 9, 12, 14, 16, 19, 21, 23), ('NENENNEENENNENENEENENENENN',)),
 ('xs261', (1, 3, 6, 9, 12, 14, 16, 19, 21, 24), ('NENENNEENENNENENEENENENNEE',)),
 ('xs262', (1, 3, 6, 9, 12, 14, 16, 19, 22, 25), ('NENENNEENENNENENEENENNEENE',)),
 ('xs263', (1, 3, 6, 9, 12, 14, 16, 20, 23, 25), ('NENENNEENENNENENEENNEENENE',)),
 ('xs264', (1, 3, 6, 9, 12, 14, 17, 19, 21, 24), ('NENENNEENENNENEENENENENNEN',)),
 ('xs265', (1, 3, 6, 9, 12, 14, 17, 19, 22), ('NENENNEENENNENEENENENNEENN',)),
 ('xs266', (1, 3, 6, 9, 12, 14, 17, 19, 22, 24), ('NENENNEENENNENEENENENNENEE',)),
 ('xs267', (1, 3, 6, 9, 12, 14, 17, 20, 23), ('NENENNEENENNENEENENNEENENN',)),
 ('xs268', (1, 3, 6, 9, 12, 14, 18, 20, 23, 25), ('NENENNEENENNENEENNENEENENE',)),
 ('xs269', (1, 3, 6, 9, 12, 14, 18, 21, 23), ('NENENNEENENNENEENNEENENENN',)),
 ('xs270', (1, 3, 6, 9, 12, 15, 17, 19, 21, 23, 25), ('NENENNENNEENEENENENENENENE',)),
 ('xs271', (1, 3, 6, 9, 12, 15, 17, 19, 22, 24), ('NENENNEENENNEENENENENNENEN',)),
 ('xs272', (1, 3, 6, 9, 12, 15, 17, 19, 23), ('NENENNEENENNEENENENENNNEEE',)),
 ('xs273', (1, 3, 6, 9, 12, 15, 17, 20, 22), ('NENENNEENENNEENENENNENEENN',)),
 ('xs274', (1, 3, 6, 9, 12, 15, 17, 20, 22, 24), ('NENENNEENENNEENENENNENENEE',)),
 ('xs275', (1, 3, 6, 9, 12, 15, 17, 20, 24), ('NENENNEENENNEENENENNEENNEN',)),
 ('xs276', (1, 3, 6, 9, 12, 15, 18, 20, 22, 25), ('NENENNEENENNEENENNENENEENE',)),
 ('xs277', (1, 3, 6, 9, 12, 15, 18, 20, 23), ('NENENNEENENNEENENNENEENENN',)),
 ('xs278', (1, 3, 6, 9, 12, 15, 18, 20, 24), ('NENENNEENENNEENENNENEENNEE',)),
 ('xs279', (1, 3, 6, 9, 12, 15, 18, 21, 24), ('NENENNEENENNEENENNEENENNEN',)),
 ('xs280', (1, 3, 6, 9, 12, 15, 18, 22), ('NENENNEENENNEENENNEENNEENN',)),
 ('xs281', (1, 3, 6, 9, 12, 15, 18, 22, 24), ('NENENNEENENNEENENNEENNENEE',)),
 ('xs282', (1, 3, 6, 9, 12, 15, 19, 21, 23, 25), ('NENENNEENENNENNEEENENENENE',)),
 ('xs283', (1, 3, 6, 9, 12, 15, 19, 23, 25), ('NENENNEENENNEENENNNEEENENE',)),
 ('xs284', (1, 3, 6, 9, 12, 16, 18, 20, 23, 25), ('NENENNEENENNEENNENENEENENE',)),
 ('xs285', (1, 3, 6, 9, 12, 16, 18, 21, 23), ('NENENNEENENNEENNENEENENENN',)),
 ('xs286', (1, 3, 6, 9, 12, 16, 19, 21, 24), ('NENENNEENENNEENNEENENENNEN',)),
 ('xs287', (1, 3, 6, 9, 12, 16, 19, 22), ('NENENNEENENNEENNEENENNEENN',)),
 ('xs288', (1, 3, 6, 9, 12, 16, 19, 22, 24), ('NENENNEENENNEENNEENENNENEE',)),
 ('xs289', (1, 3, 6, 9, 12, 16, 20, 23), ('NENENNEENENNEENNEENNEENENN',)),
 ('xs290', (1, 3, 6, 9, 13, 15, 17, 19, 21, 23), ('NENENNENNEEENENENENENENENN',)),
 ('xs291', (1, 3, 6, 9, 13, 15, 17, 19, 21, 24), ('NENENNENNEEENENENENENENNEE',)),
 ('xs292', (1, 3, 6, 9, 13, 15, 17, 19, 22, 25), ('NENENNENNEEENENENENENNEENE',)),
 ('xs293', (1, 3, 6, 9, 13, 15, 17, 20, 23, 25), ('NENENNENNEEENENENENNEENENE',)),
 ('xs294', (1, 3, 6, 9, 13, 15, 18, 21, 23, 25), ('NENENNENNEEENENENNEENENENE',)),
 ('xs295',
  (1, 3, 6, 9, 13, 16, 19, 21, 23, 25),
  ('NENENNEENENNNEENEENENENENE', 'NENENNENNEEENENNEENENENENE')),
 ('xs296', (1, 3, 6, 9, 13, 17, 19, 21, 23), ('NENENNEENENNNEEENENENENENN',)),
 ('xs297', (1, 3, 6, 9, 13, 17, 19, 21, 24), ('NENENNEENENNNEEENENENENNEE',)),
 ('xs298', (1, 3, 6, 9, 13, 17, 19, 22, 25), ('NENENNEENENNNEEENENENNEENE',)),
 ('xs299', (1, 3, 6, 9, 13, 17, 20, 23, 25), ('NENENNEENENNNEEENENNEENENE',)),
 ('xs300', (1, 3, 6, 9, 13, 18, 21, 23, 25), ('NENENNEENENNNEEENNEENENENE',)),
 ('xs301', (1, 3, 6, 10, 12, 15, 17, 20, 23), ('NENENNEENNENEENENENNEENENN',)),
 ('xs302', (1, 3, 6, 10, 12, 15, 18, 20, 23, 25), ('NENENNEENNENEENENNENEENENE',)),
 ('xs303', (1, 3, 6, 10, 12, 15, 18, 21, 23), ('NENENNEENNENEENENNEENENENN',)),
 ('xs304', (1, 3, 6, 10, 13, 15, 17, 19, 22, 24), ('NENENNEENNEENENENENENNENEN',)),
 ('xs305', (1, 3, 6, 10, 13, 15, 17, 19, 23), ('NENENNEENNEENENENENENNNEEE',)),
 ('xs306', (1, 3, 6, 10, 13, 15, 17, 20, 22, 24), ('NENENNEENNEENENENENNENENEE',)),
 ('xs307', (1, 3, 6, 10, 13, 15, 18, 20, 22, 25), ('NENENNEENNEENENENNENENEENE',)),
 ('xs308', (1, 3, 6, 10, 13, 15, 18, 20, 23), ('NENENNEENNEENENENNENEENENN',)),
 ('xs309', (1, 3, 6, 10, 13, 15, 18, 20, 24), ('NENENNEENNEENENENNENEENNEE',)),
 ('xs310', (1, 3, 6, 10, 13, 15, 18, 22, 24), ('NENENNEENNEENENENNEENNENEE',)),
 ('xs311', (1, 3, 6, 10, 13, 15, 19, 23, 25), ('NENENNEENNEENENENNNEEENENE',)),
 ('xs312', (1, 3, 6, 10, 13, 16, 18, 20, 23, 25), ('NENENNEENNEENENNENENEENENE',)),
 ('xs313', (1, 3, 6, 10, 13, 16, 18, 21, 23), ('NENENNEENNEENENNENEENENENN',)),
 ('xs314', (1, 3, 6, 10, 13, 16, 19, 21, 24), ('NENENNEENNEENENNEENENENNEN',)),
 ('xs315', (1, 3, 6, 10, 13, 16, 19, 22), ('NENENNEENNEENENNEENENNEENN',)),
 ('xs316', (1, 3, 6, 10, 13, 16, 19, 22, 24), ('NENENNEENNEENENNEENENNENEE',)),
 ('xs317', (1, 3, 6, 10, 13, 16, 20, 23), ('NENENNEENNEENENNEENNEENENN',)),
 ('xs318', (1, 3, 6, 11, 15, 17, 19, 21, 23), ('NENENNEENNNEEENENENENENENN',)),
 ('xs319', (1, 3, 6, 11, 15, 17, 20, 23, 25), ('NENENNEENNNEEENENENNEENENE',)),
 ('xs320', (1, 3, 6, 11, 15, 18, 21, 23, 25), ('NENENNEENNNEEENENNEENENENE',)))

ROUND210_SOURCE_FIBERS = (('ws001', (1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 23), ('NENENENENENENENENENENNNENN',)),
 ('ws002', (1, 3, 5, 7, 9, 11, 13, 15, 18, 20, 23), ('NENENENENENENENENNENENNEEN',)),
 ('ws003', (1, 3, 5, 7, 9, 11, 13, 15, 19, 22, 24), ('NENENENENENENENENNNEENENEN',)),
 ('ws004', (1, 3, 5, 7, 9, 11, 13, 15, 19, 23), ('NENENENENENENENENNNEENNEEE',)),
 ('ws005', (1, 3, 5, 7, 9, 11, 13, 16, 18, 20, 23), ('NENENENENENENENNENENENNEEE',)),
 ('ws006',
  (1, 3, 5, 7, 9, 11, 13, 16, 19, 22),
  ('NENENENENENENENNEENENNENNN', 'NENENENENENENENNENNEENEENN')),
 ('ws007', (1, 3, 5, 7, 9, 11, 13, 16, 19, 22, 24), ('NENENENENENENENNENNEENENEE',)),
 ('ws008', (1, 3, 5, 7, 9, 11, 13, 16, 19, 23, 25), ('NENENENENENENENNEENENNNENE',)),
 ('ws009', (1, 3, 5, 7, 9, 11, 13, 17, 19, 23), ('NENENENENENENENNNENEEENENN',)),
 ('ws010', (1, 3, 5, 7, 9, 11, 14, 16, 18, 20, 22), ('NENENENENENENNENENENENEENN',)),
 ('ws011', (1, 3, 5, 7, 9, 11, 14, 16, 18, 20, 22, 24), ('NENENENENENENNENENENENENEE',)),
 ('ws012', (1, 3, 5, 7, 9, 11, 14, 16, 18, 23), ('NENENENENENENNENENEENNNEEE',)),
 ('ws013', (1, 3, 5, 7, 9, 11, 14, 16, 19, 21), ('NENENENENENENNENEENENENNNN',)),
 ('ws014',
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 22, 25),
  ('NENENENENENENNENEENENNENNE', 'NENENENENENENNENENNEENEENE')),
 ('ws015',
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 23),
  ('NENENENENENENNENEENENNNEEN', 'NENENENENENENNENENNEEENENN')),
 ('ws016', (1, 3, 5, 7, 9, 11, 14, 16, 19, 24), ('NENENENENENENNENENNEEENNEE',)),
 ('ws017', (1, 3, 5, 7, 9, 11, 14, 16, 20, 23), ('NENENENENENENNENEENNENNEEE',)),
 ('ws018', (1, 3, 5, 7, 9, 11, 14, 17, 19, 22), ('NENENENENENENNEENENENNENNN',)),
 ('ws019',
  (1, 3, 5, 7, 9, 11, 14, 17, 19, 23, 25),
  ('NENENENENENENNEENENENNNENE', 'NENENENENENENNENNENEEENENE')),
 ('ws020',
  (1, 3, 5, 7, 9, 11, 14, 17, 20, 23),
  ('NENENENENENENNEENENNENNEEN', 'NENENENENENENNENNEENEENENN')),
 ('ws021', (1, 3, 5, 7, 9, 11, 14, 18, 20, 23), ('NENENENENENENNEENNENENNEEE',)),
 ('ws022', (1, 3, 5, 7, 9, 11, 14, 19, 22), ('NENENENENENENNEENNNEENEENN',)),
 ('ws023', (1, 3, 5, 7, 9, 11, 14, 19, 22, 24), ('NENENENENENENNEENNNEENENEE',)),
 ('ws024', (1, 3, 5, 7, 9, 11, 15, 17, 20, 23, 25), ('NENENENENENENNNENEENEENENE',)),
 ('ws025', (1, 3, 5, 7, 9, 11, 15, 17, 21, 23), ('NENENENENENENNNENEEENENENN',)),
 ('ws026', (1, 3, 5, 7, 9, 11, 15, 18, 20, 22, 25), ('NENENENENENENNNEENENENEENE',)),
 ('ws027', (1, 3, 5, 7, 9, 11, 15, 18, 20, 23), ('NENENENENENENNNEENENEENENN',)),
 ('ws028', (1, 3, 5, 7, 9, 11, 15, 18, 20, 24), ('NENENENENENENNNEENENEENNEE',)),
 ('ws029', (1, 3, 5, 7, 9, 11, 15, 18, 22), ('NENENENENENENNNEENEENNEENN',)),
 ('ws030', (1, 3, 5, 7, 9, 11, 15, 18, 22, 24), ('NENENENENENENNNEENEENNENEE',)),
 ('ws031', (1, 3, 5, 7, 9, 11, 15, 19, 21, 25), ('NENENENENENENNNEEENENENNNE',)),
 ('ws032', (1, 3, 5, 7, 9, 11, 15, 19, 22, 24), ('NENENENENENENNNEEENENNENEN',)),
 ('ws033', (1, 3, 5, 7, 9, 11, 15, 19, 23), ('NENENENENENENNNEEENENNNEEE',)),
 ('ws034', (1, 3, 5, 7, 9, 11, 15, 19, 23, 25), ('NENENENENENENNNEENNEEENENE',)),
 ('ws035', (1, 3, 5, 7, 9, 11, 15, 20, 22), ('NENENENENENENNNEEENNENEENN',)),
 ('ws036', (1, 3, 5, 7, 9, 11, 15, 20, 22, 24), ('NENENENENENENNNEEENNENENEE',)),
 ('ws037', (1, 3, 5, 7, 9, 12, 14, 16, 18, 20, 23), ('NENENENENENNENENENENEENENN',)),
 ('ws038', (1, 3, 5, 7, 9, 12, 14, 16, 19, 22, 24), ('NENENENENENNENENEENENNENEN',)),
 ('ws039', (1, 3, 5, 7, 9, 12, 14, 16, 19, 23, 25), ('NENENENENENNENENENNEEENENE',)),
 ('ws040', (1, 3, 5, 7, 9, 12, 15, 17, 20, 23), ('NENENENENENNEENENENNENNEEN',)),
 ('ws041', (1, 3, 5, 7, 9, 12, 15, 18, 20, 22, 24), ('NENENENENENNEENENNENENENEN',)),
 ('ws042', (1, 3, 5, 7, 9, 12, 15, 18, 20, 23), ('NENENENENENNEENENNENENNEEE',)),
 ('ws043', (1, 3, 5, 7, 9, 12, 15, 18, 20, 23, 25), ('NENENENENENNENNEENENEENENE',)),
 ('ws044', (1, 3, 5, 7, 9, 12, 15, 18, 21, 23), ('NENENENENENNENNEENEENENENN',)),
 ('ws045', (1, 3, 5, 7, 9, 12, 15, 18, 23), ('NENENENENENNEENENNEENNNEEN',)),
 ('ws046', (1, 3, 5, 7, 9, 12, 15, 19, 21, 24), ('NENENENENENNENNEEENENENNEN',)),
 ('ws047',
  (1, 3, 5, 7, 9, 12, 15, 19, 22),
  ('NENENENENENNEENENNNEENEENN', 'NENENENENENNENNEEENENNEENN')),
 ('ws048',
  (1, 3, 5, 7, 9, 12, 15, 19, 22, 24),
  ('NENENENENENNEENENNNEENENEE', 'NENENENENENNENNEEENENNENEE')),
 ('ws049', (1, 3, 5, 7, 9, 12, 15, 19, 24), ('NENENENENENNEENENNNEEENNEN',)),
 ('ws050', (1, 3, 5, 7, 9, 12, 15, 20, 23), ('NENENENENENNENNEEENNEENENN',)),
 ('ws051', (1, 3, 5, 7, 9, 13, 15, 18, 21, 23, 25), ('NENENENENENNNENEENEENENENE',)),
 ('ws052', (1, 3, 5, 7, 9, 13, 15, 19, 21, 23), ('NENENENENENNNENEEENENENENN',)),
 ('ws053', (1, 3, 5, 7, 9, 13, 15, 19, 21, 24), ('NENENENENENNNENEEENENENNEE',)),
 ('ws054', (1, 3, 5, 7, 9, 13, 15, 19, 22, 25), ('NENENENENENNNENEEENENNEENE',)),
 ('ws055', (1, 3, 5, 7, 9, 13, 15, 20, 23, 25), ('NENENENENENNNENEEENNEENENE',)),
 ('ws056', (1, 3, 5, 7, 9, 13, 16, 18, 20, 23, 25), ('NENENENENENNNEENENENEENENE',)),
 ('ws057', (1, 3, 5, 7, 9, 13, 16, 18, 21, 23), ('NENENENENENNNEENENEENENENN',)),
 ('ws058', (1, 3, 5, 7, 9, 13, 16, 19, 21, 24), ('NENENENENENNNEENEENENENNEN',)),
 ('ws059', (1, 3, 5, 7, 9, 13, 16, 19, 22), ('NENENENENENNNEENEENENNEENN',)),
 ('ws060', (1, 3, 5, 7, 9, 13, 16, 19, 22, 24), ('NENENENENENNNEENEENENNENEE',)),
 ('ws061', (1, 3, 5, 7, 9, 13, 16, 20, 23), ('NENENENENENNNEENEENNEENENN',)),
 ('ws062', (1, 3, 5, 7, 9, 13, 17, 19, 22, 24), ('NENENENENENNNEEENENENNENEN',)),
 ('ws063', (1, 3, 5, 7, 9, 13, 18, 20, 23), ('NENENENENENNNEEENNENEENENN',)),
 ('ws064', (1, 3, 5, 7, 10, 13, 15, 18, 20, 23), ('NENENENENNEENENENNENENNEEE',)),
 ('ws065', (1, 3, 5, 7, 10, 13, 15, 19, 22, 24), ('NENENENENNEENENENNNEENENEE',)),
 ('ws066', (1, 3, 5, 7, 11, 15, 18, 20, 23), ('NENENENENNNEEENENNENEENENN',)),
 ('ws067', (1, 3, 5, 7, 11, 15, 19, 23, 25), ('NENENENENNNEEENENNNEEENENE',)),
 ('ws068', (1, 3, 5, 8, 10, 12, 15, 18, 20, 23), ('NENENENNENENEENENNENEENENN',)),
 ('ws069', (1, 3, 5, 8, 10, 12, 15, 19, 23, 25), ('NENENENNENENEENENNNEEENENE',)),
 ('ws070', (1, 3, 5, 8, 10, 13, 15, 17, 20, 23), ('NENENENNENEENENENENNENNEEE',)),
 ('ws071', (1, 3, 5, 8, 10, 13, 15, 18, 20, 22, 24), ('NENENENNENEENENENNENENENEE',)),
 ('ws072', (1, 3, 5, 8, 10, 13, 15, 18, 23), ('NENENENNENEENENENNEENNNEEE',)),
 ('ws073', (1, 3, 5, 8, 10, 13, 15, 19, 22, 25), ('NENENENNENEENENENNNEENEENE',)),
 ('ws074', (1, 3, 5, 8, 10, 13, 15, 19, 24), ('NENENENNENEENENENNNEEENNEE',)),
 ('ws075', (1, 3, 5, 8, 10, 13, 16, 18, 20, 23), ('NENENENNENEENENNENENEENENN',)),
 ('ws076', (1, 3, 5, 8, 10, 13, 16, 19, 22, 24), ('NENENENNENEENENNEENENNENEN',)),
 ('ws077', (1, 3, 5, 8, 11, 13, 15, 18, 20, 23), ('NENENENNEENENENENNENENNEEE',)),
 ('ws078', (1, 3, 5, 8, 11, 13, 15, 19, 22, 24), ('NENENENNEENENENENNNEENENEE',)),
 ('ws079', (1, 3, 5, 8, 11, 14, 16, 18, 20, 23), ('NENENENNEENENNENENENEENENN',)),
 ('ws080', (1, 3, 5, 8, 11, 14, 16, 19, 23, 25), ('NENENENNEENENNENENNEEENENE',)),
 ('ws081', (1, 3, 5, 8, 11, 15, 17, 20, 23), ('NENENENNENNEEENENENNEENENN',)),
 ('ws082',
  (1, 3, 5, 8, 11, 15, 18, 20, 23, 25),
  ('NENENENNEENENNNEENENEENENE', 'NENENENNENNEEENENNENEENENE')),
 ('ws083',
  (1, 3, 5, 8, 11, 15, 18, 21, 23),
  ('NENENENNEENENNNEENEENENENN', 'NENENENNENNEEENENNEENENENN')),
 ('ws084', (1, 3, 5, 8, 11, 15, 20, 23), ('NENENENNEENENNNEEENNEENENN',)),
 ('ws085', (1, 3, 5, 9, 11, 15, 17, 19, 21, 23), ('NENENENNNENEEENENENENENENN',)),
 ('ws086', (1, 3, 5, 9, 11, 15, 17, 20, 23, 25), ('NENENENNNENEEENENENNEENENE',)),
 ('ws087', (1, 3, 5, 9, 11, 15, 18, 21, 23, 25), ('NENENENNNENEEENENNEENENENE',)),
 ('ws088', (1, 3, 5, 9, 12, 15, 17, 20, 23), ('NENENENNNEENEENENENNEENENN',)),
 ('ws089', (1, 3, 5, 9, 12, 15, 18, 20, 23, 25), ('NENENENNNEENEENENNENEENENE',)),
 ('ws090', (1, 3, 5, 9, 12, 15, 18, 21, 23), ('NENENENNNEENEENENNEENENENN',)),
 ('ws091', (1, 3, 5, 9, 13, 15, 17, 19, 22, 24), ('NENENENNNEEENENENENENNENEN',)),
 ('ws092', (1, 3, 5, 9, 13, 15, 17, 19, 23), ('NENENENNNEEENENENENENNNEEE',)),
 ('ws093', (1, 3, 5, 9, 13, 15, 17, 20, 22, 24), ('NENENENNNEEENENENENNENENEE',)),
 ('ws094', (1, 3, 5, 9, 13, 15, 18, 20, 22, 25), ('NENENENNNEEENENENNENENEENE',)),
 ('ws095', (1, 3, 5, 9, 13, 15, 18, 20, 23), ('NENENENNNEEENENENNENEENENN',)),
 ('ws096', (1, 3, 5, 9, 13, 15, 18, 20, 24), ('NENENENNNEEENENENNENEENNEE',)),
 ('ws097', (1, 3, 5, 9, 13, 15, 18, 22, 24), ('NENENENNNEEENENENNEENNENEE',)),
 ('ws098', (1, 3, 5, 9, 13, 15, 19, 23, 25), ('NENENENNNEEENENENNNEEENENE',)),
 ('ws099', (1, 3, 5, 9, 13, 16, 18, 20, 23, 25), ('NENENENNNEEENENNENENEENENE',)),
 ('ws100', (1, 3, 5, 9, 13, 16, 18, 21, 23), ('NENENENNNEEENENNENEENENENN',)),
 ('ws101', (1, 3, 5, 9, 13, 16, 19, 21, 24), ('NENENENNNEEENENNEENENENNEN',)),
 ('ws102', (1, 3, 5, 9, 13, 16, 19, 22), ('NENENENNNEEENENNEENENNEENN',)),
 ('ws103', (1, 3, 5, 9, 13, 16, 19, 22, 24), ('NENENENNNEEENENNEENENNENEE',)),
 ('ws104', (1, 3, 5, 9, 13, 16, 20, 23), ('NENENENNNEEENENNEENNEENENN',)),
 ('ws105', (1, 3, 6, 8, 10, 12, 15, 17, 20, 23), ('NENENNENENENEENENENNEENENN',)),
 ('ws106', (1, 3, 6, 8, 10, 12, 15, 18, 20, 23, 25), ('NENENNENENENEENENNENEENENE',)),
 ('ws107', (1, 3, 6, 8, 10, 12, 15, 18, 21, 23), ('NENENNENENENEENENNEENENENN',)),
 ('ws108', (1, 3, 6, 8, 10, 13, 15, 17, 19, 22, 24), ('NENENNENENEENENENENENNENEN',)),
 ('ws109', (1, 3, 6, 8, 10, 13, 15, 17, 19, 23), ('NENENNENENEENENENENENNNEEE',)),
 ('ws110', (1, 3, 6, 8, 10, 13, 15, 17, 20, 22, 24), ('NENENNENENEENENENENNENENEE',)),
 ('ws111', (1, 3, 6, 8, 10, 13, 15, 18, 20, 22, 25), ('NENENNENENEENENENNENENEENE',)),
 ('ws112', (1, 3, 6, 8, 10, 13, 15, 18, 20, 23), ('NENENNENENEENENENNENEENENN',)),
 ('ws113', (1, 3, 6, 8, 10, 13, 15, 18, 20, 24), ('NENENNENENEENENENNENEENNEE',)),
 ('ws114', (1, 3, 6, 8, 10, 13, 15, 18, 22, 24), ('NENENNENENEENENENNEENNENEE',)),
 ('ws115', (1, 3, 6, 8, 10, 13, 15, 19, 23, 25), ('NENENNENENEENENENNNEEENENE',)),
 ('ws116', (1, 3, 6, 8, 10, 13, 16, 18, 20, 23, 25), ('NENENNENENEENENNENENEENENE',)),
 ('ws117', (1, 3, 6, 8, 10, 13, 16, 18, 21, 23), ('NENENNENENEENENNENEENENENN',)),
 ('ws118', (1, 3, 6, 8, 10, 13, 16, 19, 21, 24), ('NENENNENENEENENNEENENENNEN',)),
 ('ws119', (1, 3, 6, 8, 10, 13, 16, 19, 22), ('NENENNENENEENENNEENENNEENN',)),
 ('ws120', (1, 3, 6, 8, 10, 13, 16, 19, 22, 24), ('NENENNENENEENENNEENENNENEE',)),
 ('ws121', (1, 3, 6, 8, 10, 13, 16, 20, 23), ('NENENNENENEENENNEENNEENENN',)),
 ('ws122', (1, 3, 6, 8, 11, 13, 15, 17, 20, 23), ('NENENNENEENENENENENNENNEEE',)),
 ('ws123', (1, 3, 6, 8, 11, 13, 15, 18, 20, 22, 24), ('NENENNENEENENENENNENENENEE',)),
 ('ws124', (1, 3, 6, 8, 11, 13, 15, 18, 23), ('NENENNENEENENENENNEENNNEEE',)),
 ('ws125', (1, 3, 6, 8, 11, 13, 15, 19, 22, 25), ('NENENNENEENENENENNNEENEENE',)),
 ('ws126', (1, 3, 6, 8, 11, 13, 15, 19, 24), ('NENENNENEENENENENNNEEENNEE',)),
 ('ws127', (1, 3, 6, 8, 11, 13, 16, 18, 20, 23), ('NENENNENEENENENNENENEENENN',)),
 ('ws128', (1, 3, 6, 8, 11, 13, 16, 19, 22, 24), ('NENENNENEENENENNEENENNENEN',)),
 ('ws129', (1, 3, 6, 8, 11, 13, 16, 19, 23, 25), ('NENENNENEENENENNENNEEENENE',)),
 ('ws130', (1, 3, 6, 8, 11, 14, 16, 18, 20, 23, 25), ('NENENNENEENENNENENENEENENE',)),
 ('ws131', (1, 3, 6, 8, 11, 14, 16, 18, 21, 23), ('NENENNENEENENNENENEENENENN',)),
 ('ws132', (1, 3, 6, 8, 11, 14, 16, 20, 23), ('NENENNENEENENNENEENNEENENN',)),
 ('ws133', (1, 3, 6, 8, 11, 14, 18, 20, 23), ('NENENNENEENENNEENNENEENENN',)),
 ('ws134', (1, 3, 6, 8, 11, 14, 19, 23, 25), ('NENENNENEENENNEENNNEEENENE',)),
 ('ws135', (1, 3, 6, 8, 11, 15, 17, 19, 21, 23), ('NENENNENENNEEENENENENENENN',)),
 ('ws136', (1, 3, 6, 8, 11, 15, 17, 20, 23, 25), ('NENENNENENNEEENENENNEENENE',)),
 ('ws137',
  (1, 3, 6, 8, 11, 15, 18, 21, 23, 25),
  ('NENENNENEENENNNEENEENENENE', 'NENENNENENNEEENENNEENENENE')),
 ('ws138', (1, 3, 6, 8, 11, 15, 19, 21, 23), ('NENENNENEENENNNEEENENENENN',)),
 ('ws139', (1, 3, 6, 8, 11, 15, 20, 23, 25), ('NENENNENEENENNNEEENNEENENE',)),
 ('ws140', (1, 3, 6, 8, 12, 15, 18, 20, 23), ('NENENNENEENNEENENNENEENENN',)),
 ('ws141', (1, 3, 6, 8, 12, 15, 19, 23, 25), ('NENENNENEENNEENENNNEEENENE',)),
 ('ws142', (1, 3, 6, 9, 11, 13, 15, 17, 19, 22), ('NENENNEENENENENENENENNENNN',)),
 ('ws143', (1, 3, 6, 9, 11, 13, 15, 17, 19, 23, 25), ('NENENNEENENENENENENENNNENE',)),
 ('ws144', (1, 3, 6, 9, 11, 13, 15, 17, 20, 23), ('NENENNEENENENENENENNENNEEN',)),
 ('ws145', (1, 3, 6, 9, 11, 13, 15, 18, 20, 22, 24), ('NENENNEENENENENENNENENENEN',)),
 ('ws146', (1, 3, 6, 9, 11, 13, 15, 18, 20, 23), ('NENENNEENENENENENNENENNEEE',)),
 ('ws147', (1, 3, 6, 9, 11, 13, 15, 18, 23), ('NENENNEENENENENENNEENNNEEN',)),
 ('ws148', (1, 3, 6, 9, 11, 13, 15, 19, 22), ('NENENNEENENENENENNNEENEENN',)),
 ('ws149', (1, 3, 6, 9, 11, 13, 15, 19, 22, 24), ('NENENNEENENENENENNNEENENEE',)),
 ('ws150', (1, 3, 6, 9, 11, 13, 15, 19, 24), ('NENENNEENENENENENNNEEENNEN',)),
 ('ws151', (1, 3, 6, 9, 11, 13, 16, 18, 20, 22), ('NENENNEENENENENNENENENEENN',)),
 ('ws152', (1, 3, 6, 9, 11, 13, 16, 18, 20, 22, 24), ('NENENNEENENENENNENENENENEE',)),
 ('ws153', (1, 3, 6, 9, 11, 13, 16, 18, 23), ('NENENNEENENENENNENEENNNEEE',)),
 ('ws154', (1, 3, 6, 9, 11, 13, 16, 19, 21), ('NENENNEENENENENNEENENENNNN',)),
 ('ws155',
  (1, 3, 6, 9, 11, 13, 16, 19, 22, 25),
  ('NENENNEENENENENNEENENNENNE', 'NENENNEENENENENNENNEENEENE')),
 ('ws156',
  (1, 3, 6, 9, 11, 13, 16, 19, 23),
  ('NENENNEENENENENNEENENNNEEN', 'NENENNEENENENENNENNEEENENN')),
 ('ws157', (1, 3, 6, 9, 11, 13, 16, 19, 24), ('NENENNEENENENENNENNEEENNEE',)),
 ('ws158', (1, 3, 6, 9, 11, 13, 16, 20, 23), ('NENENNEENENENENNEENNENNEEE',)),
 ('ws159', (1, 3, 6, 9, 11, 13, 17, 19, 23, 25), ('NENENNEENENENENNNENEEENENE',)),
 ('ws160', (1, 3, 6, 9, 11, 13, 17, 20, 23), ('NENENNEENENENENNNEENEENENN',)),
 ('ws161', (1, 3, 6, 9, 11, 14, 16, 18, 20, 22, 25), ('NENENNEENENENNENENENENEENE',)),
 ('ws162', (1, 3, 6, 9, 11, 14, 16, 18, 20, 23), ('NENENNEENENENNENENENEENENN',)),
 ('ws163', (1, 3, 6, 9, 11, 14, 16, 18, 20, 24), ('NENENNEENENENNENENENEENNEE',)),
 ('ws164', (1, 3, 6, 9, 11, 14, 16, 18, 22), ('NENENNEENENENNENENEENNEENN',)),
 ('ws165', (1, 3, 6, 9, 11, 14, 16, 18, 22, 24), ('NENENNEENENENNENENEENNENEE',)),
 ('ws166', (1, 3, 6, 9, 11, 14, 16, 19, 21, 25), ('NENENNEENENENNENEENENENNNE',)),
 ('ws167', (1, 3, 6, 9, 11, 14, 16, 19, 22, 24), ('NENENNEENENENNENEENENNENEN',)),
 ('ws168', (1, 3, 6, 9, 11, 14, 16, 19, 23), ('NENENNEENENENNENEENENNNEEE',)),
 ('ws169', (1, 3, 6, 9, 11, 14, 16, 19, 23, 25), ('NENENNEENENENNENENNEEENENE',)),
 ('ws170', (1, 3, 6, 9, 11, 14, 16, 20, 22), ('NENENNEENENENNENEENNENEENN',)),
 ('ws171', (1, 3, 6, 9, 11, 14, 16, 20, 22, 24), ('NENENNEENENENNENEENNENENEE',)),
 ('ws172', (1, 3, 6, 9, 11, 14, 17, 19, 21), ('NENENNEENENENNEENENENENNNN',)),
 ('ws173', (1, 3, 6, 9, 11, 14, 17, 19, 22, 25), ('NENENNEENENENNEENENENNENNE',)),
 ('ws174', (1, 3, 6, 9, 11, 14, 17, 19, 23), ('NENENNEENENENNEENENENNNEEN',)),
 ('ws175', (1, 3, 6, 9, 11, 14, 17, 20, 22, 24), ('NENENNEENENENNEENENNENENEN',)),
 ('ws176', (1, 3, 6, 9, 11, 14, 17, 20, 23), ('NENENNEENENENNEENENNENNEEE',)),
 ('ws177', (1, 3, 6, 9, 11, 14, 17, 20, 23, 25), ('NENENNEENENENNENNEENEENENE',)),
 ('ws178', (1, 3, 6, 9, 11, 14, 17, 21, 23), ('NENENNEENENENNENNEEENENENN',)),
 ('ws179', (1, 3, 6, 9, 11, 14, 18, 20, 22), ('NENENNEENENENNEENNENENEENN',)),
 ('ws180', (1, 3, 6, 9, 11, 14, 18, 20, 22, 24), ('NENENNEENENENNEENNENENENEE',)),
 ('ws181', (1, 3, 6, 9, 11, 14, 18, 23), ('NENENNEENENENNEENNEENNNEEE',)),
 ('ws182', (1, 3, 6, 9, 11, 14, 19, 22, 25), ('NENENNEENENENNEENNNEENEENE',)),
 ('ws183', (1, 3, 6, 9, 11, 14, 19, 23), ('NENENNEENENENNEENNNEEENENN',)),
 ('ws184', (1, 3, 6, 9, 11, 14, 19, 24), ('NENENNEENENENNEENNNEEENNEE',)),
 ('ws185', (1, 3, 6, 9, 11, 15, 17, 19, 21, 23, 25), ('NENENNENNENEEENENENENENENE',)),
 ('ws186', (1, 3, 6, 9, 11, 15, 17, 21, 23, 25), ('NENENNEENENENNNENEEENENENE',)),
 ('ws187', (1, 3, 6, 9, 11, 15, 18, 20, 23, 25), ('NENENNEENENENNNEENENEENENE',)),
 ('ws188', (1, 3, 6, 9, 11, 15, 18, 21, 23), ('NENENNEENENENNNEENEENENENN',)),
 ('ws189', (1, 3, 6, 9, 11, 15, 18, 21, 24), ('NENENNEENENENNNEENEENENNEE',)),
 ('ws190', (1, 3, 6, 9, 11, 15, 18, 22, 25), ('NENENNEENENENNNEENEENNEENE',)),
 ('ws191', (1, 3, 6, 9, 11, 15, 19, 21, 24), ('NENENNEENENENNNEEENENENNEN',)),
 ('ws192', (1, 3, 6, 9, 11, 15, 19, 22), ('NENENNEENENENNNEEENENNEENN',)),
 ('ws193', (1, 3, 6, 9, 11, 15, 19, 22, 24), ('NENENNEENENENNNEEENENNENEE',)),
 ('ws194', (1, 3, 6, 9, 11, 15, 20, 22, 25), ('NENENNEENENENNNEEENNENEENE',)),
 ('ws195', (1, 3, 6, 9, 11, 15, 20, 23), ('NENENNEENENENNNEEENNEENENN',)),
 ('ws196', (1, 3, 6, 9, 11, 15, 20, 24), ('NENENNEENENENNNEEENNEENNEE',)),
 ('ws197', (1, 3, 6, 9, 12, 14, 16, 18, 20, 23, 25), ('NENENNEENENNENENENENEENENE',)),
 ('ws198', (1, 3, 6, 9, 12, 14, 16, 18, 21, 23), ('NENENNEENENNENENENEENENENN',)),
 ('ws199', (1, 3, 6, 9, 12, 14, 16, 19, 21, 24), ('NENENNEENENNENENEENENENNEN',)),
 ('ws200', (1, 3, 6, 9, 12, 14, 16, 19, 22), ('NENENNEENENNENENEENENNEENN',)),
 ('ws201', (1, 3, 6, 9, 12, 14, 16, 19, 22, 24), ('NENENNEENENNENENEENENNENEE',)),
 ('ws202', (1, 3, 6, 9, 12, 14, 16, 20, 23), ('NENENNEENENNENENEENNEENENN',)),
 ('ws203', (1, 3, 6, 9, 12, 14, 17, 19, 22, 24), ('NENENNEENENNENEENENENNENEN',)),
 ('ws204', (1, 3, 6, 9, 12, 14, 18, 20, 23), ('NENENNEENENNENEENNENEENENN',)),
 ('ws205', (1, 3, 6, 9, 12, 14, 19, 23, 25), ('NENENNEENENNENEENNNEEENENE',)),
 ('ws206', (1, 3, 6, 9, 12, 15, 17, 19, 21, 23), ('NENENNENNEENEENENENENENENN',)),
 ('ws207', (1, 3, 6, 9, 12, 15, 17, 19, 23), ('NENENNEENENNEENENENENNNEEN',)),
 ('ws208', (1, 3, 6, 9, 12, 15, 17, 20, 22, 24), ('NENENNEENENNEENENENNENENEN',)),
 ('ws209', (1, 3, 6, 9, 12, 15, 17, 20, 23), ('NENENNEENENNEENENENNENNEEE',)),
 ('ws210', (1, 3, 6, 9, 12, 15, 17, 20, 23, 25), ('NENENNENNEENEENENENNEENENE',)),
 ('ws211', (1, 3, 6, 9, 12, 15, 18, 20, 22), ('NENENNEENENNEENENNENENEENN',)),
 ('ws212', (1, 3, 6, 9, 12, 15, 18, 20, 22, 24), ('NENENNEENENNEENENNENENENEE',)),
 ('ws213', (1, 3, 6, 9, 12, 15, 18, 20, 24), ('NENENNEENENNEENENNENEENNEN',)),
 ('ws214',
  (1, 3, 6, 9, 12, 15, 18, 21, 23, 25),
  ('NENENNEENENNENNEENEENENENE', 'NENENNENNEENEENENNEENENENE')),
 ('ws215', (1, 3, 6, 9, 12, 15, 18, 22, 24), ('NENENNEENENNEENENNEENNENEN',)),
 ('ws216', (1, 3, 6, 9, 12, 15, 18, 23), ('NENENNEENENNEENENNEENNNEEE',)),
 ('ws217', (1, 3, 6, 9, 12, 15, 19, 21, 23), ('NENENNEENENNENNEEENENENENN',)),
 ('ws218', (1, 3, 6, 9, 12, 15, 19, 21, 24), ('NENENNEENENNENNEEENENENNEE',)),
 ('ws219',
  (1, 3, 6, 9, 12, 15, 19, 22, 25),
  ('NENENNEENENNEENENNNEENEENE', 'NENENNEENENNENNEEENENNEENE')),
 ('ws220', (1, 3, 6, 9, 12, 15, 19, 23), ('NENENNEENENNEENENNNEEENENN',)),
 ('ws221', (1, 3, 6, 9, 12, 15, 19, 24), ('NENENNEENENNEENENNNEEENNEE',)),
 ('ws222', (1, 3, 6, 9, 12, 15, 20, 23, 25), ('NENENNEENENNENNEEENNEENENE',)),
 ('ws223', (1, 3, 6, 9, 12, 16, 18, 20, 23), ('NENENNEENENNEENNENENEENENN',)),
 ('ws224', (1, 3, 6, 9, 12, 16, 19, 22, 24), ('NENENNEENENNEENNEENENNENEN',)),
 ('ws225', (1, 3, 6, 9, 12, 16, 19, 23, 25), ('NENENNEENENNEENNENNEEENENE',)),
 ('ws226', (1, 3, 6, 9, 13, 15, 17, 19, 21, 24), ('NENENNENNEEENENENENENENNEN',)),
 ('ws227', (1, 3, 6, 9, 13, 15, 17, 19, 22), ('NENENNENNEEENENENENENNEENN',)),
 ('ws228', (1, 3, 6, 9, 13, 15, 17, 19, 22, 24), ('NENENNENNEEENENENENENNENEE',)),
 ('ws229', (1, 3, 6, 9, 13, 15, 17, 20, 22, 25), ('NENENNENNEEENENENENNENEENE',)),
 ('ws230', (1, 3, 6, 9, 13, 15, 17, 20, 23), ('NENENNENNEEENENENENNEENENN',)),
 ('ws231', (1, 3, 6, 9, 13, 15, 17, 20, 24), ('NENENNENNEEENENENENNEENNEE',)),
 ('ws232', (1, 3, 6, 9, 13, 15, 18, 20, 23, 25), ('NENENNENNEEENENENNENEENENE',)),
 ('ws233', (1, 3, 6, 9, 13, 15, 18, 21, 23), ('NENENNENNEEENENENNEENENENN',)),
 ('ws234', (1, 3, 6, 9, 13, 15, 18, 21, 24), ('NENENNENNEEENENENNEENENNEE',)),
 ('ws235', (1, 3, 6, 9, 13, 15, 18, 22, 25), ('NENENNENNEEENENENNEENNEENE',)),
 ('ws236', (1, 3, 6, 9, 13, 15, 19, 21, 23, 25), ('NENENNEENENNNENEEENENENENE',)),
 ('ws237',
  (1, 3, 6, 9, 13, 16, 18, 21, 23, 25),
  ('NENENNEENENNNEENENEENENENE', 'NENENNENNEEENENNENEENENENE')),
 ('ws238',
  (1, 3, 6, 9, 13, 16, 19, 21, 23),
  ('NENENNEENENNNEENEENENENENN', 'NENENNENNEEENENNEENENENENN')),
 ('ws239',
  (1, 3, 6, 9, 13, 16, 19, 21, 24),
  ('NENENNEENENNNEENEENENENNEE', 'NENENNENNEEENENNEENENENNEE')),
 ('ws240',
  (1, 3, 6, 9, 13, 16, 19, 22, 25),
  ('NENENNEENENNNEENEENENNEENE', 'NENENNENNEEENENNEENENNEENE')),
 ('ws241',
  (1, 3, 6, 9, 13, 16, 20, 23, 25),
  ('NENENNEENENNNEENEENNEENENE', 'NENENNENNEEENENNEENNEENENE')),
 ('ws242', (1, 3, 6, 9, 13, 17, 19, 21, 24), ('NENENNEENENNNEEENENENENNEN',)),
 ('ws243', (1, 3, 6, 9, 13, 17, 19, 22), ('NENENNEENENNNEEENENENNEENN',)),
 ('ws244', (1, 3, 6, 9, 13, 17, 19, 22, 24), ('NENENNEENENNNEEENENENNENEE',)),
 ('ws245', (1, 3, 6, 9, 13, 17, 20, 23), ('NENENNEENENNNEEENENNEENENN',)),
 ('ws246', (1, 3, 6, 9, 13, 18, 20, 23, 25), ('NENENNEENENNNEEENNENEENENE',)),
 ('ws247', (1, 3, 6, 9, 13, 18, 21, 23), ('NENENNEENENNNEEENNEENENENN',)),
 ('ws248', (1, 3, 6, 10, 12, 15, 18, 20, 23), ('NENENNEENNENEENENNENEENENN',)),
 ('ws249', (1, 3, 6, 10, 12, 15, 19, 23, 25), ('NENENNEENNENEENENNNEEENENE',)),
 ('ws250', (1, 3, 6, 10, 13, 15, 17, 20, 23), ('NENENNEENNEENENENENNENNEEE',)),
 ('ws251', (1, 3, 6, 10, 13, 15, 18, 20, 22, 24), ('NENENNEENNEENENENNENENENEE',)),
 ('ws252', (1, 3, 6, 10, 13, 15, 18, 23), ('NENENNEENNEENENENNEENNNEEE',)),
 ('ws253', (1, 3, 6, 10, 13, 15, 19, 22, 25), ('NENENNEENNEENENENNNEENEENE',)),
 ('ws254', (1, 3, 6, 10, 13, 15, 19, 24), ('NENENNEENNEENENENNNEEENNEE',)),
 ('ws255', (1, 3, 6, 10, 13, 16, 18, 20, 23), ('NENENNEENNEENENNENENEENENN',)),
 ('ws256', (1, 3, 6, 10, 13, 16, 19, 22, 24), ('NENENNEENNEENENNEENENNENEN',)),
 ('ws257', (1, 3, 6, 11, 15, 17, 20, 23), ('NENENNEENNNEEENENENNEENENN',)),
 ('ws258', (1, 3, 6, 11, 15, 18, 20, 23, 25), ('NENENNEENNNEEENENNENEENENE',)),
 ('ws259', (1, 3, 6, 11, 15, 18, 21, 23), ('NENENNEENNNEEENENNEENENENN',)))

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

EXPECTED_BASE_INDEGREES = (2,
 2,
 3,
 5,
 3,
 3,
 3,
 3,
 3,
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
 2,
 3,
 5,
 5,
 5,
 5,
 5,
 3,
 5,
 3,
 3,
 5,
 5,
 2,
 3,
 3,
 5,
 3,
 3,
 3,
 5,
 5,
 3,
 3,
 3,
 3,
 2,
 3,
 3,
 3,
 3,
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
 5,
 5,
 5,
 5,
 3,
 3,
 5,
 3,
 5,
 5,
 5,
 3,
 5,
 3,
 3,
 3,
 3,
 3,
 3,
 3,
 3,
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
 3,
 3,
 3,
 3,
 3,
 5,
 3,
 3,
 5,
 3,
 3,
 3,
 5,
 5,
 3,
 3,
 3,
 5,
 5,
 5,
 5,
 3,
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
 5,
 5,
 3,
 5,
 3,
 3,
 3,
 5,
 5,
 3,
 5,
 5,
 5,
 5,
 3,
 3,
 3,
 3,
 3,
 3,
 3,
 5,
 3,
 2,
 3,
 3,
 3,
 3,
 3,
 3,
 3,
 3,
 3,
 3,
 3,
 3,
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
 3,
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
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 3,
 3,
 5,
 5,
 5,
 2,
 3,
 3,
 5,
 3,
 5,
 5,
 5,
 5,
 3,
 3,
 3,
 3,
 5,
 5,
 5,
 5,
 5,
 3,
 5,
 3,
 3,
 5,
 5,
 3,
 3,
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
 3,
 5,
 5,
 5,
 3,
 5,
 5,
 5,
 5,
 5,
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
 5,
 5,
 5,
 5,
 5,
 5,
 5,
 3,
 5,
 3,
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
 3,
 5,
 5,
 5,
 5,
 5,
 5,
 3,
 3,
 3,
 3,
 3,
 3,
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
 5,
 5,
 3,
 3,
 3)

EXPECTED_AREA_FOUR_ORDER_THIRTEEN = (848, 847, 1, 1)
EXPECTED_BASE_SOURCE_FAMILY_COUNTS = {'four_corners': 216, 'two_one_one': 27, 'one_two_one': 27, 'terminal_three_one': 1}
HIGH_ORDER_CASES = ((50, (4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 20, 25)), (1000, (4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 25, 100)))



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


def transport_signature_from_components(n: int, zero: set[int], even: set[int]) -> tuple[int, ...]:
    require(type(n) is int and n >= 1 and
            all(type(row) is int and 0 <= row < n for row in zero), (n, zero))
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(odd | set(even)))


@functools.lru_cache(maxsize=1)
def base_reverse_graph() -> dict:
    targets = []
    for key_code, signature, words in ROUND211_SOURCE_FIBERS:
        for word in sorted(words):
            actual = path_record(word)
            partition, losses = strict_losses(13, word)
            require(actual["area"] == 5 and tuple(actual["descent_positions"]) == signature and
                    path_from_partition(13, partition) == word, word)
            targets.append({"target_code": f"{key_code}-{sum(t['round211_source_key_code'] == key_code for t in targets) + 1}",
                            "round211_source_key_code": key_code, "word": word, "area": 5,
                            "descent_positions": actual["descent_positions"],
                            "strict_partition": list(partition),
                            "nonzero_losses": [[row, loss] for row, loss in enumerate(losses) if loss]})
    require(len(targets) == 325 and len({row["word"] for row in targets}) == 325, targets)
    require(len({tuple(row["descent_positions"]) for row in targets}) == 320, targets)
    edges = []
    for target_index, target in enumerate(targets):
        for row in range(13):
            source = reduced_loss_word(13, target["word"], row)
            if source is None:
                continue
            actual = path_record(source)
            signature = tuple(actual["descent_positions"])
            replay, reason = augmented_loss_word(13, source, row)
            require(actual["area"] == 4 and reason == "legal" and replay == target["word"],
                    (target["target_code"], row, reason))
            edges.append({"target_index": target_index, "target_code": target["target_code"],
                          "row": row, "source_word": source, "source_area": 4,
                          "source_signature": list(signature),
                          "source_strict_partition": list(root_filter_partition(13, source))})
    indegrees = [sum(row["target_index"] == index for row in edges) for index in range(325)]
    require(len(edges) == 1304 and len({row["source_word"] for row in edges}) == 271 and
            tuple(indegrees) == EXPECTED_BASE_INDEGREES, (len(edges), indegrees))
    signatures = tuple(sorted({tuple(row["source_signature"]) for row in edges}))
    require(len(signatures) == 271 and
            len({high_tail_above_3(signature) for signature in signatures}) == 271, signatures)
    code_by_signature = {signature: f"fs{index:03d}" for index, signature in enumerate(signatures, 1)}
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
    require(sum(row["constructed_source_word_count"] for row in source_keys) == 271 and
            sum(row["constructed_source_word_count"] == 1 for row in source_keys) == 271 and
            sum(row["constructed_source_word_count"] - 1 for row in source_keys) == 0,
            source_keys)
    return {"order": 13, "source_area": 4, "target_area": 5, "targets": targets,
            "incoming_edges": edges, "incoming_edge_count": 1304,
            "incoming_edges_per_target": indegrees, "distinct_source_word_count": 271,
            "distinct_source_key_count": 271, "source_keys": source_keys,
            "constructed_collision_key_count": 0, "constructed_key_deficit": 0,
            "all_edges_forward_replayed": True,
            "complete_actual_one_step_incoming_graph_at_order_thirteen": True}



def source_base_invariants(positions: tuple[int, ...]) -> dict:
    even = [position for position in positions if position % 2 == 0]
    return {"odd_constant_O": sum(position % 2 for position in positions),
            "even_constant_C": len(even),
            "high_tail_above_14": tuple(position for position in even if position > 14),
            "full_tail_above_15": tuple(position for position in positions if position > 15)}


@functools.lru_cache(maxsize=1)
def old_family_invariants() -> tuple[dict, ...]:
    """Normalize all seventeen old output/seed families at source area 4+m."""
    rows = []
    for code, base_order, base_area, raw_signature in OLD_BASE_SPECS:
        signature = normalize_core_signature(base_order, raw_signature)
        core = source_base_invariants(signature)
        rows.append({"family_code": code, "base_order": base_order, "base_area": base_area,
                     "normalized_base_signature": signature,
                     "odd_constant_O": core["odd_constant_O"] + 2 * (base_area - 4),
                     "even_constant_C": core["even_constant_C"] + 4 - base_area,
                     "high_tail_above_14": core["high_tail_above_14"],
                     "full_tail_above_15": core["full_tail_above_15"],
                     "padding_count_minus_new_m": 4 - base_area})
    require(len(rows) == 17 and len({row["family_code"] for row in rows}) == 17, rows)
    return tuple(rows)


def normalized_signature_invariants(n: int, area: int, positions: tuple[int, ...]) -> tuple:
    k, m = n - 13, area - 4
    odd = sum(position % 2 for position in positions)
    even = [position for position in positions if position % 2 == 0]
    return (odd - k + 2 * m, len(even) - m,
            tuple(position - 2 * k for position in even if position > 2 * k + 14),
            tuple(position - 2 * k for position in positions if position > 2 * k + 15))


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
    """Every earlier output/seed key, now including the base area-four cell."""
    require(type(n) is int and n >= 13 and type(area) is int and area >= 4, (n, area))
    records = []
    def add(code: str, padding: tuple[int, ...], zero: set[int], even: set[int]) -> None:
        records.append({"family_code": code, "padding_rows": list(padding),
                        "descent_positions": list(transport_signature_from_components(n, zero, even))})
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
                           expected["high_tail_above_14"], expected["full_tail_above_15"]), (n, area, row, actual, expected))
    return records


def old_output_and_seed_signatures(n: int, area: int) -> set[tuple[int, ...]]:
    return {tuple(row["descent_positions"]) for row in old_output_and_seed_batches(n, area)}


@functools.lru_cache(maxsize=1)
def exact_order_thirteen_source_census() -> dict:
    """Use the proved complete area-four decoder, not a finite path enumeration."""
    graph = base_reverse_graph()
    fibers = []
    family_counts = collections.Counter()
    for key in graph["source_keys"]:
        signature = tuple(key["descent_positions"])
        readings = decode_area_four_signature(13, list(signature))
        members = [record_from_family(13, reading, True) for reading in readings]
        actual = sorted(row["word"] for row in members)
        constructed = sorted(key["constructed_source_words"])
        require(actual == constructed and len(actual) == len(readings),
                (key["source_key_code"], readings, actual, constructed))
        for row in members:
            require(tuple(row["descent_positions"]) == signature and row["area"] == 4 and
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
                       "complete_area_four_readings": [
                           {"family": row["family"], "parameters": row["parameters"],
                            "word": row["word"]} for row in members],
                       "exact_for_order_thirteen_only": True})
    actual_histogram = collections.Counter(row["actual_global_fiber_size"] for row in fibers)
    require(tuple(sorted(actual_histogram.items())) == ((1, 271),) and
            sum(row["actual_global_fiber_size"] for row in fibers) == 271 and
            sum(row["is_actual_collision_key"] for row in fibers) == 0 and
            sum(row["actual_key_deficit"] for row in fibers) == 0 and
            {family: family_counts[family] for family in EXPECTED_BASE_SOURCE_FAMILY_COUNTS} == EXPECTED_BASE_SOURCE_FAMILY_COUNTS,
            (actual_histogram, family_counts))
    full_counts = (area_four_path_count(13), area_four_key_count(13),
                   area_four_collision_class_count(13))
    require(full_counts == EXPECTED_AREA_FOUR_ORDER_THIRTEEN[:3] and
            full_counts[0] - full_counts[1] == 1, full_counts)
    old_base = old_output_and_seed_batches(13, 4)
    old_base_signatures = {tuple(row["descent_positions"]) for row in old_base}
    require(collections.Counter(row["family_code"] for row in old_base) ==
            {"binary": 1} and len(old_base_signatures) == 1, old_base)
    require(len(decode_area_four_signature(13, old_base[0]["descent_positions"])) == 2, old_base)
    unique_collision = collision_pair_record(13, True)["collision_class"]
    require(tuple(unique_collision["descent_positions"]) == old_base_signatures.pop(), unique_collision)
    new_signatures = {tuple(row["descent_positions"]) for row in graph["source_keys"]}
    require(new_signatures.isdisjoint({tuple(unique_collision["descent_positions"])}),
            new_signatures & {tuple(unique_collision["descent_positions"])})
    collision_signatures = {tuple(row["descent_positions"]) for row in fibers
                            if row["is_actual_collision_key"]}
    require(not collision_signatures, collision_signatures)
    return {"order": 13, "complete_area_four_decoder_used": True,
            "complete_path_enumeration_performed": False,
            "area_four_complete_path_count_at_order": full_counts[0],
            "area_four_complete_key_count_at_order": full_counts[1],
            "area_four_complete_collision_class_count_at_order": full_counts[2],
            "area_four_complete_key_deficit_at_order": 1,
            "source_key_fibers": fibers, "source_actual_word_count": 271,
            "source_actual_collision_key_count": 0, "source_actual_key_deficit": 0,
            "source_actual_fiber_size_histogram": [
                {"fiber_size": size, "key_count": actual_histogram[size]}
                for size in sorted(actual_histogram)],
            "source_family_counts": {family: family_counts[family] for family in EXPECTED_BASE_SOURCE_FAMILY_COUNTS},
            "additional_actual_source_word_count": 0, "additional_actual_source_words": [],
            "constructed_sources_exactly_saturate_selected_fibers_at_order_thirteen": True,
            "unique_area_four_collision_is_absent_from_the_271_keys": True,
            "unique_area_four_collision_is_the_previous_binary_key": True,
            "all_271_keys_overlap_previous_propagated_lower_bound_at_base": False,
            "previous_base_lower_bound_key_counts": {"binary": 1},
            "arbitrary_order_actual_saturation_claimed": False}



def old_structured_signatures(n: int, m: int) -> dict[str, set[tuple[int, ...]]]:
    k = n - 13
    require(type(n) is int and n >= 13 and type(m) is int and m >= 0, (n, m))
    return {
        "old41": {generalized_signature(k, signature, H)
                  for H in padding_choices(k, m - 5) for _, signature in OLD_SOURCE_KEYS_41},
        "round207": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 5)
                     for signature in ROUND207_NEW_SOURCE_SIGNATURES},
        "round208": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 4)
                     for _, signature in ROUND208_SOURCE_SIGNATURES},
        "round209": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 3)
                     for _, signature, _words in ROUND209_SOURCE_FIBERS},
        "round210": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 2)
                     for _, signature, _words in ROUND210_SOURCE_FIBERS},
        "round211": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 1)
                     for _, signature, _words in ROUND211_SOURCE_FIBERS},
        "round205": {generalized_signature(k, signature, H)
                     for H in padding_choices(k, m - 6)
                     for signature in ROUND205_TARGET_BASE_SIGNATURES},
        "round206": {generalized_signature(k, signature, G)
                     for G in reachable_low_rows(k, m - 6)
                     for signature in ROUND206_LOW_ROW_BASE_SIGNATURES},
    }


@functools.lru_cache(maxsize=1)
def symbolic_separation_certificates() -> dict:
    graph = base_reverse_graph()
    census = exact_order_thirteen_source_census()
    old_base = old_output_and_seed_batches(13, 4)
    old_by_signature = collections.defaultdict(list)
    for row in old_base:
        old_by_signature[tuple(row["descent_positions"])].append(row["family_code"])
    fiber_sizes = {tuple(row["descent_positions"]): row["actual_global_fiber_size"]
                   for row in census["source_key_fibers"]}
    old_rows = {row["family_code"]: row for row in old_family_invariants()}
    binary = old_rows["binary"]
    def expected_invariants(row: dict) -> tuple:
        return (row["odd_constant_O"], row["even_constant_C"],
                tuple(row["high_tail_above_14"]), tuple(row["full_tail_above_15"]))
    binary_expected = expected_invariants(binary)
    certificates = []
    for key in graph["source_keys"]:
        signature = tuple(key["descent_positions"])
        matches = old_by_signature.get(signature, [])
        invariants = normalized_signature_invariants(13, 4, signature)
        require(not matches and invariants != binary_expected,
                (key["source_key_code"], matches, invariants, binary_expected))
        certificates.append({"source_key_code": key["source_key_code"],
                             "base_high_tail_above_3": key["base_high_tail_above_3"],
                             "base_order_thirteen_old_binary_matches": matches,
                             "complete_area_four_fiber_size_at_base": fiber_sizes[signature],
                             "normalized_base_invariants": {
                                 "O": invariants[0], "C": invariants[1],
                                 "even_tail_above_14": list(invariants[2]),
                                 "full_tail_above_15": list(invariants[3])},
                             "binary_full_invariant_match": invariants == binary_expected,
                             "new_low_even_padding_count": "m",
                             "separated_at_base_by_complete_area_four_decoder": True,
                             "separated_for_positive_k_by_padding_count_or_normalized_invariants": True})
    structured_offsets = {"round203_41_source_keys": -5, "round207_nine_source_keys": -5,
                          "round208_fifty_source_keys": -4, "round209_137_source_keys": -3,
                          "round210_259_source_keys": -2, "round211_320_source_keys": -1,
                          "round205_33_target_keys": -6, "round206_low_row_images": -5}
    require(all(offset != 0 for offset in structured_offsets.values()), structured_offsets)
    output_offsets = {row["family_code"]: row["padding_count_minus_new_m"]
                      for row in old_family_invariants()}
    require([code for code, offset in output_offsets.items() if offset == 0] == ["binary"],
            output_offsets)
    first_three_matches = [row["source_key_code"] for row in certificates
                           if (row["normalized_base_invariants"]["O"],
                               row["normalized_base_invariants"]["C"],
                               tuple(row["normalized_base_invariants"]["even_tail_above_14"])) == binary_expected[:3]]
    require(first_three_matches == ["fs050"], first_three_matches)
    return {"new_key_count": len(certificates),
            "base_old_binary_key_count": 1, "base_old_intersection_count": 0,
            "structured_low_even_count_minus_new_m": structured_offsets,
            "old_output_seed_padding_count_minus_new_m": output_offsets,
            "only_old_family_with_equal_padding_count": "binary",
            "binary_normalized_base_signature": list(binary["normalized_base_signature"]),
            "binary_normalized_invariants": {
                "O": binary_expected[0], "C": binary_expected[1],
                "even_tail_above_14": list(binary_expected[2]),
                "full_tail_above_15": list(binary_expected[3])},
            "new_keys_sharing_binary_first_three_invariants": first_three_matches,
            "new_keys_sharing_all_four_binary_invariants": [],
            "positive_k_rule": (
                "For k>0, low even descents recover the padding rows. The eight structured families "
                "have counts m-1 through m-6, while every old output/seed family except the binary "
                "family has padding count different from m. The binary family has count m, but its "
                "normalized quadruple (O,C,even tail above 14,full tail above 15) is invariant under "
                "order and padding and differs from every one of the 271 new base keys"),
            "base_k_zero_rule": (
                "At k=0 the source area is four and only the unique old binary key is nonempty. It is "
                "the unique Round-193 area-four collision, and the complete decoder excludes it from "
                "all 271 new singleton fibers"),
            "certificates": certificates,
            "all_271_separated_from_every_counted_old_family": True}


def lifted_reverse_replay(n: int, F: tuple[int, ...]) -> dict:
    """Exhaust actual incoming edges and lift all 271 exact base representatives."""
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
        require(target_actual["area"] == 5 + m and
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
            len(actual_edges) == len(expected_edges) == 1304 + 325 * m,
            (n, F, len(actual_edges), len(expected_edges)))
    require(len({row[2] for row in actual_edges}) == 271 + 325 * m, (n, F))
    source_signature_cache = {}
    for target_index, row, source in actual_edges:
        replay, reason = augmented_loss_word(n, source, row)
        if source not in source_signature_cache:
            actual = path_record(source)
            require(actual["area"] == 4 + m, (n, F, source, actual))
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
    require(len(core_signatures) == 271 and len(deletion_signatures) == 320 * m and
            core_signatures.isdisjoint(deletion_signatures) and
            actual_source_signatures == core_signatures | deletion_signatures and
            len(actual_source_signatures) == 271 + 320 * m, (n, F))
    round211_signatures = {generalized_signature(k, signature, H)
                           for H in padding_choices(k, m - 1)
                           for _, signature, _words in ROUND211_SOURCE_FIBERS}
    require(deletion_signatures <= round211_signatures, (n, F))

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
            require(actual["area"] == 4 + m and
                    tuple(actual["descent_positions"]) == signature and
                    path_from_partition(n, root_filter_partition(n, word)) == word,
                    (n, F, fiber["source_key_code"], base_word))
            new_actual_words.add(word)
    require(len(new_actual_signatures) == 271 and len(new_actual_words) == 271 and
            new_actual_signatures == core_signatures, (n, F))
    groups = old_structured_signatures(n, m)
    groups["old_outputs_seeds"] = old_output_and_seed_signatures(n, 4 + m)
    for name, old in groups.items():
        require(new_actual_signatures.isdisjoint(old), (n, F, name, new_actual_signatures & old))
    early_signatures = {tuple(row["descent_positions"])
                        for row in old_output_and_seed_batches(n, 4 + m)
                        if row["family_code"].startswith(("round199_", "round200_"))}
    return {"order": n, "padding_rows": list(F), "padding_size": m,
            "source_area": 4 + m, "target_area": 5 + m,
            "actual_incoming_edge_count": len(actual_edges),
            "distinct_actual_source_word_count": len({row[2] for row in actual_edges}),
            "distinct_actual_source_key_count": len(actual_source_signatures),
            "core_source_key_count": len(core_signatures),
            "padding_deletion_source_key_count": len(deletion_signatures),
            "padding_deletion_sources_belong_to_round211_old_source_keys": True,
            "complete_actual_reverse_classification_at_this_unit": True,
            "all_actual_edges_forward_replayed": True,
            "new_actual_source_key_count": 271, "new_actual_representative_count": 271,
            "new_actual_collision_key_lower_bound": 0,
            "new_actual_key_deficit_lower_bound": 0,
            "old_41_source_signatures_compared": len(groups["old41"]),
            "round207_same_area_source_signatures_compared": len(groups["round207"]),
            "round208_same_area_source_signatures_compared": len(groups["round208"]),
            "round209_same_area_source_signatures_compared": len(groups["round209"]),
            "round210_same_area_source_signatures_compared": len(groups["round210"]),
            "round211_same_area_source_signatures_compared": len(groups["round211"]),
            "round205_same_area_target_signatures_compared": len(groups["round205"]),
            "round206_same_area_low_row_signatures_compared": len(groups["round206"]),
            "old_output_and_seed_signatures_compared": len(groups["old_outputs_seeds"]),
            "round199_200_seed_signatures_compared": len(early_signatures),
            "all_nine_cross_family_separations_hold": True,
            "all_old_batch_symbolic_invariants_replayed": True,
            "reverse_edge_ledger_sha256": sha(sorted(
                [graph["targets"][target_index]["target_code"], row, source]
                for target_index, row, source in actual_edges)),
            "new_actual_representative_set_sha256": sha(sorted(new_actual_words)),
            "new_actual_signature_set_sha256": sha(sorted(map(list, new_actual_signatures))),
            "target_ledger": target_ledger,
            "core_actual_fibers_exact_at_this_unit": n == 13,
            "selected_fibers_use_complete_area_four_decoder_at_base": n == 13,
            "arbitrary_order_saturation_claimed": False}


def lifted_replays() -> list[dict]:
    records = []
    for n in range(13, 19):
        for m in range(4):
            for F in target_padding_choices(n - 13, m):
                records.append(lifted_reverse_replay(n, F))
    # The usual twenty cells have no Round-205/206 comparisons at this lowered area.
    # This minimum six-padding directed cell makes both comparisons nonvacuous.
    records.append(lifted_reverse_replay(25, (0, 2, 4, 6, 8, 10)))
    fields = ("actual_incoming_edge_count", "distinct_actual_source_word_count",
              "distinct_actual_source_key_count", "new_actual_representative_count",
              "old_41_source_signatures_compared",
              "round207_same_area_source_signatures_compared",
              "round208_same_area_source_signatures_compared",
              "round209_same_area_source_signatures_compared",
              "round210_same_area_source_signatures_compared",
              "round211_same_area_source_signatures_compared",
              "round205_same_area_target_signatures_compared",
              "round206_same_area_low_row_signatures_compared",
              "old_output_and_seed_signatures_compared",
              "round199_200_seed_signatures_compared")
    expected = (35184, 13491, 13371, 5691, 451, 99, 2250, 11508, 19166, 14720, 33, 36, 4560, 572)
    totals = {field: sum(row[field] for row in records) for field in fields}
    require(len(records) == 21 and tuple(totals[field] for field in fields) == expected,
            {"cell_count": len(records), "expected": dict(zip(fields, expected)), "actual": totals})
    extra = records[-1]
    require((extra["order"], tuple(extra["padding_rows"])) == (25, (0, 2, 4, 6, 8, 10)) and
            (extra["actual_incoming_edge_count"], extra["distinct_actual_source_word_count"],
             extra["distinct_actual_source_key_count"]) == (3254, 2221, 2191) and
            extra["round205_same_area_target_signatures_compared"] == 33 and
            extra["round206_same_area_low_row_signatures_compared"] == 36, extra)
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


def round210_terminal_source_cell_count(n: int, area: int) -> int:
    """The Round-210 cell count s_(a+1), retained as the immediate predecessor."""
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1, (n, area))
    if area < 6 or n < 2 * area + 1:
        return 0
    return safe_binomial(n - area - 7, area - 6)


def round211_terminal_source_cell_count(n: int, area: int) -> int:
    """The Round-211 cell count s_(a+2), retained as the immediate predecessor."""
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1, (n, area))
    if area < 5 or n < 2 * area + 3:
        return 0
    return safe_binomial(n - area - 8, area - 5)


def terminal_source_cell_count(n: int, area: int) -> int:
    """Round-212 cells: binomial(n-a-9,a-4), safely zero outside range."""
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1, (n, area))
    if area < 4 or n < 2 * area + 5:
        return 0
    return safe_binomial(n - area - 9, area - 4)


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    N = generalized_new_cell_count(n, area)
    r = round208_cell_count(n, area)
    s = round209_cell_count(n, area)
    round210_z = round210_terminal_source_cell_count(n, area)
    round211_z = round211_terminal_source_cell_count(n, area)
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
    round210_collision = round209_collision + 19 * round210_z
    round210_deficit = round209_deficit + 19 * round210_z
    round211_collision = round210_collision + 5 * round211_z
    round211_deficit = round210_deficit + 5 * round211_z
    return {"order": n, "area": area, **bounds, "N": N, "r": r, "s": s,
            "round210_z": round210_z, "round211_z": round211_z, "round212_z": z,
            "round210_collision_key_lower_bound": round210_collision,
            "round210_cardinality_weighted_deficit_lower_bound": round210_deficit,
            "round211_collision_key_lower_bound": round211_collision,
            "round211_cardinality_weighted_deficit_lower_bound": round211_deficit,
            "terminal_source_padding_cell_count": z,
            "terminal_source_cell_equals_round211_z_one_area_later":
                z == round211_terminal_source_cell_count(n, area + 1),
            "terminal_source_cell_equals_s_three_areas_later":
                z == round209_cell_count(n, area + 3),
            "new_actual_source_key_count_lower_bound": 271 * z,
            "new_actual_source_path_count_lower_bound": 271 * z,
            "new_source_collision_key_increment": 0,
            "new_source_deficit_increment": 0,
            "improved_collision_key_lower_bound": round211_collision,
            "improved_cardinality_weighted_deficit_lower_bound": round211_deficit,
            "lower_bound_formula_changed": False,
            "round211_shifted_s_coefficients_unchanged": [5, 5],
            "round210_s_next_coefficients_unchanged": [19, 19],
            "round209_s_coefficients_unchanged": [28, 28],
            "v_coefficients_unchanged": [17, 39],
            "source_v_next_coefficients_unchanged": [35, 60],
            "generalized_N_coefficients_unchanged": [2, 4],
            "round208_r_coefficients_unchanged": [15, 16],
            "base_selected_fibers_are_exact_singletons": True,
            "zero_new_provable_increment_is_not_high_order_collision_freeness": True,
            "actual_fibers_are_lower_bounds_not_saturation_above_the_base": True}


def lower_bound_replays() -> list[dict]:
    records = []
    for n in range(13, 22):
        for area in range(4, 15):
            row = improved_lower_bound(n, area)
            require(row["round212_z"] == len(target_padding_choices(n - 13, area - 4)) and
                    row["round212_z"] == round211_terminal_source_cell_count(n, area + 1) and
                    row["round212_z"] == round209_cell_count(n, area + 3) and
                    row["round211_z"] == (len(target_padding_choices(n - 13, area - 5))
                                          if area >= 5 else 0) and
                    row["round211_z"] == round209_cell_count(n, area + 2) and
                    row["round210_z"] == (len(target_padding_choices(n - 13, area - 6))
                                          if area >= 6 else 0) and
                    row["round210_z"] == round209_cell_count(n, area + 1) and
                    row["s"] == (len(target_padding_choices(n - 13, area - 7))
                                 if area >= 7 else 0) and
                    row["r"] == (len(target_padding_choices(n - 13, area - 8))
                                 if area >= 8 else 0) and
                    row["w"] == (len(target_padding_choices(n - 13, area - 9))
                                 if area >= 9 else 0) and
                    row["v"] == (len(target_padding_choices(n - 13, area - 10))
                                 if area >= 10 else 0) and
                    row["N"] == generalized_new_cell_count(n, area) and
                    row["improved_collision_key_lower_bound"] == row["round211_collision_key_lower_bound"] and
                    row["improved_cardinality_weighted_deficit_lower_bound"] ==
                        row["round211_cardinality_weighted_deficit_lower_bound"],
                    (n, area, row))
            records.append(row)
    require(len(records) == 99, len(records))
    expected_examples = {
        (13, 4): (1, 1), (14, 4): (1, 1), (15, 4): (1, 1),
        (13, 5): (12, 12), (14, 5): (13, 13), (15, 5): (14, 14),
        (15, 6): (53, 54), (16, 6): (66, 67), (17, 7): (181, 188),
        (13, 6): (35, 36), (14, 6): (41, 42), (15, 7): (87, 92),
        (16, 7): (128, 134), (17, 8): (204, 222), (13, 7): (41, 44),
        (15, 8): (65, 74), (13, 9): (38, 70), (13, 10): (18, 43),
        (14, 10): (22, 54),
    }
    for (n, area), expected in expected_examples.items():
        row = improved_lower_bound(n, area)
        previous_pair = (row["round211_collision_key_lower_bound"],
                         row["round211_cardinality_weighted_deficit_lower_bound"])
        actual = (row["improved_collision_key_lower_bound"],
                  row["improved_cardinality_weighted_deficit_lower_bound"])
        require(previous_pair == expected and actual == expected,
                (n, area, previous_pair, actual, expected))
    # The lower bound is not confused with the complete area-four census.
    require((area_four_collision_class_count(13),
             area_four_path_count(13) - area_four_key_count(13)) == (1, 1),
            "complete area-four census, not a new bound increment")
    require(improved_lower_bound(13, 5)["improved_collision_key_lower_bound"] == 12 and
            12 != 18 and EXPECTED_AREA_FOUR_ORDER_THIRTEEN == (848, 847, 1, 1),
            "the exact area-five deficit 18 remains separate from its 12/12 lower bound")
    return records


def arbitrary_order_theorem() -> dict:
    return {
        "base_complete_reverse_graph": (
            "Apply reduced_loss_word at every row of the 325 Round-211 actual target words. There "
            "are exactly 1304 legal edges, 271 distinct source words and 271 source keys fs001 through "
            "fs271 in full-signature order. Every edge is forward replayed. The indegree histogram for "
            "2,3,5 is 9,147,169; constructed collisions and deficit are both zero"),
        "strict_partition_reverse_lemma": (
            "Write k=n-13 and let F be nonadjacent in {0,...,k-2}, m=|F|. Suspension prepends "
            "2n-1,2n-3,...,27 and padding subtracts one at each row of F. At a low row outside F the "
            "loss is zero. At r in F reduction uniquely restores that staircase part and gives the "
            "same target with padding F minus {r}. At core row k+r all legality conditions are those "
            "of the base row r; the preceding part 27 adds no restriction because every legal base "
            "candidate has first part at most 25"),
        "arbitrary_order_complete_incoming_classification": (
            "Each lifted target has its base indegree plus m. The 325 targets have 1304+325m edges and "
            "271+325m distinct source words. Core sources retain 271 keys. Each deleted padding row "
            "gives 325 words in the 320 old Round-211 keys, hence 320 keys per row. Core keys have m "
            "low even descents and deletion keys have m-1, so the explicit incoming source-key total "
            "is 271+320m. Deletion sources add no global increment"),
        "complete_area_four_terminal_fibers": (
            "At order thirteen the proved four-family area-four decoder, not a new path enumeration, "
            "decodes every one of the 271 source signatures. Every selected fiber is an exact singleton "
            "and equals its constructed source word. Family counts are 216 four-corner, 27 two-one-one, "
            "27 one-two-one and one terminal-three-one. The full area-four order-thirteen classification "
            "has 848 paths, 847 keys, one collision class and deficit one"),
        "unique_collision_not_hit": (
            "The unique area-four collision at order thirteen is precisely the old propagated binary "
            "key. It is absent from all 271 new keys. Consequently the exact selected source census has "
            "271 words, zero collision keys and zero deficit; this is a base-order statement"),
        "actual_representative_lifting": (
            "Lift all 271 exact base representatives by the same F. Suspension and padding preserve "
            "area, distinct words and complete descent keys. Low even descents recover F and the 271 "
            "pairwise distinct base tails above three distinguish keys within each cell. Each cell "
            "therefore has at least 271 keys and 271 paths. Above the base no singleton or fiber "
            "saturation assertion is made, and additional actual words are not excluded"),
        "nine_family_separations": (
            "At source area 4+m, Round-203 and Round-207 use m-5 paddings, Round-208 uses m-4, "
            "Round-209 uses m-3, Round-210 uses m-2, Round-211 uses m-1, Round-205 uses m-6, and "
            "Round-206 low-row images have m-5 low even descents. All differ from the new core count m. "
            "Among the seventeen old output/seed families only the binary family has padding count m"),
        "binary_normalized_invariant_separation": (
            "For the old binary family and every new core key, the normalized quadruple consisting of "
            "odd constant O, even constant C, even positions above 14 and all positions above 15 is "
            "independent of order and padding. Binary padding can alter normalized odd positions only "
            "through 15 and even positions only through 14. The old binary quadruple is "
            "(10,1,(18),(18,21,25)). Only fs050 shares its first three components, and its full tail "
            "above 15 is different. Thus all 271 are separated for k>0; direct base decoding handles k=0"),
        "unchanged_lower_bound": (
            "Let z_a(n)=binomial(n-a-9,a-4), with safe binomial conventions, a>=4 and n>=2a+5. Each "
            "of these z cells supplies at least 271 known keys and 271 representatives, but its proved "
            "collision-key and deficit increments are both zero. Hence no new term is added: the final "
            "c_a(n) and P_a(n)-K_a(n) lower bounds are exactly the Round-211 formulas, including "
            "28*s_a+19*s_(a+1)+5*s_(a+2). In particular n=13,a=4 remains 1/1, n=13,a=5 remains 12/12, "
            "n=15,a=6 remains 53/54 and n=17,a=7 remains 181/188"),
        "finite_replay_scope": (
            "Twenty ordinary cells plus the directed cell (25,(0,2,4,6,8,10)) replay 35184 actual edges, "
            "13491 distinct source words, 13371 explicit source keys and 5691 new representative lifts. "
            "The extra cell is the minimum six-padding cell used to make the Round-205 and Round-206 "
            "comparisons nonzero (33 and 36). Finite replay supports but does not replace the proof"),
        "scope_boundary": (
            "Only the 325 explicit targets have their arbitrary-order one-step incoming edges completely "
            "classified. Exact 271-word singleton source fibers are proved at order thirteen through the "
            "complete area-four decoder. Zero new lower-bound increment is not a claim of high-order "
            "collision-freeness. No arbitrary-order source or target fiber saturation, natural area "
            "partner, actual individual second exponent, saved-target identity, complete target "
            "decomposition, or solution of the original problem is asserted"),
    }


def metadata() -> dict:
    return {"round": 212, "section": 218, "date": "2026-12-09",
            "title": "面积四源纤维逆向输运与零新增下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": (
                "all one-step strict-partition reverse edges of 325 Round-211 representatives and "
                "the proved complete four-family area-four decoder of their 271 source keys"),
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round211_witness_sha256": "ed98411b6deb88f9848b82942506b20556b348c70abc64c8cc968870f8cbd391",
            "round210_witness_sha256": "c7ebdc2775a6b52b8d18cacb82dcdc85c6977615fb414a7e9e9a15f5614a9b37",
            "round209_witness_sha256": "3372144ff3243385c0a91721afb2a229b914f1c2367e722a941e5e25bee08c44",
            "round208_witness_sha256": "db2e6172c533bf03daff98c91b6d5abe5da36a97c564188ee123dca13db8c976",
            "round207_witness_sha256": "ddc8a7c8e762f08da08b6a1aaad398e15cd7a32b5db29bccb5e92c1be1dcbda5",
            "round193_witness_sha256": "5d6e63a8859535fc282c4791ef86839507ec107b4ae8154f2064bf462f341a46"}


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
            "unchanged_lower_bound_replays": bounds,
            "high_order_formula_replays": high,
            "summary": {
                "round211_actual_target_word_count": 325,
                "round211_actual_target_key_count": 320,
                "base_incoming_edge_count": 1304, "base_distinct_source_word_count": 271,
                "base_source_key_count": 271, "base_constructed_collision_key_count": 0,
                "base_constructed_key_deficit": 0,
                "base_indegree_histogram": {"2": 9, "3": 147, "5": 169},
                "area_four_complete_path_count_at_order_thirteen": 848,
                "area_four_complete_key_count_at_order_thirteen": 847,
                "area_four_complete_collision_class_count_at_order_thirteen": 1,
                "area_four_complete_key_deficit_at_order_thirteen": 1,
                "source_actual_word_count": 271, "source_actual_collision_key_count": 0,
                "source_actual_key_deficit": 0, "additional_actual_source_word_count": 0,
                "source_actual_fiber_histogram": {"1": 271},
                "source_family_counts": EXPECTED_BASE_SOURCE_FAMILY_COUNTS,
                "unique_area_four_collision_absent_from_selected_sources": True,
                "base_old_binary_intersection_count": 0,
                "lifted_replay_count": len(replays),
                "lifted_actual_incoming_edge_count": sum(row["actual_incoming_edge_count"] for row in replays),
                "lifted_distinct_source_word_count": sum(row["distinct_actual_source_word_count"] for row in replays),
                "lifted_explicit_source_key_count": sum(row["distinct_actual_source_key_count"] for row in replays),
                "lifted_new_actual_representative_count": sum(row["new_actual_representative_count"] for row in replays),
                "old_41_source_signatures_compared": sum(row["old_41_source_signatures_compared"] for row in replays),
                "round207_source_signatures_compared": sum(row["round207_same_area_source_signatures_compared"] for row in replays),
                "round208_source_signatures_compared": sum(row["round208_same_area_source_signatures_compared"] for row in replays),
                "round209_source_signatures_compared": sum(row["round209_same_area_source_signatures_compared"] for row in replays),
                "round210_source_signatures_compared": sum(row["round210_same_area_source_signatures_compared"] for row in replays),
                "round211_source_signatures_compared": sum(row["round211_same_area_source_signatures_compared"] for row in replays),
                "round205_target_signatures_compared": sum(row["round205_same_area_target_signatures_compared"] for row in replays),
                "round206_low_row_signatures_compared": sum(row["round206_same_area_low_row_signatures_compared"] for row in replays),
                "old_output_and_seed_signatures_compared": sum(row["old_output_and_seed_signatures_compared"] for row in replays),
                "round199_200_seed_signatures_compared": sum(row["round199_200_seed_signatures_compared"] for row in replays),
                "lower_bound_replay_count": len(bounds), "high_order_formula_replay_count": len(high),
                "new_collision_key_lower_bound_increment": 0,
                "new_deficit_lower_bound_increment": 0,
                "round211_s_two_coefficients_unchanged": [5, 5],
                "round210_s_next_coefficients_unchanged": [19, 19],
                "round209_s_coefficients_unchanged": [28, 28],
                "v_coefficients_unchanged": [17, 39], "source_v_next_coefficients_unchanged": [35, 60],
                "N_coefficients_unchanged": [2, 4], "round208_r_coefficients_unchanged": [15, 16],
                "order_thirteen_area_four_bounds": [1, 1],
                "order_thirteen_area_five_bounds": [12, 12],
                "order_fourteen_area_five_bounds": [13, 13],
                "order_fifteen_area_six_bounds": [53, 54],
                "order_sixteen_area_six_bounds": [66, 67],
                "order_seventeen_area_seven_bounds": [181, 188],
                "order_thirteen_area_six_bounds": [35, 36],
                "order_fifteen_area_seven_bounds": [87, 92],
                "order_seventeen_area_eight_bounds": [204, 222],
                "order_thirteen_area_seven_bounds": [41, 44],
                "order_fifteen_area_eight_bounds": [65, 74],
                "order_thirteen_area_nine_bounds": [38, 70],
                "order_thirteen_area_ten_bounds": [18, 43],
                "order_fourteen_area_ten_bounds": [22, 54],
                "325_targets_all_single_step_incoming_sources_classified_arbitrary_order": True,
                "order_thirteen_271_source_fibers_completely_decoded": True,
                "arbitrary_order_271_source_fibers_saturated": False,
                "general_actual_target_saturation_claimed": False,
                "area_four_arbitrary_order_classification_newly_claimed": False,
                "lower_bound_formula_changed": False,
                "zero_increment_means_high_order_collision_freeness": False,
                "saved_target_coefficients_used": False, "solver_used": False,
                "natural_area_partner_constructed": False, "natural_area_partner_excluded": False,
                "actual_individual_second_exponent_identified": False,
                "arbitrary_order_saved_target_proved": False,
                "complete_target_decomposition_constructed": False,
                "original_problem_solved": False,
            }}



if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
