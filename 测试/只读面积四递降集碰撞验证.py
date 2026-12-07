#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 193 formal witness.

No project module or repository file is imported or read.  Shifted-ballot
enumeration, area, tableau descents, strict diagrams, inverse words, all four
families, the 00101 decoder, censuses, and every JSON field are rebuilt here.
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


def area_four_records(n: int, check_strict_inverse: bool = True) -> list[dict]:
    validate_order(n)
    records = [four_corner_record(n, rows, check_strict_inverse)
               for rows in itertools.combinations(range(n), 4)]
    records.extend(a_record(n, i, k, check_strict_inverse)
                   for i in range(max(0, n - 2)) for k in range(i + 2, n))
    records.extend(b_record(n, i, j, check_strict_inverse)
                   for i in range(max(0, n - 2)) for j in range(i + 1, n - 1))
    if n >= 2:
        records.append(terminal_record(n, check_strict_inverse))
    records.sort(key=lambda row: row["word"])
    expected_count = area_four_path_count(n)
    require(len(records) == expected_count, (n, len(records), expected_count))
    require(len({row["word"] for row in records}) == expected_count, n)
    actual_collisions = collision_classes(records)
    expected_collisions = ([] if n < 5 else
                           [collision_pair_record(n)["collision_class"]])
    require(actual_collisions == expected_collisions, (n, actual_collisions, expected_collisions))
    require(len({tuple(row["descent_positions"]) for row in records}) ==
            area_four_key_count(n), n)
    return records


def formula_replay(n: int) -> dict:
    records = area_four_records(n)
    collisions = collision_classes(records)
    counts = {family: sum(row["family"] == family for row in records)
              for family in ("four_corners", "two_one_one", "one_two_one",
                             "terminal_three_one")}
    require(counts == {"four_corners": math.comb(n, 4),
                       "two_one_one": math.comb(n - 1, 2),
                       "one_two_one": math.comb(n - 1, 2),
                       "terminal_three_one": int(n >= 2)}, (n, counts))
    return {
        "order": n, "family_counts": counts,
        "area_four_path_count": len(records),
        "area_four_key_count": len(records) - len(collisions),
        "collision_class_count": len(collisions), "collision_classes": collisions,
        "records": records,
        "closed_form_replay_not_full_path_enumeration": True,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def census_order(n: int) -> dict:
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    paths = [path_record(word) for word in shifted_ballot_words(n)]
    require(len(paths) == math.comb(2 * n, n), n)
    actual = [row for row in paths if row["area"] == 4]
    for row in actual:
        row["strict_partition"] = list(root_filter_partition(n, row["word"]))
    expected = area_four_records(n)
    require([coordinate_record(row) for row in actual] ==
            [coordinate_record(row) for row in expected], (n, actual, expected))
    collisions = collision_classes(actual)
    expected_collisions = [] if n < 5 else [collision_pair_record(n)["collision_class"]]
    require(collisions == expected_collisions, (n, collisions, expected_collisions))
    require(len(actual) == EXPECTED_AREA_FOUR_COUNTS[n] == area_four_path_count(n),
            (n, len(actual)))
    return {
        "order": n, "all_paths_checked": len(paths),
        "area_four_path_count": len(actual),
        "area_four_key_count": len(actual) - len(collisions),
        "area_four_collision_class_count": len(collisions),
        "area_four_collision_classes": collisions, "area_four_records": actual,
        "matches_complete_closed_form_classification": True,
        "exhaustive_for_this_order_only": True,
    }


def high_order_boundary_replay(n: int) -> dict:
    validate_order(n, 5)
    quadruples = sorted({(0, 1, 2, 3), (0, 1, 2, n - 1),
                         (0, n - 3, n - 2, n - 1),
                         (n - 4, n - 3, n - 2, n - 1)})
    a_parameters = sorted({(0, 2), (0, 4), (0, n - 1), (n - 3, n - 1)})
    b_parameters = sorted({(0, 1), (0, n - 2), (n // 2, n // 2 + 1),
                           (n - 5, n - 4), (n - 5, n - 2)})
    records = [four_corner_record(n, rows, False) for rows in quadruples]
    records.extend(a_record(n, i, k, False) for i, k in a_parameters)
    records.extend(b_record(n, i, j, False) for i, j in b_parameters)
    records.append(terminal_record(n, False))
    records.sort(key=lambda row: row["word"])
    require(len(records) == 14 and len({row["word"] for row in records}) == 14, n)
    require(all(row["area"] == 4 and not row["strict_inverse_checked"]
                for row in records), n)
    collisions = collision_classes(records)
    require(collisions == [collision_pair_record(n)["collision_class"]], (n, collisions))
    return {
        "order": n, "arithmetic_area_four_path_count": area_four_path_count(n),
        "arithmetic_area_four_key_count": area_four_key_count(n),
        "representatives": records, "representative_collision_classes": collisions,
        "full_fiber_enumerated": False,
        "strict_partition_bijection_replayed_at_this_order": False,
    }


def metadata() -> dict:
    return {
        "round": 193, "section": 199, "date": "2026-12-07",
        "title": "Exact arbitrary-order area-four full-descent-set collisions",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=4",
        "independent_structure_source": (
            "shifted-staircase loss compositions, maximal-run corner words, explicit "
            "(2,1,1)/(1,2,1) blocks, and a 0-1 code on odd descent positions; "
            "independently replayed using only the standard library"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "complete_strict_diagram_classification": (
            "Write beta_i=delta_(n,i)-mu_i with sum(beta_i)=4.  On adjacent original "
            "rows not yet in the zero tail, strictness is beta_i<=beta_(i+1)+1; once "
            "a part is zero, all later parts are zero.  The legal types are exactly "
            "(1,1,1,1) on any four rows; (2,1,1) on rows i,i+1,k with k>=i+2; "
            "(1,2,1) on rows i,j,j+1 with i<j<=n-2; and terminal (3,1), which erases "
            "the last two rows.  All other compositions fail strictness, positivity, "
            "or the terminal condition.  The path count is C(n,4)+2C(n-1,2)+1_(n>=2)."
        ),
        "four_corner_and_A_inverses": (
            "Four-corner paths have three or four even descents, given by 2r+2 for "
            "each nonterminal deleted row, and are decoded by the run lemma.  A_(n,i,k) "
            "has Des=O(1,2i-1) union {2i+3} union O(2i+7,2k-1) union E_k union "
            "O(2k+5,2n-1), where E_k={2k+2} if k<n-1 and is empty otherwise.  A "
            "nonterminal even descent recovers k and the first missing odd position "
            "2i+1 recovers i; in the terminal case k=n-1 is forced."
        ),
        "B_signature_and_code": (
            "B_(n,i,j) has Des=O(1,2i-1) union {2i+2} union O(2i+5,2j-1) union "
            "{2j+3} union O(2j+7,2n-1).  Its unique even descent recovers i.  Put "
            "L=n-i, d=j-i and read membership at p_r=2i+2r+1 for 0<=r<L.  The code "
            "starts 00, has ones at 2<=r<d and r=d+1 and r>=d+3, and zeros at r=d "
            "and r=d+2 whenever those positions exist.  Thus 1<=d<=L-2 and L>=3."
        ),
        "unique_00101_collision": (
            "For a nonterminal B path, d<=L-3 and max zero position is d+2, so d is "
            "unique.  The terminal code has d=L-2.  Equality with a nonterminal code "
            "first forces d'=L-4: if d'=L-3 the nonterminal code ends in 0 while the "
            "terminal code ends in 1; otherwise the largest zero positions give the "
            "equation.  If d'>=2 the nonterminal code has four zeros but the terminal "
            "code has three.  Hence d'=1 and L=5, and both codes are 00101.  Therefore "
            "the sole equality is B_(n,i,i+1) with B_(n,i,i+3), i=n-5 and i+3=n-2."
        ),
        "cross_family_exclusion": (
            "Even-descent counts separate four-corner paths (3 or 4), B paths (1), "
            "and terminal A/T paths (0).  If nonterminal A meets B, equality of their "
            "unique even positions forces i_B=k, while the first odd gap forces i_A=i_B, "
            "contradicting i_A<=k-2.  T_n=(NE)^(n-2)NNNN has Des=O(1,2n-5); equality "
            "with terminal A would force i=n-2, contradicting i<=n-3.  No other family "
            "or cross-family collision remains."
        ),
        "exact_collision_conclusion": (
            "For every n>=5 the area-four fiber has exactly one collision class, of "
            "size two; for n<=4 it has none.  Its two words are (NE)^(n-5)NNENNEEENE "
            "and (NE)^(n-5)NNEENENNNE.  Consequently the number of distinct area-four "
            "keys is C(n,4)+2C(n-1,2)+1_(n>=2)-1_(n>=5)."
        ),
        "area_four_path_count": "C(n,4)+2C(n-1,2)+1_(n>=2)",
        "area_four_key_count": "C(n,4)+2C(n-1,2)+1_(n>=2)-1_(n>=5)",
        "areas_proved_complete_at_every_order": [0, 1, 2, 3],
        "area_four_exactly_classified_at_every_order": True,
        "area_four_complete_at_every_order": False,
        "global_key_injective_claimed": False,
        "global_collision_classification_claimed": False,
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "partner_excluded": False, "partner_constructed": False,
        "saved_target_used": False, "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [census_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    collisions = [collision_pair_record(n) for n in COLLISION_REPLAY_ORDERS]
    high = [high_order_boundary_replay(n) for n in HIGH_ORDER_REPLAY_ORDERS]
    require(sum(row["all_paths_checked"] for row in finite) == 17576, finite)
    require(sum(row["area_four_path_count"] for row in finite) == 245, finite)
    require(sum(row["area_four_collision_class_count"] for row in finite) == 4, finite)
    require([row["area_four_path_count"] for row in finite] ==
            [EXPECTED_AREA_FOUR_COUNTS[n] for n in range(1, 9)], finite)
    require(sum(row["area_four_path_count"] for row in formulas) == 6926, formulas)
    require(sum(row["collision_class_count"] for row in formulas) == 9, formulas)
    require(sum(len(row["representatives"]) for row in high) == 28, high)
    require([row["arithmetic_area_four_path_count"] for row in high] ==
            [232653, 41418121753], high)
    require([row["arithmetic_area_four_key_count"] for row in high] ==
            [232652, 41418121752], high)
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_area_four_censuses": finite,
        "closed_form_area_four_replays": formulas,
        "closed_form_collision_replays": collisions,
        "high_order_boundary_replays": high,
        "summary": {
            "areas_with_arbitrary_order_descent_set_completeness": [0, 1, 2, 3],
            "area_four_count_formula": "C(n,4)+2C(n-1,2)+1_(n>=2)",
            "area_four_key_formula": "C(n,4)+2C(n-1,2)+1_(n>=2)-1_(n>=5)",
            "area_four_collision_classes_for_n_at_most_four": 0,
            "area_four_collision_classes_for_each_n_at_least_five": 1,
            "area_four_unique_collision_fiber_size": 2,
            "area_four_unique_collision_code": "00101",
            "global_key_injective_claimed": False,
            "global_collision_classification_claimed": False,
            "area_four_collision_is_partner_nonexistence_proof": False,
            "other_area_four_paths_are_partner_existence_proof": False,
            "partner_constructed": False, "partner_excluded": False,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "all_paths_checked_per_order_sum": 17576,
            "finite_area_four_records": 245,
            "finite_area_four_collision_classes": 4,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_area_four_records": 6926,
            "closed_form_collision_replay_orders": list(COLLISION_REPLAY_ORDERS),
            "closed_form_collision_replay_records": 22,
            "high_order_replay_orders": list(HIGH_ORDER_REPLAY_ORDERS),
            "high_order_explicit_representatives": 28,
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
                "The complete loss-composition classification, explicit signatures, "
                "0-1 code argument, and cross-family parity/gap exclusions prove the "
                "result at every order.  No finite enumeration is a logical premise."
            ),
            "finite_census": (
                "Orders one through eight enumerate 17576 paths in total and 245 "
                "area-four paths.  There are no collisions through order four and one "
                "two-path class at each order five through eight.  These are finite facts."
            ),
            "closed_form_and_high_order_replay": (
                "The 6926 closed-form records, 22 collision-pair records, and 28 "
                "high-order representatives replay proved formulas.  Orders 50 and "
                "1000 use explicit representatives only; their full area-four fibers "
                "are not enumerated."
            ),
            "global_boundary": (
                "This theorem classifies only area four.  Round 191 also found area-five "
                "and area-eight collisions, and higher-order collision lists are not "
                "claimed exhaustive.  Global noninjectivity from order five is unchanged."
            ),
            "partner_meaning": (
                "The collision identifies a precise loss of information in this one key; "
                "it does not exclude every natural area partner.  Unique decoding of all "
                "other area-four paths likewise does not construct a natural partner or "
                "prove preservation of the saved target."
            ),
            "original_problem": (
                "No natural area partner, actual individual second exponent, "
                "arbitrary-order saved target, or complete target decomposition is "
                "obtained.  The original problem remains unsolved."
            ),
        },
    }


if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
