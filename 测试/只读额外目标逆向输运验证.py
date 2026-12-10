"""Read-only standard-library replay of the Round 207 formal witness.

No project module or repository file is imported or read.  Path enumeration,
area, descents, strict partitions, loss reduction and augmentation are rebuilt
independently.  Normal and optimized runs emit identical canonical bytes.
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


# Identical mathematical body, with independent primitives above.
EXTRA_TARGET_SPECS = (
    ("extra-A", "ot05", "NENENNEENENENNNEEENENNNENN"),
    ("extra-B", "ot05", "NENENNEENENENNNEENNEENNEEE"),
    ("extra-C", "ot22", "NENENNENNEEENENENNNEENNEEE"),
)
EXPECTED_NEW_SOURCE_SIGNATURES = (
    (1, 3, 5, 7, 9, 11, 15, 19, 23),
    (1, 3, 5, 9, 13, 15, 19, 23),
    (1, 3, 6, 8, 10, 13, 15, 19, 23),
    (1, 3, 6, 9, 11, 14, 16, 19, 23),
    (1, 3, 6, 9, 11, 15, 18, 20, 23),
    (1, 3, 6, 9, 11, 15, 19, 22, 24),
    (1, 3, 6, 9, 11, 15, 19, 23, 25),
    (1, 3, 6, 9, 13, 15, 18, 20, 23),
    (1, 3, 6, 9, 13, 15, 19, 22, 24),
)
EXPECTED_EXTRA_ACTUAL_SOURCE_WORDS = {
    "xs05": ("NENENNENNENEEENENNENEENENN",),
    "xs07": ("NENENNENNENEEENENNNEEENENE",),
    "xs08": ("NENENNEENENNNENEENENEENENN",),
    "xs09": ("NENENNEENENNNENEEENENNENEN",),
}
EXPECTED_AREA_NINE_HISTOGRAM = ((1, 12621), (2, 1784), (3, 226), (4, 32), (5, 6))
EXPECTED_ORDER_THIRTEEN_PATH_COUNT = 10400600
EXPECTED_AREA_NINE_PATH_COUNT = 17025
EXPECTED_AREA_NINE_KEY_COUNT = 14669
ROUND205_TARGET_BASE_SIGNATURES = (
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
ROUND206_LOW_ROW_BASE_SIGNATURES = (
    (1, 3, 6, 9, 12, 15, 19, 21, 23),
    (1, 3, 6, 9, 12, 15, 19, 23),
    (1, 3, 6, 9, 12, 15, 17, 19, 23),
)
OLD_SOURCE_KEYS_41 = (
    ("sk00", (1, 3, 5, 7, 9, 12, 15, 19, 22)),
    ("sk01", (1, 3, 5, 7, 9, 13, 17, 21, 25)),
    ("sk02", (1, 3, 5, 7, 10, 13, 16, 19, 22, 25)),
    ("sk03", (1, 3, 5, 9, 12, 15, 19, 22)),
    ("sk04", (1, 3, 5, 9, 13, 17, 21, 25)),
    ("sk05", (1, 3, 6, 8, 10, 12, 15, 19, 22)),
    ("sk06", (1, 3, 6, 8, 10, 13, 17, 21, 25)),
    ("sk07", (1, 3, 6, 9, 11, 13, 15, 19, 22)),
    ("sk08", (1, 3, 6, 9, 11, 15, 19, 22)),
    ("sk09", (1, 3, 6, 9, 12, 14, 16, 19, 22)),
    ("sk10", (1, 3, 6, 9, 12, 14, 17, 21, 25)),
    ("sk11", (1, 3, 6, 9, 12, 15, 18, 20, 22)),
    ("sk12", (1, 3, 6, 9, 12, 15, 18, 22)),
    ("sk13", (1, 3, 6, 9, 12, 15, 19)),
    ("sk14", (1, 3, 6, 9, 12, 15, 19, 21)),
    ("sk15", (1, 3, 6, 9, 12, 15, 19, 21, 23)),
    ("sk16", (1, 3, 6, 9, 12, 15, 19, 22, 25)),
    ("sk17", (1, 3, 6, 9, 12, 15, 19, 23)),
    ("sk18", (1, 3, 6, 9, 13, 15, 19, 22)),
    ("sk19", (1, 3, 6, 9, 13, 16, 18, 21, 25)),
    ("sk20", (1, 3, 6, 9, 13, 17, 20, 22, 25)),
    ("sk21", (1, 3, 6, 9, 13, 17, 21, 24)),
    ("sk22", (1, 3, 6, 9, 15, 19, 22)),
    ("sk23", (1, 3, 7, 10, 13, 16, 19, 22, 25)),
    ("sk24", (1, 4, 6, 8, 10, 13, 16, 19, 22, 25)),
    ("sk25", (1, 4, 7, 9, 11, 13, 16, 19, 22, 25)),
    ("sk26", (1, 4, 7, 9, 13, 16, 19, 22, 25)),
    ("sk27", (1, 4, 7, 10, 12, 14, 16, 19, 22, 25)),
    ("sk28", (1, 4, 7, 10, 13, 15, 17, 19, 22, 25)),
    ("sk29", (1, 4, 7, 10, 13, 15, 19, 22, 25)),
    ("sk30", (1, 4, 7, 10, 13, 16, 18, 20, 22, 25)),
    ("sk31", (1, 4, 7, 10, 13, 16, 19, 21, 23, 25)),
    ("sk32", (1, 4, 7, 10, 13, 16, 19, 21, 25)),
    ("sk33", (1, 4, 7, 10, 13, 16, 19, 22, 24)),
    ("sk34", (1, 4, 7, 10, 13, 16, 19, 23, 25)),
    ("sk35", (1, 4, 7, 10, 13, 16, 19, 25)),
    ("sk36", (1, 4, 7, 10, 13, 17, 19, 22, 25)),
    ("sk37", (1, 4, 7, 10, 13, 19, 22, 25)),
    ("sk38", (1, 4, 7, 11, 13, 16, 19, 22, 25)),
    ("sk39", (1, 4, 7, 13, 16, 19, 22, 25)),
    ("satellite_singleton", (1, 3, 6, 9, 12, 15, 17, 19, 23)),
)
OLD_FAMILY_ROWS = (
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
)
OLD_CANDIDATE_BASE_SIGNATURES = {
    "three_heavy_output": (1, 3, 6, 9, 13, 17, 21, 25),
    "three_heavy_near_seed": (1, 3, 5, 9, 13, 17, 21, 25),
    "three_heavy_far_seed": (1, 3, 5, 7, 9, 13, 17, 21, 25),
}
HIGH_ORDER_CASES = (
    (50, (9, 10, 11, 12, 13, 20, 25)),
    (1000, (9, 10, 11, 12, 13, 25, 100)),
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


def source_base_invariants(positions: tuple[int, ...]) -> dict:
    odd = sum(position % 2 for position in positions)
    even = [position for position in positions if position % 2 == 0]
    return {"odd_constant_O": odd, "even_constant_C": len(even),
            "high_tail_above_14": [position for position in even if position > 14],
            "medium_tail_above_2": [position for position in even if position > 2]}


def old_family_invariants() -> list[dict]:
    return [{"family_code": code, "odd_constant_O": odd, "even_constant_C": even,
             "high_tail_above_14": list(high),
             "medium_tail_above_2": list(medium) if medium is not None else None,
             "maximum_padding_even_offset": maximum}
            for code, odd, even, high, medium, maximum in OLD_FAMILY_ROWS]


def reachable_low_row_G(k: int, m: int) -> list[tuple[int, ...]]:
    """All unordered G=F union {r} in Round 206, without using ordered pairs as keys."""
    require(type(k) is int and k >= 0 and type(m) is int and m >= 0, (k, m))
    grouped = set()
    for F in target_padding_choices(k, m):
        for r in range(k):
            if r not in F:
                grouped.add(tuple(sorted(F + (r,))))
    return sorted(grouped)


@functools.lru_cache(maxsize=1)
def base_reverse_graph() -> dict:
    targets = []
    for target_code, target_key_code, word in EXTRA_TARGET_SPECS:
        actual = path_record(word)
        partition, losses = strict_losses(13, word)
        require(actual["area"] == 10 and path_from_partition(13, partition) == word, word)
        targets.append({"target_code": target_code, "target_key_code": target_key_code,
                        "word": word, "area": 10,
                        "descent_positions": actual["descent_positions"],
                        "strict_partition": list(partition),
                        "nonzero_losses": [[row, loss] for row, loss in enumerate(losses) if loss]})
    old_by_signature = {signature: code for code, signature in OLD_SOURCE_KEYS_41}
    require(len(old_by_signature) == 41, "old source keys are not distinct")
    raw_edges = []
    for target_index, target in enumerate(targets):
        for row in range(13):
            source = reduced_loss_word(13, target["word"], row)
            if source is None:
                continue
            actual = path_record(source)
            signature = tuple(actual["descent_positions"])
            require(actual["area"] == 9, (target, row, source, actual))
            replay, reason = augmented_loss_word(13, source, row)
            require(reason == "legal" and replay == target["word"],
                    (target["target_code"], row, reason))
            raw_edges.append({"target_index": target_index, "target_code": target["target_code"],
                              "target_key_code": target["target_key_code"], "row": row,
                              "source_word": source, "source_area": 9,
                              "source_signature": list(signature),
                              "source_strict_partition": list(root_filter_partition(13, source)),
                              "old_source_key_code": old_by_signature.get(signature)})
    require(len(raw_edges) == 12 and len({row["source_word"] for row in raw_edges}) == 12,
            raw_edges)
    new_signatures = tuple(sorted({tuple(row["source_signature"]) for row in raw_edges
                                   if row["old_source_key_code"] is None}))
    require(new_signatures == EXPECTED_NEW_SOURCE_SIGNATURES, new_signatures)
    code_by_signature = {signature: f"xs{index:02d}"
                         for index, signature in enumerate(new_signatures, 1)}
    for edge in raw_edges:
        signature = tuple(edge["source_signature"])
        edge["source_key_code"] = edge["old_source_key_code"] or code_by_signature[signature]
        edge["edge_code"] = edge["target_code"] + f":row{edge['row']:02d}"
        edge["is_new_source_key"] = edge["old_source_key_code"] is None
    require([row["row"] for row in raw_edges] == [2, 6, 10, 11, 2, 6, 8, 10, 2, 3, 8, 10],
            raw_edges)
    require(sum(row["old_source_key_code"] == "sk08" for row in raw_edges) == 1 and
            sum(row["old_source_key_code"] is not None for row in raw_edges) == 1, raw_edges)
    new_keys = []
    for signature in new_signatures:
        code = code_by_signature[signature]
        incident = [row for row in raw_edges if row["source_key_code"] == code]
        words = sorted({row["source_word"] for row in incident})
        new_keys.append({"source_key_code": code, "descent_positions": list(signature),
                         "base_high_tail_above_3": list(high_tail_above_3(signature)),
                         "constructed_source_words": words,
                         "constructed_source_word_count": len(words),
                         "incoming_edge_codes": [row["edge_code"] for row in incident],
                         "incoming_edge_count": len(incident),
                         "is_old_source_key": False})
    require([row["constructed_source_word_count"] for row in new_keys] == [2, 1, 1, 2, 1, 1, 1, 1, 1],
            new_keys)
    old_edge = next(row for row in raw_edges if row["old_source_key_code"] == "sk08")
    old_key = {"source_key_code": "sk08", "descent_positions": old_edge["source_signature"],
               "constructed_source_words": [old_edge["source_word"]],
               "constructed_source_word_count": 1,
               "incoming_edge_codes": [old_edge["edge_code"]], "incoming_edge_count": 1,
               "is_old_source_key": True}
    require(len({row["source_key_code"] for row in raw_edges}) == 10, raw_edges)
    return {"order": 13, "source_area": 9, "target_area": 10,
            "targets": targets, "incoming_edges": raw_edges,
            "incoming_edge_count": 12, "incoming_edges_per_target": [4, 4, 4],
            "distinct_source_word_count": 12, "distinct_source_key_count": 10,
            "old_source_edge_count": 1, "old_source_key_codes": ["sk08"],
            "new_source_key_count": 9, "new_constructed_source_word_count": 11,
            "new_constructed_collision_key_count": 2, "new_constructed_key_deficit": 2,
            "new_source_keys": new_keys, "old_incident_source_key": old_key,
            "all_edges_forward_replayed": True,
            "complete_actual_one_step_incoming_graph_at_order_thirteen": True}


@functools.lru_cache(maxsize=1)
def exact_order_thirteen_new_source_census() -> dict:
    """Complete finite area-nine census, separate from arbitrary-order lifting."""
    graph = base_reverse_graph()
    expected = {tuple(row["descent_positions"]): row for row in graph["new_source_keys"]}
    counts = collections.Counter()
    selected = collections.defaultdict(list)
    words = enumerate_all_words(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        if word_area(word) != 9:
            continue
        signature = tuple(path_record(word)["descent_positions"])
        counts[signature] += 1
        if signature in expected:
            selected[signature].append(word)
    histogram = tuple(sorted(collections.Counter(counts.values()).items()))
    require((sum(counts.values()), len(counts), histogram, max(counts.values())) ==
            (EXPECTED_AREA_NINE_PATH_COUNT, EXPECTED_AREA_NINE_KEY_COUNT,
             EXPECTED_AREA_NINE_HISTOGRAM, 5),
            (sum(counts.values()), len(counts), histogram))
    base_sources = {row["source_word"] for row in graph["incoming_edges"]}
    extra_targets = {row["word"] for row in graph["targets"]}
    fibers = []
    for key in graph["new_source_keys"]:
        signature = tuple(key["descent_positions"])
        actual = sorted(selected[signature])
        constructed = sorted(key["constructed_source_words"])
        unhit = sorted(set(actual) - set(constructed))
        require(actual and set(constructed) <= set(actual), (key, actual))
        expected_unhit = EXPECTED_EXTRA_ACTUAL_SOURCE_WORDS.get(key["source_key_code"], ())
        require(tuple(unhit) == expected_unhit, (key["source_key_code"], unhit))
        for word in unhit:
            require(word not in base_sources, word)
            for row in range(13):
                target, reason = augmented_loss_word(13, word, row)
                require(target not in extra_targets, (word, row, target, reason))
        fibers.append({"source_key_code": key["source_key_code"],
                       "descent_positions": key["descent_positions"],
                       "constructed_source_words": constructed,
                       "constructed_source_word_count": len(constructed),
                       "actual_words": actual, "actual_global_fiber_size": len(actual),
                       "actual_key_deficit": len(actual) - 1,
                       "is_actual_collision_key": len(actual) >= 2,
                       "additional_actual_source_words": unhit,
                       "additional_actual_source_word_count": len(unhit),
                       "additional_words_are_not_sources_of_the_twelve_edges": True,
                       "exact_for_order_thirteen_only": True})
    require([row["actual_global_fiber_size"] for row in fibers] == [2, 1, 1, 2, 2, 1, 2, 2, 2],
            fibers)
    require(sum(row["actual_global_fiber_size"] for row in fibers) == 15 and
            sum(row["is_actual_collision_key"] for row in fibers) == 6 and
            sum(row["actual_key_deficit"] for row in fibers) == 6 and
            sum(row["additional_actual_source_word_count"] for row in fibers) == 4, fibers)
    return {"order": 13, "complete_path_enumeration_performed": True,
            "all_shifted_ballot_paths_at_order": len(words),
            "area_nine_path_count": sum(counts.values()),
            "area_nine_different_key_count": len(counts),
            "area_nine_key_deficit": sum(counts.values()) - len(counts),
            "area_nine_maximum_actual_fiber_size": max(counts.values()),
            "area_nine_fiber_size_histogram": [
                {"fiber_size": size, "key_count": count} for size, count in histogram],
            "new_source_key_fibers": fibers,
            "new_source_actual_word_count": 15,
            "new_source_actual_collision_key_count": 6,
            "new_source_actual_key_deficit": 6,
            "additional_actual_source_word_count": 4,
            "additional_actual_source_words_are_incoming_to_extra_targets": False,
            "arbitrary_order_actual_saturation_claimed": False,
            "area_nine_arbitrary_order_complete_classification_claimed": False}


@functools.lru_cache(maxsize=1)
def symbolic_separation_certificates() -> tuple[dict, ...]:
    """Necessary-invariant screen followed by complete fixed-tail elimination."""
    graph = base_reverse_graph()
    new_tails = {row["source_key_code"]: high_tail_above_3(tuple(row["descent_positions"]))
                 for row in graph["new_source_keys"]}
    require(len(set(new_tails.values())) == 9, new_tails)
    old41_tails = {high_tail_above_3(signature) for _, signature in OLD_SOURCE_KEYS_41}
    target205_tails = {high_tail_above_3(signature) for signature in ROUND205_TARGET_BASE_SIGNATURES}
    low206_tails = {high_tail_above_3(signature) for signature in ROUND206_LOW_ROW_BASE_SIGNATURES}
    require(set(new_tails.values()).isdisjoint(old41_tails) and
            set(new_tails.values()).isdisjoint(target205_tails) and
            set(new_tails.values()).isdisjoint(low206_tails), new_tails)
    expected_candidates = {
        "xs01": ["three_heavy_output", "three_heavy_far_seed"],
        "xs02": ["three_heavy_near_seed"],
    }
    certificates = []
    for key in graph["new_source_keys"]:
        code = key["source_key_code"]
        signature = tuple(key["descent_positions"])
        invariant = source_base_invariants(signature)
        candidates = [old for old in old_family_invariants()
                      if (old["odd_constant_O"], old["even_constant_C"],
                          old["high_tail_above_14"]) ==
                         (invariant["odd_constant_O"], invariant["even_constant_C"],
                          invariant["high_tail_above_14"])]
        require([old["family_code"] for old in candidates] == expected_candidates.get(code, []),
                (code, candidates, invariant))
        eliminations = []
        for old in candidates:
            family = old["family_code"]
            old_signature = OLD_CANDIDATE_BASE_SIGNATURES[family]
            if family == "three_heavy_output":
                require(invariant["medium_tail_above_2"] == [] and
                        old["medium_tail_above_2"] == [6], (code, old, invariant))
                eliminations.append({"family_code": family,
                                     "reason": "fixed_even_offset_6_present_in_old_output_but_absent_in_xs01",
                                     "new_H2": [], "old_H2": [6]})
            else:
                old_tail = high_tail_above_3(old_signature)
                require(old_tail != new_tails[code], (code, family, old_tail, new_tails[code]))
                eliminations.append({"family_code": family,
                                     "reason": "complete_base_tail_above_3_differs_and_survives_every_lift",
                                     "new_base_tail_above_3": list(new_tails[code]),
                                     "old_base_tail_above_3": list(old_tail)})
        certificates.append({"source_key_code": code, "base_invariants": invariant,
                             "base_tail_above_3": list(new_tails[code]),
                             "distinct_from_all_41_old_source_base_tails": True,
                             "distinct_from_all_33_round205_target_base_tails": True,
                             "distinct_from_all_3_round206_low_row_base_tails": True,
                             "initial_old_output_or_seed_candidates_after_O_C_H14": [
                                 old["family_code"] for old in candidates],
                             "candidate_eliminations": eliminations,
                             "all_initial_candidates_eliminated": True})
    require(sum(bool(row["initial_old_output_or_seed_candidates_after_O_C_H14"])
                for row in certificates) == 2 and
            sum(len(row["initial_old_output_or_seed_candidates_after_O_C_H14"])
                for row in certificates) == 3, certificates)
    return tuple(certificates)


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


def old_output_and_seed_signatures(n: int, area: int) -> set[tuple[int, ...]]:
    """Parametric reconstruction of every previously counted output and seed key."""
    require(type(n) is int and n >= 13 and type(area) is int and area >= 9, (n, area))
    records = set()
    def add(padding: tuple[int, ...], zero: set[int], even: set[int]) -> None:
        records.add(signature_from_components(n, zero, even))
    for padding in nonconsecutive_choices(n - 6, area - 4):
        add(padding, set(padding) | {row + 1 for row in padding} | {n - 5, n - 4, n - 2},
            {2 * row + 2 for row in padding} | {2 * n - 8})
    for padding in nonconsecutive_choices(n - 10, area - 6):
        add(padding, set(padding) | {row + 1 for row in padding} |
            {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2},
            {2 * row + 2 for row in padding} | {2 * n - 16, 2 * n - 10, 2 * n - 4})
    for padding in nonconsecutive_choices(n - 11, area - 8):
        k = n - 10
        add(padding, set(padding) | {row + 1 for row in padding} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8},
            {2 * row + 2 for row in padding} | {2 * k + 2, 2 * k + 12})
    for padding in nonconsecutive_choices(n - 12, area - 9):
        k = n - 11
        add(padding, set(padding) | {row + 1 for row in padding} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8, k + 9},
            {2 * row + 2 for row in padding} | {2 * k + 2, 2 * k + 12, 2 * k + 18})
    if area >= 10:
        for padding in target_padding_choices(n - 13, area - 10):
            k = n - 13
            add(padding, set(padding) | {row + 1 for row in padding} |
                {k + 1, k + 2, k + 4, k + 5, k + 7, k + 8, k + 10, k + 11},
                {2 * row + 2 for row in padding} |
                {2 * k + 4, 2 * k + 10, 2 * k + 16, 2 * k + 22})
            for family in ("three_heavy", "terminal_compression"):
                zero, even = residual_components(family, n, padding, "merged")
                add(padding, zero, even)
    for padding in target_padding_choices(n - 13, area - 9):
        k = n - 13
        for near in (True, False):
            zero = (set(padding) | {row + 1 for row in padding} |
                    {k + 4, k + 5, k + 7, k + 8, k + 10, k + 11})
            if near:
                zero.add(k + 2)
            add(padding, zero, {2 * row + 2 for row in padding} |
                {2 * k + 10, 2 * k + 16, 2 * k + 22})
        for family in ("three_heavy", "terminal_compression"):
            for group in ("near_seed", "far_seed"):
                zero, even = residual_components(family, n, padding, group)
                add(padding, zero, even)
    return records


def lifted_reverse_replay(n: int, F: tuple[int, ...]) -> dict:
    """Exhaustively replay actual incoming edges and all cross-family separations."""
    require(type(n) is int and n >= 13 and type(F) is tuple, (n, F))
    k, m = n - 13, len(F)
    require(F in target_padding_choices(k, m), (n, F))
    graph = base_reverse_graph()
    census = exact_order_thirteen_new_source_census()
    actual_edges = []
    expected_edges = []
    target_ledger = []
    for target_index, target in enumerate(graph["targets"]):
        target_word = generalized_word(n, target["word"], F)
        target_partition = generalized_partition(n, tuple(target["strict_partition"]), F)
        require(root_filter_partition(n, target_word) == target_partition and
                path_from_partition(n, target_partition) == target_word, (n, F, target))
        target_actual = path_record(target_word)
        require(target_actual["area"] == 10 + m and
                tuple(target_actual["descent_positions"]) == generalized_signature(
                    k, tuple(target["descent_positions"]), F), (n, F, target))
        for row in range(n):
            source = reduced_loss_word(n, target_word, row)
            if source is not None:
                actual_edges.append((target_index, row, source))
        base_edges = [edge for edge in graph["incoming_edges"]
                      if edge["target_index"] == target_index]
        require(len(base_edges) == 4, (n, F, target))
        for edge in base_edges:
            source = generalized_word(n, edge["source_word"], F)
            source_partition = generalized_partition(
                n, tuple(edge["source_strict_partition"]), F)
            require(root_filter_partition(n, source) == source_partition and
                    path_from_partition(n, source_partition) == source, (n, F, edge))
            expected_edges.append((target_index, k + edge["row"], source))
        for row in F:
            reduced_F = tuple(value for value in F if value != row)
            source = generalized_word(n, target["word"], reduced_F)
            source_partition = generalized_partition(
                n, tuple(target["strict_partition"]), reduced_F)
            require(root_filter_partition(n, source) == source_partition and
                    path_from_partition(n, source_partition) == source, (n, F, target, row))
            expected_edges.append((target_index, row, source))
        target_ledger.append({"target_code": target["target_code"],
                              "core_incoming_edge_count": 4,
                              "padding_deletion_incoming_edge_count": m,
                              "actual_total_incoming_edge_count": 4 + m,
                              "target_word_sha256": sha(target_word)})
    require(sorted(actual_edges) == sorted(expected_edges) and
            len(actual_edges) == len(expected_edges) == 12 + 3 * m,
            (n, F, actual_edges, expected_edges))
    require(len({row[2] for row in actual_edges}) == 12 + 3 * m, (n, F))
    for target_index, row, source in actual_edges:
        target_word = generalized_word(n, graph["targets"][target_index]["word"], F)
        replay, reason = augmented_loss_word(n, source, row)
        actual = path_record(source)
        require(reason == "legal" and replay == target_word and actual["area"] == 9 + m,
                (n, F, target_index, row, reason))
    actual_source_signatures = {tuple(path_record(row[2])["descent_positions"])
                                for row in actual_edges}
    core_signatures = set()
    deletion_signatures = set()
    for edge in graph["incoming_edges"]:
        core_signatures.add(generalized_signature(
            k, tuple(edge["source_signature"]), F))
    for target in graph["targets"]:
        for row in F:
            reduced_F = tuple(value for value in F if value != row)
            deletion_signatures.add(generalized_signature(
                k, tuple(target["descent_positions"]), reduced_F))
    require(len(core_signatures) == 10 and len(deletion_signatures) == 2 * m and
            core_signatures.isdisjoint(deletion_signatures) and
            actual_source_signatures == core_signatures | deletion_signatures and
            len(actual_source_signatures) == 10 + 2 * m, (n, F))
    deletion_old_target_signatures = set()
    for H in (target_padding_choices(k, m - 1) if m else []):
        deletion_old_target_signatures.update(
            generalized_signature(k, signature, H) for signature in ROUND205_TARGET_BASE_SIGNATURES)
    require(deletion_signatures <= deletion_old_target_signatures, (n, F))

    new_actual_words = set()
    new_actual_signatures = set()
    for fiber in census["new_source_key_fibers"]:
        base_signature = tuple(fiber["descent_positions"])
        signature = generalized_signature(k, base_signature, F)
        require(low_even_rows(k, signature) == F, (n, F, fiber))
        new_actual_signatures.add(signature)
        require(len(fiber["actual_words"]) == fiber["actual_global_fiber_size"], fiber)
        for base_word in fiber["actual_words"]:
            word = generalized_word(n, base_word, F)
            actual = path_record(word)
            require(actual["area"] == 9 + m and
                    tuple(actual["descent_positions"]) == signature and
                    path_from_partition(n, root_filter_partition(n, word)) == word,
                    (n, F, fiber["source_key_code"], base_word))
            new_actual_words.add(word)
    require(len(new_actual_signatures) == 9 and len(new_actual_words) == 15 and
            new_actual_signatures <= core_signatures, (n, F))
    old41_signatures = {generalized_signature(k, signature, H)
                        for H in target_padding_choices(k, m)
                        for _, signature in OLD_SOURCE_KEYS_41}
    round205_signatures = deletion_old_target_signatures
    round206_signatures = {generalized_signature(k, signature, G)
                           for G in (reachable_low_row_G(k, m - 1) if m else [])
                           for signature in ROUND206_LOW_ROW_BASE_SIGNATURES}
    old_signatures = old_output_and_seed_signatures(n, 9 + m)
    for name, old in (("old41", old41_signatures), ("round205", round205_signatures),
                      ("round206", round206_signatures), ("old_outputs_seeds", old_signatures)):
        require(new_actual_signatures.isdisjoint(old),
                (n, F, name, new_actual_signatures & old))
    return {"order": n, "padding_rows": list(F), "padding_size": m,
            "source_area": 9 + m, "target_area": 10 + m,
            "actual_incoming_edge_count": len(actual_edges),
            "distinct_actual_source_word_count": len({row[2] for row in actual_edges}),
            "distinct_actual_source_key_count": len(actual_source_signatures),
            "core_source_key_count": len(core_signatures),
            "padding_deletion_source_key_count": len(deletion_signatures),
            "padding_deletion_sources_belong_to_round205_old_target_keys": True,
            "complete_actual_reverse_classification_at_this_unit": True,
            "all_actual_edges_forward_replayed": True,
            "new_actual_source_key_count": 9, "new_actual_representative_count": 15,
            "new_actual_collision_key_lower_bound": 6, "new_actual_key_deficit_lower_bound": 6,
            "old_41_source_signatures_compared": len(old41_signatures),
            "round205_same_area_target_signatures_compared": len(round205_signatures),
            "round206_same_area_low_row_signatures_compared": len(round206_signatures),
            "old_output_and_seed_signatures_compared": len(old_signatures),
            "all_four_cross_family_separations_hold": True,
            "reverse_edge_ledger_sha256": sha(sorted(
                [graph["targets"][target_index]["target_code"], row, source]
                for target_index, row, source in actual_edges)),
            "new_actual_representative_set_sha256": sha(sorted(new_actual_words)),
            "new_actual_signature_set_sha256": sha(sorted(map(list, new_actual_signatures))),
            "target_ledger": target_ledger,
            "actual_global_fibers_enumerated_at_this_order": False,
            "arbitrary_order_saturation_claimed": False}


def lifted_replays() -> list[dict]:
    records = []
    for n in range(13, 19):
        for m in range(4):
            for F in target_padding_choices(n - 13, m):
                records.append(lifted_reverse_replay(n, F))
    require(len(records) == 20 and
            sum(row["actual_incoming_edge_count"] for row in records) == 294 and
            sum(row["distinct_actual_source_key_count"] for row in records) == 236 and
            sum(row["round205_same_area_target_signatures_compared"] for row in records) == 825 and
            sum(row["round206_same_area_low_row_signatures_compared"] for row in records) == 228 and
            sum(row["old_output_and_seed_signatures_compared"] for row in records) == 782,
            len(records))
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


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    N = generalized_new_cell_count(n, area)
    round205_collision = b + t + q + u + 17 * v + 29 * w
    round205_deficit = b + 2 * t + 3 * q + 4 * u + 39 * v + 54 * w
    round206_collision = round205_collision + 2 * N
    round206_deficit = round205_deficit + 4 * N
    return {"order": n, "area": area, **bounds, "N": N,
            "round206_collision_key_lower_bound": round206_collision,
            "round206_cardinality_weighted_deficit_lower_bound": round206_deficit,
            "new_source_padding_cell_count": w,
            "new_actual_source_key_count_lower_bound": 9 * w,
            "new_actual_source_path_count_lower_bound": 15 * w,
            "new_source_collision_key_increment": 6 * w,
            "new_source_deficit_increment": 6 * w,
            "improved_collision_key_lower_bound": round206_collision + 6 * w,
            "improved_cardinality_weighted_deficit_lower_bound": round206_deficit + 6 * w,
            "source_v_next_coefficients_before": [29, 54],
            "source_v_next_coefficients_after": [35, 60],
            "v_coefficients_unchanged": [17, 39],
            "generalized_N_coefficients_unchanged": [2, 4],
            "actual_fibers_are_lower_bounds_not_saturation": True}


def lower_bound_replays() -> list[dict]:
    records = []
    for n in range(13, 21):
        for area in range(9, 15):
            row = improved_lower_bound(n, area)
            require(row["w"] == len(target_padding_choices(n - 13, area - 9)) and
                    row["v"] == (len(target_padding_choices(n - 13, area - 10))
                                 if area >= 10 else 0) and
                    row["N"] == generalized_new_cell_count(n, area), (n, area, row))
            records.append(row)
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            records.append(improved_lower_bound(n, area))
    require(len(records) == 62, len(records))
    nine = improved_lower_bound(13, 9)
    ten = improved_lower_bound(13, 10)
    fourteen = improved_lower_bound(14, 10)
    require((nine["round206_collision_key_lower_bound"], nine["new_source_collision_key_increment"],
             nine["improved_collision_key_lower_bound"],
             nine["round206_cardinality_weighted_deficit_lower_bound"],
             nine["new_source_deficit_increment"],
             nine["improved_cardinality_weighted_deficit_lower_bound"]) == (32, 6, 38, 64, 6, 70), nine)
    require((ten["improved_collision_key_lower_bound"],
             ten["improved_cardinality_weighted_deficit_lower_bound"]) == (18, 43), ten)
    require((fourteen["improved_collision_key_lower_bound"],
             fourteen["improved_cardinality_weighted_deficit_lower_bound"]) == (22, 54), fourteen)
    return records


def arbitrary_order_theorem() -> dict:
    return {
        "base_complete_reverse_graph": (
            "Apply reduced_loss_word independently at every one of the thirteen rows to each "
            "extra target. Exactly rows 2,6,10,11; 2,6,8,10; and 2,3,8,10 are legal. "
            "Every source is replayed by augmented_loss_word. These are twelve edges, twelve "
            "distinct words and ten keys. Only extra-A row 10 has an old key, namely sk08; "
            "the other eleven words occupy nine keys xs01 through xs09 in signature order"),
        "strict_partition_reverse_lemma": (
            "Write k=n-13 and let F be nonadjacent in {0,...,k-2}. Suspension prepends "
            "2n-1,2n-3,...,27 and padding subtracts one at each row of F. At a low row "
            "outside F the loss is zero; at r in F the loss is one and reduction uniquely "
            "restores the suspended staircase part, giving the same target with padding "
            "F minus {r}. At a core row k+r the strict decrease, staircase bound and "
            "path inverse conditions are exactly those of the base row r; the preceding "
            "part 27 causes no extra restriction because a base first part never exceeds 25"),
        "arbitrary_order_complete_incoming_classification": (
            "Consequently each lifted target has precisely four core incoming edges and |F| "
            "padding-deletion edges, and no others. The three targets together have 12+3m "
            "edges and distinct source words. Core sources retain ten keys, with two "
            "constructed collisions and deficit two. Each deleted padding row supplies "
            "two keys and three words, one key shared by extra-A/B and one from extra-C. "
            "Core and deletion keys differ in low-even-descent cardinality, so there are "
            "10+2m explicit incoming source keys. Every deletion key is an already counted "
            "Round-205 ot05 or ot22 key and adds no global increment"),
        "complete_order_thirteen_area_nine_census": (
            "Enumerating all 10400600 order-thirteen shifted ballot paths and filtering "
            "area nine gives 17025 paths, 14669 keys, deficit 2356, maximum fiber five, "
            "and size histogram 12621,1784,226,32,6 for sizes one through five. The nine "
            "new source fibers contain exactly fifteen words: six keys have size two and "
            "three size one, hence six collision keys and deficit six. Four actual words "
            "in xs05,xs07,xs08,xs09 are not among the twelve incoming sources"),
        "actual_representative_lifting": (
            "Lift all fifteen actual representatives, not merely the eleven constructed "
            "sources, by the same F. Suspension and padding preserve area, distinct words "
            "and complete descent keys. Each padding cell therefore has at least nine "
            "actual keys, fifteen actual paths, six collision keys and deficit six. This "
            "is an arbitrary-order lower bound, not a claim that those fibers are saturated"),
        "old_41_source_separation": (
            "At source area 9+m the old 41 keys and the new keys both use m padding rows. "
            "Low even descents recover the padding set. For equal padding, every position "
            "above 2k+3 is just 2k plus the base tail above 3. The nine new base tails are "
            "pairwise distinct and none occurs among the 41 old base tails"),
        "round205_and_round206_separation": (
            "At the same area, Round-205 target keys have only m-1 padding rows, whereas "
            "each new source key has m low even descents; this also separates every "
            "padding-deletion source from the core sources. Round-206 low-row images at "
            "this area use G of size m, but their three possible shifted base tails above "
            "2k+3 are all absent from the nine new tails. As a second check, the nine new "
            "tails are also absent from all 33 Round-205 base tails"),
        "old_output_and_seed_separation": (
            "The uniform (O,C,H14) screen leaves only two new keys and three old-family "
            "records: xs01 versus three_heavy_output and three_heavy_far_seed, and xs02 "
            "versus three_heavy_near_seed. The output has mandatory normalized even offset "
            "6, absent from xs01. The two seeds have complete base tails above 3 different "
            "from their respective new candidate. Padding changes only low positions and "
            "translation preserves these differences, so all old outputs and seeds are excluded"),
        "improved_formulas": (
            "c_a(n)>=b_a+t_a+q_a+u_a+17*v_a+35*v_(a+1)+2*N_a(n); "
            "P_a(n)-K_a(n)>=b_a+2*t_a+3*q_a+4*u_a+39*v_a+60*v_(a+1)+4*N_a(n). "
            "Here v_(a+1)=binomial(n-a-4,a-9) with the previous domain convention and "
            "N_a(n) is the Round-206 new-cell count. The 17/39 and 2N/4N terms are unchanged"),
        "corrected_examples": (
            "At n=13,a=9 the previous 32/64 gains 6/6 and becomes 38/70. At n=13,a=10 "
            "the bounds stay 18/43, and at n=14,a=10 they stay 22/54. No exploratory "
            "20/47 arithmetic is used"),
        "symbolic_certificates": list(symbolic_separation_certificates()),
        "scope_boundary": (
            "The complete arbitrary-order statement concerns only one-step incoming edges "
            "of the three explicit lifted targets. The exact fifteen-word fibers are proved "
            "only at order thirteen. No arbitrary-order target or source fiber saturation, "
            "complete area-nine or area-ten classification, natural area partner, actual "
            "individual second exponent, saved-target identity, complete target decomposition, "
            "or solution of the original problem is asserted"),
    }


def metadata() -> dict:
    return {"round": 207, "section": 213, "date": "2026-12-09",
            "title": "额外目标完整逆向输运与源项35/60下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": (
                "all one-step strict-partition reverse edges of the three extra target words "
                "and the complete order-thirteen area-nine fibers of their nine new source keys"),
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round206_witness_sha256": "2cc39736bc0d09aa3372c6b89fc5c65435f85fe795f64a64e9695f22b7c41b24",
            "round205_witness_sha256": "8f922c829e2214b554d8caf3a815878a1d30a03607a54fec70a8d7633444f750",
            "round204_witness_sha256": "eec0c4cc48f8544979220724c1592c15339ba9431b7e3a3982394b70d05b6b96"}


def build_analysis() -> dict:
    graph = base_reverse_graph()
    census = exact_order_thirteen_new_source_census()
    replays = lifted_replays()
    bounds = lower_bound_replays()
    high = [improved_lower_bound(n, area) for n, areas in HIGH_ORDER_CASES for area in areas]
    return {"metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
            "order_thirteen_complete_reverse_graph": graph,
            "order_thirteen_exact_new_source_census": census,
            "lifted_reverse_replays": replays,
            "improved_lower_bound_replays": bounds,
            "high_order_formula_replays": high,
            "summary": {
                "extra_target_word_count": 3, "base_incoming_edge_count": 12,
                "base_distinct_source_word_count": 12, "base_source_key_count": 10,
                "base_old_source_key_count": 1, "base_new_source_key_count": 9,
                "base_new_constructed_source_word_count": 11,
                "base_new_constructed_collision_key_count": 2,
                "base_new_constructed_key_deficit": 2,
                "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
                "area_nine_path_count": EXPECTED_AREA_NINE_PATH_COUNT,
                "area_nine_key_count": EXPECTED_AREA_NINE_KEY_COUNT,
                "area_nine_key_deficit": 2356,
                "area_nine_fiber_histogram": {str(size): count
                                                for size, count in EXPECTED_AREA_NINE_HISTOGRAM},
                "new_source_actual_word_count": 15,
                "new_source_actual_collision_key_count": 6,
                "new_source_actual_key_deficit": 6,
                "additional_actual_source_word_count": 4,
                "lifted_replay_count": len(replays),
                "lifted_actual_incoming_edge_count": sum(
                    row["actual_incoming_edge_count"] for row in replays),
                "lifted_explicit_source_key_count": sum(
                    row["distinct_actual_source_key_count"] for row in replays),
                "lifted_new_actual_representative_count": sum(
                    row["new_actual_representative_count"] for row in replays),
                "old_41_source_signatures_compared": sum(
                    row["old_41_source_signatures_compared"] for row in replays),
                "round205_target_signatures_compared": sum(
                    row["round205_same_area_target_signatures_compared"] for row in replays),
                "round206_low_row_signatures_compared": sum(
                    row["round206_same_area_low_row_signatures_compared"] for row in replays),
                "old_output_and_seed_signatures_compared": sum(
                    row["old_output_and_seed_signatures_compared"] for row in replays),
                "lower_bound_replay_count": len(bounds), "high_order_formula_replay_count": len(high),
                "source_v_next_coefficients_before": [29, 54],
                "source_v_next_coefficients_after": [35, 60],
                "v_coefficients_unchanged": [17, 39], "N_coefficients_unchanged": [2, 4],
                "order_thirteen_area_nine_bounds": [38, 70],
                "order_thirteen_area_ten_bounds": [18, 43],
                "order_fourteen_area_ten_bounds": [22, 54],
                "extra_three_all_single_step_incoming_sources_classified_arbitrary_order": True,
                "order_thirteen_nine_new_source_fibers_completely_enumerated": True,
                "arbitrary_order_nine_new_source_fibers_saturated": False,
                "general_actual_target_saturation_claimed": False,
                "area_nine_arbitrary_order_classification_claimed": False,
                "area_ten_arbitrary_order_classification_claimed": False,
                "saved_target_coefficients_used": False, "solver_used": False,
                "natural_area_partner_constructed": False, "natural_area_partner_excluded": False,
                "actual_individual_second_exponent_identified": False,
                "arbitrary_order_saved_target_proved": False,
                "complete_target_decomposition_constructed": False,
                "original_problem_solved": False,
            }}


if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
