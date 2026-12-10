"""Read-only standard-library replay of the Round 209 formal witness.

No project module or repository file is imported or read. Path enumeration,
area, descents, strict partitions, loss reduction and augmentation are rebuilt
independently. Normal and optimized runs emit identical canonical bytes.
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

ROUND207_OLD_FAMILY_ROWS = (('binary', 0, 6, (18,), None, 14),
 ('ternary', 1, 6, (16, 22), None, 6),
 ('quadruple_output', 5, 3, (18,), None, 4),
 ('quintuple_output', 6, 3, (16, 22), (6, 16, 22), 2),
 ('two_heavy_output', 7, 3, (16, 22), (4, 10, 16, 22), -2),
 ('three_heavy_output', 9, 0, (), (6,), -2),
 ('terminal_compression_output', 7, 2, (22,), (6, 12, 22), -2),
 ('two_heavy_near_seed', 6, 3, (16, 22), (10, 16, 22), -2),
 ('two_heavy_far_seed', 7, 3, (16, 22), (10, 16, 22), -2),
 ('three_heavy_near_seed', 8, 0, (), (), -2),
 ('three_heavy_far_seed', 9, 0, (), (), -2),
 ('terminal_compression_near_seed', 6, 2, (22,), (12, 22), -2),
 ('terminal_compression_far_seed', 7, 2, (22,), (12, 22), -2))

ROUND208_SOURCE_FIBERS = (('ys01',
  (1, 3, 5, 7, 9, 11, 14, 16, 19, 23),
  ('NENENENENENENNENEENENNNENN', 'NENENENENENENNENENNEENNEEE')),
 ('ys02', (1, 3, 5, 7, 9, 11, 15, 18, 20, 23), ('NENENENENENENNNEENENENNEEE',)),
 ('ys03',
  (1, 3, 5, 7, 9, 11, 15, 19, 22),
  ('NENENENENENENNNEEENENNENNN', 'NENENENENENENNNEENNEENEENN')),
 ('ys04', (1, 3, 5, 7, 9, 11, 15, 19, 22, 24), ('NENENENENENENNNEENNEENENEE',)),
 ('ys05', (1, 3, 5, 7, 9, 11, 15, 19, 23, 25), ('NENENENENENENNNEEENENNNENE',)),
 ('ys06', (1, 3, 5, 7, 9, 13, 15, 18, 20, 23), ('NENENENENENNNENEENENEENENN',)),
 ('ys07', (1, 3, 5, 7, 9, 13, 15, 19, 22, 24), ('NENENENENENNNENEEENENNENEN',)),
 ('ys08', (1, 3, 5, 8, 10, 13, 15, 19, 23), ('NENENENNENEENENENNNEENNEEE',)),
 ('ys09', (1, 3, 5, 9, 11, 15, 18, 20, 23), ('NENENENNNENEEENENNENEENENN',)),
 ('ys10', (1, 3, 5, 9, 11, 15, 19, 23, 25), ('NENENENNNENEEENENNNEEENENE',)),
 ('ys11', (1, 3, 5, 9, 13, 15, 18, 20, 23), ('NENENENNNEEENENENNENENNEEE',)),
 ('ys12', (1, 3, 5, 9, 13, 15, 19, 22, 24), ('NENENENNNEEENENENNNEENENEE',)),
 ('ys13', (1, 3, 6, 8, 10, 13, 15, 18, 20, 23), ('NENENNENENEENENENNENENNEEE',)),
 ('ys14', (1, 3, 6, 8, 10, 13, 15, 19, 22, 24), ('NENENNENENEENENENNNEENENEE',)),
 ('ys15', (1, 3, 6, 8, 11, 13, 15, 19, 23), ('NENENNENEENENENENNNEENNEEE',)),
 ('ys16',
  (1, 3, 6, 8, 11, 15, 18, 20, 23),
  ('NENENNENEENENNNEENENEENENN', 'NENENNENENNEEENENNENEENENN')),
 ('ys17',
  (1, 3, 6, 8, 11, 15, 19, 23, 25),
  ('NENENNENEENENNNEENNEEENENE', 'NENENNENENNEEENENNNEEENENE')),
 ('ys18',
  (1, 3, 6, 9, 11, 13, 16, 19, 23),
  ('NENENNEENENENENNEENENNNENN', 'NENENNEENENENENNENNEENNEEE')),
 ('ys19', (1, 3, 6, 9, 11, 14, 16, 18, 20, 23), ('NENENNEENENENNENENENENNEEE',)),
 ('ys20',
  (1, 3, 6, 9, 11, 14, 16, 19, 22),
  ('NENENNEENENENNENEENENNENNN', 'NENENNEENENENNENENNEENEENN')),
 ('ys21', (1, 3, 6, 9, 11, 14, 16, 19, 22, 24), ('NENENNEENENENNENENNEENENEE',)),
 ('ys22', (1, 3, 6, 9, 11, 14, 16, 19, 23, 25), ('NENENNEENENENNENEENENNNENE',)),
 ('ys23',
  (1, 3, 6, 9, 11, 14, 17, 19, 23),
  ('NENENNEENENENNEENENENNNENN', 'NENENNEENENENNENNENEEENENN')),
 ('ys24', (1, 3, 6, 9, 11, 14, 19, 23), ('NENENNEENENENNEENNNEENNEEE',)),
 ('ys25',
  (1, 3, 6, 9, 11, 15, 17, 20, 23),
  ('NENENNEENENENNNENEENEENENN', 'NENENNENNENEEENENENNEENENN')),
 ('ys26', (1, 3, 6, 9, 11, 15, 18, 20, 22, 24), ('NENENNEENENENNNEENENENENEE',)),
 ('ys27', (1, 3, 6, 9, 11, 15, 18, 20, 23, 25), ('NENENNENNENEEENENNENEENENE',)),
 ('ys28', (1, 3, 6, 9, 11, 15, 18, 21, 23), ('NENENNENNENEEENENNEENENENN',)),
 ('ys29', (1, 3, 6, 9, 11, 15, 18, 23), ('NENENNEENENENNNEENEENNNEEE',)),
 ('ys30',
  (1, 3, 6, 9, 11, 15, 19, 22, 25),
  ('NENENNEENENENNNEEENENNENNE', 'NENENNEENENENNNEENNEENEENE')),
 ('ys31',
  (1, 3, 6, 9, 11, 15, 19, 23),
  ('NENENNEENENENNNEEENENNNEEN', 'NENENNEENENENNNEENNEEENENN')),
 ('ys32', (1, 3, 6, 9, 11, 15, 19, 24), ('NENENNEENENENNNEENNEEENNEE',)),
 ('ys33', (1, 3, 6, 9, 11, 15, 20, 23), ('NENENNEENENENNNEEENNENNEEE',)),
 ('ys34',
  (1, 3, 6, 9, 12, 15, 18, 20, 23),
  ('NENENNEENENNEENENNENENNEEN', 'NENENNEENENNENNEENENEENENN', 'NENENNENNEENEENENNENEENENN')),
 ('ys35',
  (1, 3, 6, 9, 12, 15, 19, 22, 24),
  ('NENENNEENENNEENENNNEENENEN', 'NENENNEENENNENNEEENENNENEN')),
 ('ys36',
  (1, 3, 6, 9, 12, 15, 19, 23, 25),
  ('NENENNEENENNENNEENNEEENENE', 'NENENNENNEENEENENNNEEENENE')),
 ('ys37', (1, 3, 6, 9, 13, 15, 17, 20, 23), ('NENENNENNEEENENENENNENNEEE',)),
 ('ys38', (1, 3, 6, 9, 13, 15, 18, 20, 22, 24), ('NENENNENNEEENENENNENENENEE',)),
 ('ys39', (1, 3, 6, 9, 13, 15, 18, 20, 23, 25), ('NENENNEENENNNENEENENEENENE',)),
 ('ys40', (1, 3, 6, 9, 13, 15, 18, 21, 23), ('NENENNEENENNNENEENEENENENN',)),
 ('ys41', (1, 3, 6, 9, 13, 15, 18, 23), ('NENENNENNEEENENENNEENNNEEE',)),
 ('ys42', (1, 3, 6, 9, 13, 15, 19, 21, 24), ('NENENNEENENNNENEEENENENNEN',)),
 ('ys43', (1, 3, 6, 9, 13, 15, 19, 22), ('NENENNEENENNNENEEENENNEENN',)),
 ('ys44', (1, 3, 6, 9, 13, 15, 19, 22, 24), ('NENENNEENENNNENEEENENNENEE',)),
 ('ys45', (1, 3, 6, 9, 13, 15, 19, 22, 25), ('NENENNENNEEENENENNNEENEENE',)),
 ('ys46', (1, 3, 6, 9, 13, 15, 19, 24), ('NENENNENNEEENENENNNEEENNEE',)),
 ('ys47', (1, 3, 6, 9, 13, 15, 20, 23), ('NENENNEENENNNENEEENNEENENN',)),
 ('ys48',
  (1, 3, 6, 9, 13, 16, 18, 20, 23),
  ('NENENNEENENNNEENENENEENENN', 'NENENNENNEEENENNENENEENENN')),
 ('ys49',
  (1, 3, 6, 9, 13, 16, 19, 22, 24),
  ('NENENNEENENNNEENEENENNENEN', 'NENENNENNEEENENNEENENNENEN')),
 ('ys50', (1, 3, 6, 10, 13, 15, 19, 23), ('NENENNEENNEENENENNNEENNEEE',)))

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

EXPECTED_BASE_INDEGREES = (4,
 4,
 4,
 3,
 4,
 4,
 3,
 5,
 5,
 4,
 5,
 3,
 4,
 4,
 6,
 6,
 4,
 6,
 6,
 4,
 4,
 4,
 4,
 6,
 5,
 6,
 6,
 5,
 4,
 5,
 4,
 5,
 5,
 6,
 5,
 5,
 4,
 4,
 4,
 4,
 4,
 4,
 4,
 6,
 6,
 6,
 6,
 6,
 4,
 4,
 4,
 6,
 5,
 5,
 4,
 5,
 5,
 5,
 4,
 4,
 5,
 6,
 6,
 6,
 6,
 4)

EXPECTED_AREA_SEVEN_HISTOGRAM = ((1, 6141), (2, 391), (3, 15), (4, 1))
EXPECTED_ORDER_THIRTEEN_PATH_COUNT = 10400600
EXPECTED_AREA_SEVEN_PATH_COUNT = 6972
EXPECTED_AREA_SEVEN_KEY_COUNT = 6548
EXPECTED_ADDITIONAL_ACTUAL_WORDS = ("NENENNEENENENNEENENNENNEEN",)
EXPECTED_CANDIDATES = {
    "zs011": ("round199_near_seed",),
    "zs021": ("quadruple_output", "round199_far_seed"),
    "zs036": ("round199_near_seed",),
}
HIGH_ORDER_CASES = (
    (50, (7, 8, 9, 10, 11, 12, 13, 20, 25)),
    (1000, (7, 8, 9, 10, 11, 12, 13, 25, 100)),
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


@functools.lru_cache(maxsize=1)
def base_reverse_graph() -> dict:
    targets = []
    for key_code, signature, words in ROUND208_SOURCE_FIBERS:
        for word in sorted(words):
            actual = path_record(word)
            partition, losses = strict_losses(13, word)
            require(actual["area"] == 8 and tuple(actual["descent_positions"]) == signature and
                    path_from_partition(13, partition) == word, word)
            targets.append({"target_code": f"{key_code}-{sum(t['round208_source_key_code'] == key_code for t in targets) + 1}",
                            "round208_source_key_code": key_code, "word": word, "area": 8,
                            "descent_positions": actual["descent_positions"],
                            "strict_partition": list(partition),
                            "nonzero_losses": [[row, loss] for row, loss in enumerate(losses) if loss]})
    require(len(targets) == 66 and len({row["word"] for row in targets}) == 66, targets)
    edges = []
    for target_index, target in enumerate(targets):
        for row in range(13):
            source = reduced_loss_word(13, target["word"], row)
            if source is None:
                continue
            actual = path_record(source)
            signature = tuple(actual["descent_positions"])
            replay, reason = augmented_loss_word(13, source, row)
            require(actual["area"] == 7 and reason == "legal" and replay == target["word"],
                    (target["target_code"], row, reason))
            edges.append({"target_index": target_index, "target_code": target["target_code"],
                          "row": row, "source_word": source, "source_area": 7,
                          "source_signature": list(signature),
                          "source_strict_partition": list(root_filter_partition(13, source))})
    require(len(edges) == 313 and len({row["source_word"] for row in edges}) == 164, edges)
    indegrees = [sum(row["target_index"] == index for row in edges) for index in range(66)]
    require(tuple(indegrees) == EXPECTED_BASE_INDEGREES, indegrees)
    signatures = tuple(sorted({tuple(row["source_signature"]) for row in edges}))
    require(len(signatures) == 137 and
            len({high_tail_above_3(signature) for signature in signatures}) == 137, signatures)
    code_by_signature = {signature: f"zs{index:03d}" for index, signature in enumerate(signatures, 1)}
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
    require(sum(row["constructed_source_word_count"] for row in source_keys) == 164 and
            sum(row["constructed_source_word_count"] >= 2 for row in source_keys) == 27 and
            sum(row["constructed_source_word_count"] - 1 for row in source_keys) == 27,
            source_keys)
    return {"order": 13, "source_area": 7, "target_area": 8, "targets": targets,
            "incoming_edges": edges, "incoming_edge_count": 313,
            "incoming_edges_per_target": indegrees, "distinct_source_word_count": 164,
            "distinct_source_key_count": 137, "source_keys": source_keys,
            "constructed_collision_key_count": 27, "constructed_key_deficit": 27,
            "all_edges_forward_replayed": True,
            "complete_actual_one_step_incoming_graph_at_order_thirteen": True}


@functools.lru_cache(maxsize=1)
def exact_order_thirteen_source_census() -> dict:
    """Complete finite area-seven census, separate from arbitrary-order lifting."""
    graph = base_reverse_graph()
    expected = {tuple(row["descent_positions"]): row for row in graph["source_keys"]}
    counts = collections.Counter()
    selected = collections.defaultdict(list)
    words = enumerate_all_words(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        if word_area(word) != 7:
            continue
        signature = tuple(path_record(word)["descent_positions"])
        counts[signature] += 1
        if signature in expected:
            selected[signature].append(word)
    histogram = tuple(sorted(collections.Counter(counts.values()).items()))
    require((sum(counts.values()), len(counts), histogram, max(counts.values())) ==
            (EXPECTED_AREA_SEVEN_PATH_COUNT, EXPECTED_AREA_SEVEN_KEY_COUNT,
             EXPECTED_AREA_SEVEN_HISTOGRAM, 4),
            (sum(counts.values()), len(counts), histogram))
    base_sources = {row["source_word"] for row in graph["incoming_edges"]}
    target_words = {row["word"] for row in graph["targets"]}
    fibers = []
    for key in graph["source_keys"]:
        signature = tuple(key["descent_positions"])
        actual = sorted(selected[signature])
        constructed = sorted(key["constructed_source_words"])
        additional = sorted(set(actual) - set(constructed))
        require(actual and set(constructed) <= set(actual), (key, actual))
        for word in additional:
            require(word not in base_sources, word)
            for row in range(13):
                target, _reason = augmented_loss_word(13, word, row)
                require(target not in target_words, (word, row, target))
        fibers.append({"source_key_code": key["source_key_code"],
                       "descent_positions": key["descent_positions"],
                       "constructed_source_words": constructed,
                       "constructed_source_word_count": len(constructed),
                       "actual_words": actual, "actual_global_fiber_size": len(actual),
                       "actual_key_deficit": len(actual) - 1,
                       "is_actual_collision_key": len(actual) >= 2,
                       "additional_actual_source_words": additional,
                       "additional_actual_source_word_count": len(additional),
                       "additional_words_are_not_sources_of_the_313_edges": True,
                       "exact_for_order_thirteen_only": True})
    actual_histogram = collections.Counter(row["actual_global_fiber_size"] for row in fibers)
    additional_words = tuple(sorted(word for row in fibers for word in row["additional_actual_source_words"]))
    require(tuple(sorted(actual_histogram.items())) == ((1, 109), (2, 28)) and
            sum(row["actual_global_fiber_size"] for row in fibers) == 165 and
            sum(row["is_actual_collision_key"] for row in fibers) == 28 and
            sum(row["actual_key_deficit"] for row in fibers) == 28 and
            additional_words == EXPECTED_ADDITIONAL_ACTUAL_WORDS, fibers)
    return {"order": 13, "complete_path_enumeration_performed": True,
            "all_shifted_ballot_paths_at_order": len(words),
            "area_seven_path_count": sum(counts.values()),
            "area_seven_different_key_count": len(counts),
            "area_seven_key_deficit": sum(counts.values()) - len(counts),
            "area_seven_maximum_actual_fiber_size": max(counts.values()),
            "area_seven_fiber_size_histogram": [
                {"fiber_size": size, "key_count": count} for size, count in histogram],
            "source_key_fibers": fibers,
            "source_actual_word_count": 165,
            "source_actual_collision_key_count": 28,
            "source_actual_key_deficit": 28,
            "source_actual_fiber_size_histogram": [
                {"fiber_size": size, "key_count": actual_histogram[size]}
                for size in sorted(actual_histogram)],
            "additional_actual_source_word_count": 1,
            "additional_actual_source_words": list(additional_words),
            "additional_actual_source_words_are_incoming_to_sixty_six_targets": False,
            "arbitrary_order_actual_saturation_claimed": False,
            "area_seven_arbitrary_order_complete_classification_claimed": False}


def source_base_invariants(positions: tuple[int, ...]) -> dict:
    odd = sum(position % 2 for position in positions)
    even = [position for position in positions if position % 2 == 0]
    return {"odd_constant_O": odd, "even_constant_C": len(even),
            "high_tail_above_14": [position for position in even if position > 14],
            "fixed_even_tail_above_2": [position for position in even if position > 2],
            "fixed_odd_tail_above_5": [position for position in positions
                                       if position % 2 == 1 and position > 5]}


@functools.lru_cache(maxsize=1)
def old_family_invariants() -> tuple[dict, ...]:
    """Normalize seventeen old families at the current source area 7+m."""
    rows = []
    for code, base_order, base_area, raw_signature in OLD_BASE_SPECS:
        signature = normalize_core_signature(base_order, raw_signature)
        base = source_base_invariants(signature)
        shift = 13 - base_order
        rows.append({"family_code": code, "base_order": base_order, "base_area": base_area,
                     "normalized_base_signature": signature,
                     "odd_constant_O": base["odd_constant_O"] + 2 * (base_area - 7),
                     "even_constant_C": base["even_constant_C"] + 7 - base_area,
                     "high_tail_above_14": tuple(base["high_tail_above_14"]),
                     "fixed_even_tail_above_2": tuple(base["fixed_even_tail_above_2"]),
                     "fixed_odd_tail_above_5": tuple(base["fixed_odd_tail_above_5"]),
                     "maximum_padding_even_offset": 2 * shift - 2,
                     "maximum_early_seed_padding_odd_offset": 2 * shift - 1})
    by_code = {row["family_code"]: row for row in rows}
    for code, odd, even, high, _medium, maximum in ROUND207_OLD_FAMILY_ROWS:
        row = by_code[code]
        require((row["odd_constant_O"], row["even_constant_C"], row["high_tail_above_14"],
                 row["maximum_padding_even_offset"]) == (odd + 4, even - 2, high, maximum),
                (code, row))
    require(len(rows) == 17 and len(by_code) == 17, rows)
    return tuple(rows)


def normalized_signature_invariants(n: int, area: int, positions: tuple[int, ...]) -> tuple:
    k, m = n - 13, area - 7
    odd = sum(position % 2 for position in positions)
    even = [position for position in positions if position % 2 == 0]
    return (odd - k + 2 * m, len(even) - m,
            tuple(position - 2 * k for position in even if position > 2 * k + 14))


@functools.lru_cache(maxsize=1)
def symbolic_separation_certificates() -> tuple[dict, ...]:
    graph = base_reverse_graph()
    old_rows = old_family_invariants()
    certificates = []
    for key in graph["source_keys"]:
        code = key["source_key_code"]
        signature = tuple(key["descent_positions"])
        invariant = source_base_invariants(signature)
        candidates = [old for old in old_rows
                      if (old["odd_constant_O"], old["even_constant_C"], old["high_tail_above_14"]) ==
                         (invariant["odd_constant_O"], invariant["even_constant_C"],
                          tuple(invariant["high_tail_above_14"]))]
        require(tuple(old["family_code"] for old in candidates) == EXPECTED_CANDIDATES.get(code, ()),
                (code, candidates, invariant))
        eliminations = []
        new_H2 = set(invariant["fixed_even_tail_above_2"])
        for old in candidates:
            old_fixed = set(old["fixed_even_tail_above_2"])
            maximum = old["maximum_padding_even_offset"]
            possible_padding = set(range(4, maximum + 1, 2)) if maximum >= 4 else set()
            mandatory_missing = sorted(old_fixed - new_H2)
            impossible_new = sorted(new_H2 - old_fixed - possible_padding)
            impossible_odd = []
            if old["family_code"].startswith("round199_"):
                # These paddings only delete odd positions with relative offset at most five.
                old_odd = set(old["fixed_odd_tail_above_5"])
                impossible_odd = sorted(set(invariant["fixed_odd_tail_above_5"]) - old_odd)
            require(mandatory_missing or impossible_new or impossible_odd,
                    (code, old, invariant))
            reason = ("mandatory_old_fixed_even_offset_absent_from_new" if mandatory_missing else
                      "new_even_offset_is_neither_old_core_nor_possible_padding" if impossible_new else
                      "new_fixed_odd_offset_absent_from_early_seed_core")
            eliminations.append({
                "family_code": old["family_code"], "reason": reason,
                "new_fixed_even_tail_above_2": sorted(new_H2),
                "old_fixed_even_tail_above_2": sorted(old_fixed),
                "old_possible_padding_even_offsets_above_2": sorted(possible_padding),
                "mandatory_old_offsets_absent_from_new": mandatory_missing,
                "new_offsets_impossible_for_old": impossible_new,
                "new_fixed_odd_offsets_impossible_for_early_seed": impossible_odd,
                "early_seed_padding_odd_offset_maximum":
                    old["maximum_early_seed_padding_odd_offset"]})
        certificates.append({"source_key_code": code, "base_invariants": invariant,
                             "base_tail_above_3": list(high_tail_above_3(signature)),
                             "initial_old_output_or_seed_candidates_after_O_C_H14": [
                                 old["family_code"] for old in candidates],
                             "candidate_eliminations": eliminations,
                             "all_initial_candidates_eliminated": True})
    require(len(certificates) == 137 and
            sum(bool(row["initial_old_output_or_seed_candidates_after_O_C_H14"])
                for row in certificates) == 3 and
            sum(len(row["initial_old_output_or_seed_candidates_after_O_C_H14"])
                for row in certificates) == 4 and
            sum(len(row["candidate_eliminations"]) for row in certificates) == 4,
            certificates)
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


def old_output_and_seed_batches(n: int, area: int) -> list[dict]:
    """Every earlier output/seed key, including the Round-199/200 seeds."""
    require(type(n) is int and n >= 13 and type(area) is int and area >= 7, (n, area))
    records = []
    def add(code: str, padding: tuple[int, ...], zero: set[int], even: set[int]) -> None:
        records.append({"family_code": code, "padding_rows": list(padding),
                        "descent_positions": signature_from_components(n, zero, even)})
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


def lifted_reverse_replay(n: int, F: tuple[int, ...]) -> dict:
    """Exhaust actual incoming edges, lift 165 representatives and compare old families."""
    require(type(n) is int and n >= 13 and type(F) is tuple, (n, F))
    k, m = n - 13, len(F)
    require(F in target_padding_choices(k, m), (n, F))
    graph = base_reverse_graph()
    census = exact_order_thirteen_source_census()
    actual_edges = []
    expected_edges = []
    target_ledger = []
    for target_index, target in enumerate(graph["targets"]):
        target_word = generalized_word(n, target["word"], F)
        target_partition = generalized_partition(n, tuple(target["strict_partition"]), F)
        require(root_filter_partition(n, target_word) == target_partition and
                path_from_partition(n, target_partition) == target_word, (n, F, target))
        target_actual = path_record(target_word)
        require(target_actual["area"] == 8 + m and
                tuple(target_actual["descent_positions"]) == generalized_signature(
                    k, tuple(target["descent_positions"]), F), (n, F, target))
        for row in range(n):
            source = reduced_loss_word(n, target_word, row)
            if source is not None:
                actual_edges.append((target_index, row, source))
        base_edges = [edge for edge in graph["incoming_edges"] if edge["target_index"] == target_index]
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
            len(actual_edges) == len(expected_edges) == 313 + 66 * m,
            (n, F, len(actual_edges), len(expected_edges)))
    require(len({row[2] for row in actual_edges}) == 164 + 66 * m, (n, F))
    for target_index, row, source in actual_edges:
        replay, reason = augmented_loss_word(n, source, row)
        actual = path_record(source)
        require(reason == "legal" and actual["area"] == 7 + m and
                replay == generalized_word(n, graph["targets"][target_index]["word"], F),
                (n, F, target_index, row, reason))
    actual_source_signatures = {tuple(path_record(row[2])["descent_positions"]) for row in actual_edges}
    core_signatures = {generalized_signature(k, tuple(edge["source_signature"]), F)
                       for edge in graph["incoming_edges"]}
    deletion_signatures = set()
    for target in graph["targets"]:
        for row in F:
            reduced_F = tuple(value for value in F if value != row)
            deletion_signatures.add(generalized_signature(
                k, tuple(target["descent_positions"]), reduced_F))
    require(len(core_signatures) == 137 and len(deletion_signatures) == 50 * m and
            core_signatures.isdisjoint(deletion_signatures) and
            actual_source_signatures == core_signatures | deletion_signatures and
            len(actual_source_signatures) == 137 + 50 * m, (n, F))
    round208_signatures = {generalized_signature(k, signature, H)
                           for H in padding_choices(k, m - 1)
                           for _, signature, _words in ROUND208_SOURCE_FIBERS}
    require(deletion_signatures <= round208_signatures, (n, F))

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
            require(actual["area"] == 7 + m and
                    tuple(actual["descent_positions"]) == signature and
                    path_from_partition(n, root_filter_partition(n, word)) == word,
                    (n, F, fiber["source_key_code"], base_word))
            new_actual_words.add(word)
    require(len(new_actual_signatures) == 137 and len(new_actual_words) == 165 and
            new_actual_signatures == {generalized_signature(
                k, tuple(key["descent_positions"]), F) for key in graph["source_keys"]},
            (n, F))
    old41_signatures = {generalized_signature(k, signature, H)
                        for H in padding_choices(k, m - 2)
                        for _, signature in OLD_SOURCE_KEYS_41}
    round207_signatures = {generalized_signature(k, signature, H)
                           for H in padding_choices(k, m - 2)
                           for signature in ROUND207_NEW_SOURCE_SIGNATURES}
    round205_signatures = {generalized_signature(k, signature, H)
                           for H in padding_choices(k, m - 3)
                           for signature in ROUND205_TARGET_BASE_SIGNATURES}
    round206_signatures = {generalized_signature(k, signature, G)
                           for G in reachable_low_rows(k, m - 3)
                           for signature in ROUND206_LOW_ROW_BASE_SIGNATURES}
    old_signatures = old_output_and_seed_signatures(n, 7 + m)
    for name, old in (("old41", old41_signatures), ("round207", round207_signatures),
                      ("round208", round208_signatures), ("round205", round205_signatures),
                      ("round206", round206_signatures), ("old_outputs_seeds", old_signatures)):
        require(new_actual_signatures.isdisjoint(old), (n, F, name, new_actual_signatures & old))
    early_signatures = {tuple(row["descent_positions"])
                        for row in old_output_and_seed_batches(n, 7 + m)
                        if row["family_code"].startswith(("round199_", "round200_"))}
    return {"order": n, "padding_rows": list(F), "padding_size": m,
            "source_area": 7 + m, "target_area": 8 + m,
            "actual_incoming_edge_count": len(actual_edges),
            "distinct_actual_source_word_count": len({row[2] for row in actual_edges}),
            "distinct_actual_source_key_count": len(actual_source_signatures),
            "core_source_key_count": len(core_signatures),
            "padding_deletion_source_key_count": len(deletion_signatures),
            "padding_deletion_sources_belong_to_round208_old_source_keys": True,
            "complete_actual_reverse_classification_at_this_unit": True,
            "all_actual_edges_forward_replayed": True,
            "new_actual_source_key_count": 137, "new_actual_representative_count": 165,
            "new_actual_collision_key_lower_bound": 28,
            "new_actual_key_deficit_lower_bound": 28,
            "old_41_source_signatures_compared": len(old41_signatures),
            "round207_same_area_source_signatures_compared": len(round207_signatures),
            "round208_same_area_source_signatures_compared": len(round208_signatures),
            "round205_same_area_target_signatures_compared": len(round205_signatures),
            "round206_same_area_low_row_signatures_compared": len(round206_signatures),
            "old_output_and_seed_signatures_compared": len(old_signatures),
            "round199_200_seed_signatures_compared": len(early_signatures),
            "all_six_cross_family_separations_hold": True,
            "all_old_batch_symbolic_invariants_replayed": True,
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
    # The usual twenty cells have no Round-205/206 comparisons at this lowered area.
    # This extra three-padding cell makes both comparisons nonvacuous.
    records.append(lifted_reverse_replay(19, (0, 2, 4)))
    require(len(records) == 21 and
            sum(row["actual_incoming_edge_count"] for row in records) == 7959 and
            sum(row["distinct_actual_source_word_count"] for row in records) == 4830 and
            sum(row["distinct_actual_source_key_count"] for row in records) == 3927 and
            sum(row["new_actual_representative_count"] for row in records) == 3465 and
            sum(row["old_41_source_signatures_compared"] for row in records) == 369 and
            sum(row["round207_same_area_source_signatures_compared"] for row in records) == 81 and
            sum(row["round208_same_area_source_signatures_compared"] for row in records) == 1550 and
            sum(row["round205_same_area_target_signatures_compared"] for row in records) == 33 and
            sum(row["round206_same_area_low_row_signatures_compared"] for row in records) == 18 and
            sum(row["old_output_and_seed_signatures_compared"] for row in records) == 2118 and
            sum(row["round199_200_seed_signatures_compared"] for row in records) == 378,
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


def round208_cell_count(n: int, area: int) -> int:
    if area < 8 or n < 2 * area - 3:
        return 0
    return safe_binomial(n - area - 5, area - 8)


def new_source_cell_count(n: int, area: int) -> int:
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1, (n, area))
    if area < 7 or n < 2 * area - 1:
        return 0
    return safe_binomial(n - area - 6, area - 7)


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    N = generalized_new_cell_count(n, area)
    r = round208_cell_count(n, area)
    s = new_source_cell_count(n, area)
    round205_collision = b + t + q + u + 17 * v + 29 * w
    round205_deficit = b + 2 * t + 3 * q + 4 * u + 39 * v + 54 * w
    round206_collision = round205_collision + 2 * N
    round206_deficit = round205_deficit + 4 * N
    round207_collision = round206_collision + 6 * w
    round207_deficit = round206_deficit + 6 * w
    round208_collision = round207_collision + 15 * r
    round208_deficit = round207_deficit + 16 * r
    return {"order": n, "area": area, **bounds, "N": N, "r": r, "s": s,
            "round208_collision_key_lower_bound": round208_collision,
            "round208_cardinality_weighted_deficit_lower_bound": round208_deficit,
            "new_source_padding_cell_count": s,
            "new_actual_source_key_count_lower_bound": 137 * s,
            "new_actual_source_path_count_lower_bound": 165 * s,
            "new_source_collision_key_increment": 28 * s,
            "new_source_deficit_increment": 28 * s,
            "improved_collision_key_lower_bound": round208_collision + 28 * s,
            "improved_cardinality_weighted_deficit_lower_bound": round208_deficit + 28 * s,
            "new_s_coefficients": [28, 28],
            "v_coefficients_unchanged": [17, 39],
            "source_v_next_coefficients_unchanged": [35, 60],
            "generalized_N_coefficients_unchanged": [2, 4],
            "round208_r_coefficients_unchanged": [15, 16],
            "actual_fibers_are_lower_bounds_not_saturation": True}


def lower_bound_replays() -> list[dict]:
    records = []
    for n in range(13, 21):
        for area in range(7, 15):
            row = improved_lower_bound(n, area)
            require(row["s"] == len(target_padding_choices(n - 13, area - 7)) and
                    row["r"] == (len(target_padding_choices(n - 13, area - 8))
                                 if area >= 8 else 0) and
                    row["w"] == (len(target_padding_choices(n - 13, area - 9))
                                 if area >= 9 else 0) and
                    row["v"] == (len(target_padding_choices(n - 13, area - 10))
                                 if area >= 10 else 0) and
                    row["N"] == generalized_new_cell_count(n, area), (n, area, row))
            records.append(row)
    require(len(records) == 64, len(records))
    require((improved_lower_bound(13, 7)["round208_collision_key_lower_bound"],
             improved_lower_bound(13, 7)["new_source_collision_key_increment"],
             improved_lower_bound(13, 7)["improved_collision_key_lower_bound"],
             improved_lower_bound(13, 7)["round208_cardinality_weighted_deficit_lower_bound"],
             improved_lower_bound(13, 7)["new_source_deficit_increment"],
             improved_lower_bound(13, 7)["improved_cardinality_weighted_deficit_lower_bound"]) ==
            (13, 28, 41, 16, 28, 44), "order-thirteen area-seven bound")
    require((improved_lower_bound(14, 7)["improved_collision_key_lower_bound"],
             improved_lower_bound(14, 7)["improved_cardinality_weighted_deficit_lower_bound"]) ==
            (52, 56), "order-fourteen area-seven bound")
    for n, area, expected in ((15, 8, (65, 74)), (13, 9, (38, 70)),
                              (13, 10, (18, 43)), (14, 10, (22, 54))):
        row = improved_lower_bound(n, area)
        require((row["improved_collision_key_lower_bound"],
                 row["improved_cardinality_weighted_deficit_lower_bound"]) == expected,
                (n, area, row))
    return records


def arbitrary_order_theorem() -> dict:
    return {
        "base_complete_reverse_graph": (
            "Apply reduced_loss_word at every row of the sixty-six Round-208 actual target words. "
            "There are exactly 313 legal edges, 164 distinct source words and 137 source keys zs001 "
            "through zs137 in full-signature order. Every edge is forward replayed. Constructed "
            "collisions and deficit are both 27"),
        "strict_partition_reverse_lemma": (
            "Write k=n-13 and let F be nonadjacent in {0,...,k-2}, m=|F|. Suspension prepends "
            "2n-1,2n-3,...,27 and padding subtracts one at each row of F. At a low row outside F "
            "the loss is zero. At r in F reduction uniquely restores that staircase part and gives "
            "the same target with padding F minus {r}. At core row k+r all legality conditions are "
            "those of the base row r; the preceding part 27 adds no restriction because every legal "
            "base candidate has first part at most 25"),
        "arbitrary_order_complete_incoming_classification": (
            "Each lifted target has its base indegree plus m. The sixty-six targets have 313+66m "
            "edges and 164+66m distinct source words. Core sources retain 137 keys. Each deleted "
            "padding row gives sixty-six words in the fifty old Round-208 keys, hence fifty keys per "
            "row. Core keys have m low even descents and deletion keys have m-1, so the explicit "
            "incoming source-key total is 137+50m. Deletion sources add no global increment"),
        "complete_order_thirteen_area_seven_census": (
            "Enumerating all 10400600 order-thirteen shifted ballot paths and filtering area seven "
            "gives 6972 paths, 6548 keys, deficit 424, maximum fiber four and histogram "
            "6141,391,15,1 for sizes one through four. The 137 selected fibers contain 165 actual "
            "words: 109 singleton keys and 28 doubletons, hence 28 actual collision keys and deficit "
            "28. One actual word is additional to the 164 constructed sources and is not a source of "
            "the 313 edges"),
        "actual_representative_lifting": (
            "Lift all 165 actual representatives by the same F. Suspension and padding preserve area, "
            "distinct words and complete descent keys. Low even descents recover F and the 137 pairwise "
            "distinct base tails above three distinguish keys within each cell. Each cell therefore "
            "has at least 137 keys, 165 paths, 28 collision keys and deficit 28, without claiming "
            "arbitrary-order fiber saturation"),
        "five_structured_family_separations": (
            "At source area 7+m, the Round-203 forty-one keys and Round-207 nine keys use m-2 padding "
            "rows, Round-208 fifty keys use m-1, Round-205 targets use m-3, and Round-206 low-row "
            "images have G of size m-2. Their low-even-descent counts are respectively m-2,m-2,m-1,m-3, "
            "m-2, while every new core key has m. Thus all five families are disjoint"),
        "complete_normalization": (
            "For an old base of order b, iterating Des(NE D)={1} union (Des(D)+2) through order "
            "thirteen adds the whole initial odd segment. At current area 7+m an old base of area A "
            "has m+7-A paddings. If O13,C13 count odd and even descents of its normalized core, then "
            "O=O13+2(A-7), C=C13+7-A. The fixed H14 tail and complete core remain available"),
        "old_output_and_seed_separation": (
            "The (O,C,H14) screen leaves three new keys and four records: zs011 against the Round-199 "
            "near seed; zs021 against quadruple output and the Round-199 far seed; zs036 against the "
            "Round-199 near seed. The quadruple candidate lacks its mandatory fixed even offset eight. "
            "All three early-seed candidates have fixed odd offset twenty-three, absent from the old "
            "core; early-seed padding only changes odd offsets at most five and cannot create it"),
        "improved_formulas": (
            "Let s_a(n)=binomial(n-a-6,a-7), with safe binomial conventions, a>=7 and n>=2a-1. Then "
            "c_a(n)>=b_a+t_a+q_a+u_a+17*v_a+35*v_(a+1)+2*N_a(n)+15*r_a(n)+28*s_a(n), and "
            "P_a(n)-K_a(n)>=b_a+2*t_a+3*q_a+4*u_a+39*v_a+60*v_(a+1)+4*N_a(n)+16*r_a(n)+28*s_a(n). "
            "All earlier coefficients are unchanged"),
        "corrected_examples": (
            "At n=13,a=7 the old 13/16 gains 28/28 and becomes 41/44. At n=14,a=7 the old 24/28 "
            "becomes 52/56. At n=15,a=8 the old 37/46 becomes 65/74. The values 38/70 at n=13,a=9, "
            "18/43 at n=13,a=10 and 22/54 at n=14,a=10 remain unchanged"),
        "symbolic_certificates": list(symbolic_separation_certificates()),
        "scope_boundary": (
            "Only the sixty-six explicit targets have their arbitrary-order one-step incoming edges "
            "completely classified. Exact 165-word fibers are proved at order thirteen alone. No "
            "arbitrary-order source or target fiber saturation, complete area-seven classification, "
            "natural area partner, actual individual second exponent, saved-target identity, complete "
            "target decomposition, or solution of the original problem is asserted"),
    }


def metadata() -> dict:
    return {"round": 209, "section": 215, "date": "2026-12-09",
            "title": "面积七源纤维逆向输运与新增28/28下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": (
                "all one-step strict-partition reverse edges of sixty-six Round-208 representatives "
                "and the complete order-thirteen area-seven fibers of their 137 source keys"),
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round208_witness_sha256": "db2e6172c533bf03daff98c91b6d5abe5da36a97c564188ee123dca13db8c976",
            "round207_witness_sha256": "ddc8a7c8e762f08da08b6a1aaad398e15cd7a32b5db29bccb5e92c1be1dcbda5",
            "round206_witness_sha256": "2cc39736bc0d09aa3372c6b89fc5c65435f85fe795f64a64e9695f22b7c41b24"}


def build_analysis() -> dict:
    graph = base_reverse_graph()
    census = exact_order_thirteen_source_census()
    replays = lifted_replays()
    bounds = lower_bound_replays()
    high = [improved_lower_bound(n, area) for n, areas in HIGH_ORDER_CASES for area in areas]
    return {"metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
            "order_thirteen_complete_reverse_graph": graph,
            "order_thirteen_exact_source_census": census,
            "lifted_reverse_replays": replays,
            "improved_lower_bound_replays": bounds,
            "high_order_formula_replays": high,
            "summary": {
                "round208_actual_target_word_count": 66,
                "base_incoming_edge_count": 313, "base_distinct_source_word_count": 164,
                "base_source_key_count": 137, "base_constructed_collision_key_count": 27,
                "base_constructed_key_deficit": 27,
                "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
                "area_seven_path_count": EXPECTED_AREA_SEVEN_PATH_COUNT,
                "area_seven_key_count": EXPECTED_AREA_SEVEN_KEY_COUNT,
                "area_seven_key_deficit": 424,
                "area_seven_fiber_histogram": {str(size): count
                                                for size, count in EXPECTED_AREA_SEVEN_HISTOGRAM},
                "source_actual_word_count": 165, "source_actual_collision_key_count": 28,
                "source_actual_key_deficit": 28, "additional_actual_source_word_count": 1,
                "source_actual_fiber_histogram": {"1": 109, "2": 28},
                "lifted_replay_count": len(replays),
                "lifted_actual_incoming_edge_count": sum(row["actual_incoming_edge_count"] for row in replays),
                "lifted_distinct_source_word_count": sum(row["distinct_actual_source_word_count"] for row in replays),
                "lifted_explicit_source_key_count": sum(row["distinct_actual_source_key_count"] for row in replays),
                "lifted_new_actual_representative_count": sum(row["new_actual_representative_count"] for row in replays),
                "old_41_source_signatures_compared": sum(row["old_41_source_signatures_compared"] for row in replays),
                "round207_source_signatures_compared": sum(row["round207_same_area_source_signatures_compared"] for row in replays),
                "round208_source_signatures_compared": sum(row["round208_same_area_source_signatures_compared"] for row in replays),
                "round205_target_signatures_compared": sum(row["round205_same_area_target_signatures_compared"] for row in replays),
                "round206_low_row_signatures_compared": sum(row["round206_same_area_low_row_signatures_compared"] for row in replays),
                "old_output_and_seed_signatures_compared": sum(row["old_output_and_seed_signatures_compared"] for row in replays),
                "round199_200_seed_signatures_compared": sum(row["round199_200_seed_signatures_compared"] for row in replays),
                "candidate_key_count": 3, "candidate_record_count": 4,
                "normalization_uses_complete_initial_odd_segment": True,
                "round199_200_early_seeds_included": True,
                "lower_bound_replay_count": len(bounds), "high_order_formula_replay_count": len(high),
                "new_s_coefficients": [28, 28], "v_coefficients_unchanged": [17, 39],
                "source_v_next_coefficients_unchanged": [35, 60], "N_coefficients_unchanged": [2, 4],
                "round208_r_coefficients_unchanged": [15, 16],
                "order_thirteen_area_seven_bounds": [41, 44],
                "order_fourteen_area_seven_bounds": [52, 56],
                "order_fifteen_area_eight_bounds": [65, 74],
                "order_thirteen_area_nine_bounds": [38, 70],
                "order_thirteen_area_ten_bounds": [18, 43],
                "order_fourteen_area_ten_bounds": [22, 54],
                "sixty_six_targets_all_single_step_incoming_sources_classified_arbitrary_order": True,
                "order_thirteen_137_source_fibers_completely_enumerated": True,
                "arbitrary_order_137_source_fibers_saturated": False,
                "general_actual_target_saturation_claimed": False,
                "area_seven_arbitrary_order_classification_claimed": False,
                "area_eight_arbitrary_order_classification_claimed": False,
                "area_nine_arbitrary_order_classification_claimed": False,
                "saved_target_coefficients_used": False, "solver_used": False,
                "natural_area_partner_constructed": False, "natural_area_partner_excluded": False,
                "actual_individual_second_exponent_identified": False,
                "arbitrary_order_saved_target_proved": False,
                "complete_target_decomposition_constructed": False,
                "original_problem_solved": False,
            }}



if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
