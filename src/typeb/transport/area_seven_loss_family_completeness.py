#!/usr/bin/env python3
"""Round 218: arbitrary-order area-seven loss families and path counts.

Seven staircase-loss multisets split into ten explicit geometric readings.  The
root-filter/strict-partition bijection turns the loss classification into a
complete path classification and an exact count at every order.  Finite
full-signature censuses are stored separately and are not promoted to an
arbitrary-order collision theorem.  No saved target or solver is used.
"""
from __future__ import annotations

import argparse
import collections
import functools
import hashlib
import json
import math
from pathlib import Path
import sys

from . import area_three_quadruple_padding_saturation as previous
from . import inert_corner_collision_propagation as decoration

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-seven-loss-family-completeness.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes
validate_order = previous.validate_order
path_record = previous.path_record
root_filter_partition = previous.root_filter_partition
path_from_partition = previous.path_from_partition
corner_word = decoration.corner_word
replace_en_with_ne = decoration.replace_en_with_ne


# ROUND218_SHARED_BODY_START
FAMILIES = (
    "seven_corners",
    "two_one_four_singles",
    "separated_two_one_blocks_with_single",
    "two_two_one_two_singles",
    "two_two_two_one",
    "three_two_one_with_single",
    "terminal_two_three_with_single",
    "terminal_two_one_three",
    "terminal_three_three_singles",
    "terminal_three_three",
)
LOSS_TYPES = (
    "1^1^1^1^1^1^1",
    "2^1^1^1^1^1",
    "2^2^1^1^1",
    "2^2^2^1",
    "3^2^1^1",
    "3^1^1^1^1",
    "3^3^1",
)
COMPLETE_COLLISION_CENSUS_ORDERS = tuple(range(1, 17))
COMPLETE_COUNT_CENSUS_ORDERS = tuple(range(1, 23))
FORMULA_REPLAY_ORDERS = tuple(range(1, 26)) + (50, 100, 1000)
STRICT_REPLAY_ORDERS = tuple(range(3, 17)) + (50,)
EXPECTED_PATH_COUNTS = {
    1: 0, 2: 0, 3: 1, 4: 6, 5: 20, 6: 55, 7: 134, 8: 299,
    9: 622, 10: 1220, 11: 2275, 12: 4060, 13: 6972, 14: 11573,
    15: 18640, 16: 29225, 17: 44726, 18: 66970, 19: 98309,
    20: 141730, 21: 200980, 22: 280707,
}
FAMILY_LOSS_TYPES = {
    "seven_corners": "1^1^1^1^1^1^1",
    "two_one_four_singles": "2^1^1^1^1^1",
    "separated_two_one_blocks_with_single": "2^2^1^1^1",
    "two_two_one_two_singles": "2^2^1^1^1",
    "two_two_two_one": "2^2^2^1",
    "three_two_one_with_single": "3^2^1^1",
    "terminal_two_three_with_single": "3^2^1^1",
    "terminal_two_one_three": "3^2^1^1",
    "terminal_three_three_singles": "3^1^1^1^1",
    "terminal_three_three": "3^3^1",
}


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and 0 <= r <= n else 0


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def validate_rows(n: int, rows: tuple[int, ...], size: int) -> tuple[int, ...]:
    validate_order(n)
    require(type(rows) is tuple and len(rows) == size, (n, rows, size))
    require(all(type(row) is int for row in rows), (n, rows))
    require(list(rows) == sorted(set(rows)) and
            (not rows or 0 <= rows[0] <= rows[-1] < n), (n, rows))
    return rows


def replace_en_with_ne_at(word: str, position: int) -> str:
    require(type(position) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN", (position, word))
    return word[:position] + "NE" + word[position + 2:]


def replace_en_with_nn_at(word: str, position: int) -> str:
    require(type(position) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN", (position, word))
    return word[:position] + "NN" + word[position + 2:]


def replace_terminal_en_with_nn(word: str) -> str:
    require(word[-2:] == "EN", word)
    return word[:-2] + "NN"


def losses_from_reading(
        n: int, reading: tuple[str, tuple[int, ...]]) -> dict[int, int]:
    """Validate one of the ten geometries and return its total-loss-seven vector."""
    validate_order(n)
    require(type(reading) is tuple and len(reading) == 2, reading)
    family, parameters = reading
    require(family in FAMILIES and type(parameters) is tuple, reading)
    if family == "seven_corners":
        rows = validate_rows(n, parameters, 7)
        return {row: 1 for row in rows}
    if family == "two_one_four_singles":
        require(len(parameters) == 5, parameters)
        h = parameters[0]
        singles = validate_rows(n, tuple(parameters[1:]), 4)
        require(type(h) is int and 0 <= h <= n - 2 and
                not {h, h + 1} & set(singles), (n, parameters))
        return {h: 2, h + 1: 1, **{row: 1 for row in singles}}
    if family == "separated_two_one_blocks_with_single":
        require(len(parameters) == 3, parameters)
        h, k, extra = parameters
        require(all(type(row) is int for row in parameters) and
                0 <= h and h + 2 <= k <= n - 2 and
                0 <= extra < n and extra not in (h, h + 1, k, k + 1),
                (n, parameters))
        return {h: 2, h + 1: 1, k: 2, k + 1: 1, extra: 1}
    if family == "two_two_one_two_singles":
        require(len(parameters) == 3, parameters)
        h = parameters[0]
        extras = validate_rows(n, tuple(parameters[1:]), 2)
        require(type(h) is int and 0 <= h <= n - 3 and
                not {h, h + 1, h + 2} & set(extras), (n, parameters))
        return {h: 2, h + 1: 2, h + 2: 1,
                extras[0]: 1, extras[1]: 1}
    if family == "two_two_two_one":
        require(len(parameters) == 1 and type(parameters[0]) is int, parameters)
        i = parameters[0]
        require(0 <= i <= n - 4, (n, parameters))
        return {i: 2, i + 1: 2, i + 2: 2, i + 3: 1}
    if family == "three_two_one_with_single":
        require(len(parameters) == 2 and
                all(type(row) is int for row in parameters), parameters)
        i, extra = parameters
        require(0 <= i <= n - 3 and 0 <= extra < n and
                extra not in (i, i + 1, i + 2), (n, parameters))
        return {i: 3, i + 1: 2, i + 2: 1, extra: 1}
    if family == "terminal_two_three_with_single":
        require(n >= 4 and len(parameters) == 1 and
                type(parameters[0]) is int and 0 <= parameters[0] <= n - 4,
                (n, parameters))
        return {parameters[0]: 1, n - 3: 2, n - 2: 3, n - 1: 1}
    if family == "terminal_two_one_three":
        require(n >= 4 and len(parameters) == 1 and
                type(parameters[0]) is int and 0 <= parameters[0] <= n - 4,
                (n, parameters))
        h = parameters[0]
        return {h: 2, h + 1: 1, n - 2: 3, n - 1: 1}
    if family == "terminal_three_three_singles":
        singles = validate_rows(n, parameters, 3)
        require(n >= 5 and singles[-1] <= n - 3, (n, parameters))
        return {**{row: 1 for row in singles}, n - 2: 3, n - 1: 1}
    require(family == "terminal_three_three" and parameters == () and n >= 3,
            (n, reading))
    return {n - 3: 3, n - 2: 3, n - 1: 1}


def loss_vector(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n and
                type(loss) is int and loss >= 0 for row, loss in losses.items()),
            (n, losses))
    require(sum(losses.values()) == 7, (n, losses))
    return tuple(losses.get(row, 0) for row in range(n))


def partition_from_losses(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    losses_tuple = loss_vector(n, losses)
    partition = list(staircase(n))
    for row, loss in enumerate(losses_tuple):
        partition[row] -= loss
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition), (n, losses, partition))
    require(all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)), (n, losses, partition))
    require(sum(partition) == n * n - 7, (n, losses, partition))
    return tuple(partition)


def word_from_reading(n: int, reading: tuple[str, tuple[int, ...]]) -> str:
    """Explicit actual path; no strict-partition inversion is used here."""
    family, parameters = reading
    losses = losses_from_reading(n, reading)
    partition_from_losses(n, losses)
    support = tuple(sorted(losses))
    if family in ("seven_corners", "two_one_four_singles",
                  "separated_two_one_blocks_with_single",
                  "two_two_one_two_singles", "two_two_two_one"):
        word = corner_word(n, support)
        for row in support:
            if losses[row] == 2:
                word = replace_en_with_ne(word, row)
        return word
    if family == "three_two_one_with_single":
        i = parameters[0]
        word = corner_word(n, support)
        word = replace_en_with_ne(word, i)
        word = replace_en_with_ne(word, i + 1)
        return replace_en_with_ne_at(word, 2 * i + 3)
    if family == "terminal_two_three_with_single":
        word = corner_word(n, support)
        word = replace_en_with_ne(word, n - 3)
        return replace_terminal_en_with_nn(word)
    if family == "terminal_two_one_three":
        word = corner_word(n, support)
        word = replace_en_with_ne(word, parameters[0])
        return replace_terminal_en_with_nn(word)
    if family == "terminal_three_three_singles":
        return replace_terminal_en_with_nn(corner_word(n, support))
    require(family == "terminal_three_three", reading)
    return replace_en_with_nn_at(corner_word(n, support), 2 * (n - 3) + 2)


def loss_type(losses: tuple[int, ...]) -> str:
    values = sorted((loss for loss in losses if loss), reverse=True)
    require(values and set(values) <= {1, 2, 3} and sum(values) == 7, losses)
    return "^".join(str(value) for value in values)


def reading_from_losses(
        n: int, losses: tuple[int, ...]) -> tuple[str, tuple[int, ...]]:
    """Canonical total-loss-vector inverse for every legal area-seven partition."""
    validate_order(n)
    require(len(losses) == n and sum(losses) == 7 and
            all(type(loss) is int and loss >= 0 for loss in losses), (n, losses))
    kind = loss_type(losses)
    nonzero = [(row, loss) for row, loss in enumerate(losses) if loss]
    if kind == "1^1^1^1^1^1^1":
        return "seven_corners", tuple(row for row, _loss in nonzero)
    if kind == "2^1^1^1^1^1":
        heavy = [row for row, loss in nonzero if loss == 2]
        require(len(heavy) == 1, (n, losses))
        h = heavy[0]
        require(h + 1 < n and losses[h + 1] == 1, (n, losses))
        singles = tuple(row for row, loss in nonzero
                        if loss == 1 and row != h + 1)
        return "two_one_four_singles", (h, *singles)
    if kind == "2^2^1^1^1":
        heavy = tuple(row for row, loss in nonzero if loss == 2)
        require(len(heavy) == 2, (n, losses))
        if heavy[1] == heavy[0] + 1:
            h = heavy[0]
            require(h + 2 < n and losses[h + 2] == 1, (n, losses))
            extras = tuple(row for row, loss in nonzero
                           if loss == 1 and row != h + 2)
            require(len(extras) == 2, (n, losses))
            return "two_two_one_two_singles", (h, *extras)
        h, k = heavy
        require(losses[h + 1] == losses[k + 1] == 1, (n, losses))
        extras = tuple(row for row, loss in nonzero
                       if loss == 1 and row not in (h + 1, k + 1))
        require(len(extras) == 1, (n, losses))
        return "separated_two_one_blocks_with_single", (h, k, extras[0])
    if kind == "2^2^2^1":
        heavy = tuple(row for row, loss in nonzero if loss == 2)
        singles = tuple(row for row, loss in nonzero if loss == 1)
        require(len(heavy) == 3 and len(singles) == 1 and
                heavy == (heavy[0], heavy[0] + 1, heavy[0] + 2) and
                singles == (heavy[0] + 3,), (n, losses))
        return "two_two_two_one", (heavy[0],)
    if kind == "3^2^1^1":
        three = [row for row, loss in nonzero if loss == 3]
        two = [row for row, loss in nonzero if loss == 2]
        singles = tuple(row for row, loss in nonzero if loss == 1)
        require(len(three) == len(two) == 1 and len(singles) == 2, (n, losses))
        a, b = three[0], two[0]
        if b == a + 1 and losses[a + 2] == 1:
            extras = tuple(row for row in singles if row != a + 2)
            require(len(extras) == 1, (n, losses))
            return "three_two_one_with_single", (a, extras[0])
        require(a == n - 2 and losses[n - 1] == 1, (n, losses))
        earlier = tuple(row for row in singles if row != n - 1)
        require(len(earlier) == 1, (n, losses))
        if b == n - 3:
            return "terminal_two_three_with_single", earlier
        require(losses[b + 1] == 1 and earlier == (b + 1,), (n, losses))
        return "terminal_two_one_three", (b,)
    if kind == "3^1^1^1^1":
        three = [row for row, loss in nonzero if loss == 3]
        singles = tuple(row for row, loss in nonzero if loss == 1)
        require(three == [n - 2] and len(singles) == 4 and
                singles[-1] == n - 1, (n, losses))
        return "terminal_three_three_singles", singles[:-1]
    require(kind == "3^3^1" and
            tuple(nonzero) == ((n - 3, 3), (n - 2, 3), (n - 1, 1)),
            (n, losses))
    return "terminal_three_three", ()


def area_seven_loss_partitions(n: int):
    """Stream all fitted strict partitions of area seven by unit staircase losses."""
    validate_order(n)
    staircase_rows = staircase(n)
    losses = [0] * n

    def visit(row: int, previous: int | None, remaining: int):
        if (n - row) ** 2 == remaining:
            partition = tuple(staircase_rows[i] - losses[i] for i in range(row))
            require(all(value > 0 for value in partition) and
                    all(partition[i] > partition[i + 1]
                        for i in range(len(partition) - 1)) and
                    n * n - sum(partition) == 7, (n, row, partition))
            yield partition
        if row == n:
            return
        current = staircase_rows[row]
        low = max(0, 0 if previous is None else current - previous + 1)
        high = min(remaining, current - 1)
        for loss in range(low, high + 1):
            losses[row] = loss
            yield from visit(row + 1, current - loss, remaining - loss)
        losses[row] = 0

    yield from visit(0, None, 7)


def record_from_reading(
        n: int, reading: tuple[str, tuple[int, ...]],
        check_strict_inverse: bool = False) -> dict:
    losses = losses_from_reading(n, reading)
    partition = partition_from_losses(n, losses)
    word = word_from_reading(n, reading)
    actual = path_record(word)
    require(actual["area"] == 7, (n, reading, actual))
    if check_strict_inverse:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word, (n, reading, partition))
    return {"family": reading[0], "parameters": list(reading[1]),
            "loss_type": FAMILY_LOSS_TYPES[reading[0]],
            "loss_vector": list(loss_vector(n, losses)),
            "strict_partition": list(partition), "word": word,
            "area": actual["area"],
            "descent_positions": list(actual["descent_positions"]),
            "strict_inverse_checked": check_strict_inverse}


def family_count(n: int, family: str) -> int:
    """Exact arbitrary-order raw count; every parameter gives a distinct loss vector."""
    validate_order(n)
    require(family in FAMILIES, family)
    if family == "seven_corners":
        return safe_binomial(n, 7)
    if family == "two_one_four_singles":
        return (n - 1) * safe_binomial(n - 2, 4) if n >= 6 else 0
    if family == "separated_two_one_blocks_with_single":
        return (n - 4) * safe_binomial(n - 2, 2) if n >= 5 else 0
    if family == "two_two_one_two_singles":
        return (n - 2) * safe_binomial(n - 3, 2) if n >= 5 else 0
    if family == "two_two_two_one":
        return n - 3 if n >= 4 else 0
    if family == "three_two_one_with_single":
        return (n - 2) * (n - 3) if n >= 4 else 0
    if family in ("terminal_two_three_with_single", "terminal_two_one_three"):
        return n - 3 if n >= 4 else 0
    if family == "terminal_three_three_singles":
        return safe_binomial(n - 2, 3)
    return int(n >= 3)


def family_counts(n: int) -> dict[str, int]:
    return {family: family_count(n, family) for family in FAMILIES}


def area_seven_path_count(n: int) -> int:
    """P_7(n), including safe vanishing conventions below the minimal orders."""
    return sum(family_counts(n).values())


def representative_reading(
        n: int, family: str) -> tuple[str, tuple[int, ...]] | None:
    validate_order(n)
    require(family in FAMILIES, family)
    if family_count(n, family) == 0:
        return None
    parameters = {
        "seven_corners": (0, 1, 2, 3, 4, 5, 6),
        "two_one_four_singles": (0, 2, 3, 4, 5),
        "separated_two_one_blocks_with_single": (0, 2, 4),
        "two_two_one_two_singles": (0, 3, 4),
        "two_two_two_one": (0,),
        "three_two_one_with_single": (0, 3),
        "terminal_two_three_with_single": (0,),
        "terminal_two_one_three": (0,),
        "terminal_three_three_singles": (0, 1, 2),
        "terminal_three_three": (),
    }[family]
    reading = (family, parameters)
    losses_from_reading(n, reading)
    return reading


def _collision_example(n: int, signature: tuple[int, ...],
                       readings: list[tuple[str, tuple[int, ...]]]) -> dict:
    rows = [record_from_reading(n, reading, True) for reading in readings]
    require(len({row["word"] for row in rows}) == len(rows) == len(readings) and
            all(tuple(row["descent_positions"]) == signature for row in rows),
            (n, signature, readings))
    return {"descent_positions": list(signature), "fiber_size": len(rows),
            "readings": [{"family": reading[0], "parameters": list(reading[1])}
                         for reading in readings],
            "words": [row["word"] for row in rows],
            "strict_inverse_checked_for_every_member": True}


@functools.lru_cache(maxsize=None)
def complete_census(n: int, include_collisions: bool) -> dict:
    """Exact finite census; collision fields exist only when include_collisions=True."""
    require(n in COMPLETE_COUNT_CENSUS_ORDERS and type(include_collisions) is bool,
            (n, include_collisions))
    require(not include_collisions or n in COMPLETE_COLLISION_CENSUS_ORDERS, n)
    path_count = 0
    losses_seen = collections.Counter()
    families_seen = collections.Counter()
    fibers = ({} if include_collisions else None)
    staircase_rows = staircase(n)
    for partition in area_seven_loss_partitions(n):
        losses = tuple(staircase_rows[row] -
                       (partition[row] if row < len(partition) else 0)
                       for row in range(n))
        reading = reading_from_losses(n, losses)
        require(loss_vector(n, losses_from_reading(n, reading)) == losses,
                (n, partition, reading))
        record = record_from_reading(n, reading, False)
        require(tuple(record["strict_partition"]) == partition,
                (n, partition, reading))
        path_count += 1
        kind = loss_type(losses)
        losses_seen[kind] += 1
        families_seen[reading[0]] += 1
        if fibers is not None:
            signature = tuple(record["descent_positions"])
            fibers.setdefault(signature, []).append(reading)
    require(path_count == EXPECTED_PATH_COUNTS[n] == area_seven_path_count(n),
            (n, path_count, area_seven_path_count(n)))
    require(dict(families_seen) == {key: value for key, value in family_counts(n).items()
                                    if value}, (n, families_seen, family_counts(n)))
    result = {
        "order": n, "complete_area_seven_actual_path_count": path_count,
        "strict_partition_path_bijection_used": True,
        "full_ballot_path_set_enumerated": False,
        "all_loss_vectors_have_exactly_one_canonical_reading": True,
        "all_explicit_words_match_their_strict_partitions": True,
        "loss_family_path_counts": dict(sorted(losses_seen.items())),
        "geometric_family_path_counts": dict(sorted(families_seen.items())),
        "finite_evidence_not_the_arbitrary_order_proof": True,
        "full_signature_census_performed": include_collisions,
    }
    if fibers is not None:
        sizes = collections.Counter(len(members) for members in fibers.values())
        collisions = {signature: members for signature, members in fibers.items()
                      if len(members) >= 2}
        collision_family_counts = collections.Counter()
        for members in collisions.values():
            label = "+".join(sorted(reading[0] for reading in members))
            collision_family_counts[label] += 1
        examples = [_collision_example(n, signature, collisions[signature])
                    for signature in sorted(collisions)[:5]]
        key_count = len(fibers)
        result.update({
            "complete_area_seven_key_count_in_this_finite_census": key_count,
            "finite_key_deficit": path_count - key_count,
            "finite_collision_key_count": len(collisions),
            "finite_singleton_key_count": sizes[1],
            "finite_fiber_size_histogram": {str(size): sizes[size]
                                             for size in sorted(sizes)},
            "finite_maximum_fiber_size": max(sizes, default=0),
            "finite_collision_family_histogram": dict(sorted(collision_family_counts.items())),
            "first_five_collision_examples_by_signature": examples,
            "arbitrary_order_collision_classification_claimed": False,
        })
    return result


def formula_replays() -> list[dict]:
    rows = []
    for n in FORMULA_REPLAY_ORDERS:
        counts = family_counts(n)
        rows.append({"order": n, "family_counts": counts,
                     "area_seven_path_count": area_seven_path_count(n),
                     "complete_loss_partition_enumeration_performed":
                         n in COMPLETE_COUNT_CENSUS_ORDERS,
                     "strict_partition_inverse_replayed": False,
                     "formula_evaluation_not_a_new_finite_census": n > 22})
    return rows


def strict_inverse_replays() -> list[dict]:
    rows = []
    for n in STRICT_REPLAY_ORDERS:
        records = []
        for family in FAMILIES:
            reading = representative_reading(n, family)
            if reading is not None:
                records.append(record_from_reading(n, reading, True))
        rows.append({"order": n, "family_count": len(records),
                     "records": records,
                     "one_representative_per_nonempty_geometric_family": True,
                     "full_area_seven_fiber_enumerated": False})
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "range": "every integer order n>=1, with explicit zero conventions below each family's minimal order",
        "loss_coordinates": "lambda_i=2n-1-2i-beta_i; sum beta_i=7; strictness between two existing parts is beta_i<=beta_(i+1)+1",
        "omitted_tail": "q=n-len(lambda) has omitted staircase size q^2, hence q is 0,1,2",
        "loss_at_most_three": "for q=2 the existing loss total is three and the omitted losses are 3,1. For q=1 the existing total is six; a loss at least four either cannot occur at the last existing row n-2, whose staircase part is three, or forces a following loss at least three, already exceeding six. For q=0 the last nonzero loss is at most one, so a loss beta>=4 forces a suffix at least beta,beta-1,...,1 of size at least ten. Thus every loss is at most three",
        "seven_loss_multisets": list(LOSS_TYPES),
        "decorated_losses": "losses at most two are exactly the general decorations. They give seven corners, one heavy row with four ordinary singles, two separated (2,1) blocks with one extra single, one (2,2,1) block with two extra singles, or one contiguous (2,2,2,1) block",
        "two_two_two_one_forced_run": "with support size four and three heavy rows, each maximal heavy run needs a following ordinary support row; three heavy rows in two or more runs would require at least five support rows, so the only shape is (2,2,2,1)",
        "three_two_one_one_split": "the loss multiset 3,2,1,1 has exactly three geometries. If loss three is positive, strictness forces the following existing loss two; either the full losses contain a contiguous (3,2,1) block with one arbitrary outside single, including the case where the block ends in the omitted last row, or we are in a terminal-zero case. In the latter, loss three is at n-2: loss two is either at n-3 with one arbitrary earlier single, or forms a (2,1) block before the terminal zero. The terminal zero-tail losses 3,1 are always included in the full loss vector",
        "three_one_four_terminal": "loss three cannot be followed by an existing part because no loss at least two remains. Since a tail of length at least three has size at least nine, it must be at n-2 and begin a zero tail of length two with losses 3,1. The other three losses one are arbitrary existing singles before it",
        "three_three_one_exception": "the second loss three cannot be followed by an existing part, so it begins the size-four terminal zero tail at n-2 followed by loss one. Strictness forces the first loss three into row n-3. The explicit word replaces the internal EN at 2(n-3)+2 by NN",
        "path_bijection": "the global root-filter bijection identifies fitted strict partitions with actual shifted ballot paths and preserves area=n^2-|lambda|; all ten explicit word constructors are checked against strict inversion in the formal replays",
        "family_counts": {
            "seven_corners": "C(n,7)",
            "two_one_four_singles": "(n-1)C(n-2,4) for n>=6, else zero",
            "separated_two_one_blocks_with_single": "(n-4)C(n-2,2) for n>=5, else zero",
            "two_two_one_two_singles": "(n-2)C(n-3,2) for n>=5, else zero",
            "two_two_two_one": "n-3 for n>=4, else zero",
            "three_two_one_with_single": "(n-2)(n-3) for n>=4, else zero",
            "terminal_two_three_with_single": "n-3 for n>=4, else zero",
            "terminal_two_one_three": "n-3 for n>=4, else zero",
            "terminal_three_three_singles": "C(n-2,3)",
            "terminal_three_three": "1 for n>=3, else zero"
        },
        "total_path_count": (
            "P_7(n)=C(n,7)+(n-1)C(n-2,4)+(n-2)(n-3)(n-4)"
            "+n(n-3)+C(n-2,3)+(n-3)+1 for n>=3; P_7(1)=P_7(2)=0. "
            "The two order-two D terms have equal counts, and the three 3,2,1,1 terms sum to n(n-3)"
        ),
        "count_examples": "P_7(3)=1, P_7(8)=299, P_7(13)=6972, P_7(21)=200980, P_7(22)=280707",
        "round217_compatibility": "the seven-corner and two-one-four-single readings are exactly the Q/H inputs of the Round-217 high-even theorem; this round does not alter that theorem or its zero lower-bound increment",
        "scope_boundary": "this is a complete arbitrary-order path/loss-family and path-count theorem. It is not a complete arbitrary-order full-descent signature decoder or collision classification, and it constructs no natural area partner or actual individual second exponent"
    }


def metadata() -> dict:
    return {
        "round": 218, "section": 224, "date": "2026-12-09",
        "title": "面积七损失族完备性与任意阶路径计数",
        "fixed_key_for_finite_censuses": "K(D)=(area(D),Des(T(D))) restricted to area(D)=7",
        "independent_structure_source": "staircase-loss recurrences, omitted-tail size q^2, general decorations, three terminal loss geometries, explicit EN/NN word constructions, and the strict-partition/path bijection",
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "old_formal_witnesses_modified": False,
        "github_uploaded": False, "update_package_created": False,
        "next_round_started": False, "tentative_packaging_round": 220,
        "round217_witness_sha256": "4884933170e0eecb585bf1e6c6c7f350e65d746566d1aefdda33ecee870dfcdd",
        "independent_replay_scope": "standard-library paths, area, NE/tableau descents, strict diagrams and inverses, all ten readings, canonical loss inversion, full path counts through order 22, and full finite signature censuses through order 16"
    }


def build_analysis() -> dict:
    censuses = [complete_census(n, n in COMPLETE_COLLISION_CENSUS_ORDERS)
                for n in COMPLETE_COUNT_CENSUS_ORDERS]
    formulas = formula_replays()
    strict_replays = strict_inverse_replays()
    finite_collision_total = sum(row.get("finite_collision_key_count", 0)
                                 for row in censuses)
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "complete_area_seven_path_censuses": censuses,
        "closed_form_formula_replays": formulas,
        "one_representative_per_family_strict_inverse_replays": strict_replays,
        "summary": {
            "geometric_family_count": 10, "loss_multiset_count": 7,
            "arbitrary_order_path_classification_proved": True,
            "arbitrary_order_path_count_proved": True,
            "complete_count_census_order_range": [1, 22],
            "complete_count_census_path_total": sum(EXPECTED_PATH_COUNTS.values()),
            "full_signature_census_order_range": [1, 16],
            "full_signature_census_path_total": sum(EXPECTED_PATH_COUNTS[n]
                                                     for n in range(1, 17)),
            "finite_collision_key_total_over_all_census_orders": finite_collision_total,
            "formula_replay_count": len(formulas),
            "strict_inverse_replay_order_count": len(strict_replays),
            "arbitrary_order_collision_classification_claimed": False,
            "arbitrary_order_key_count_claimed": False,
            "round217_lower_bound_changed": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_constructed": False,
            "arbitrary_order_actual_saved_target_constructed": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }
# ROUND218_SHARED_BODY_END


def validate_against_round217() -> None:
    require(previous.metadata()["round"] == 217, "Round-217 predecessor mismatch")
    previous.validate_against_round216()
    require(previous.EXPECTED_COMPLETE_CENSUS_COUNTS[21] == EXPECTED_PATH_COUNTS[21] and
            previous.EXPECTED_COMPLETE_CENSUS_COUNTS[22] == EXPECTED_PATH_COUNTS[22],
            "Round-217 area-seven census counts changed")
    require(sum(1 for _ in area_seven_loss_partitions(13)) == EXPECTED_PATH_COUNTS[13],
            "order-thirteen Round-209/217 compatibility failure")


def write_new(result: dict, path: Path = DEFAULT_WITNESS) -> None:
    require(not path.exists(), f"refusing to overwrite formal witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), path)
    validate_against_round217()
    rebuilt = build_analysis()
    require(rebuilt == result and canonical_bytes(rebuilt) == raw, path)
    return {"round": result["metadata"]["round"], "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest(), "verified": True}


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--write-new", action="store_true")
    arguments = parser.parse_args(argv)
    if arguments.verify:
        print(json.dumps(verify_witness(), ensure_ascii=False, sort_keys=True))
        return 0
    validate_against_round217()
    result = build_analysis()
    if arguments.write_new:
        write_new(result)
    else:
        sys.stdout.buffer.write(canonical_bytes(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
