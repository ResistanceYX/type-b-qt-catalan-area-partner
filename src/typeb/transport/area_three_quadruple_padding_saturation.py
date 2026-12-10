#!/usr/bin/env python3
"""Round 217: exact singleton saturation of 155 selected fibers at four paddings.

A loss-constrained strict-partition census, rather than enumeration of the full
ballot set, gives exact finite fibers at orders 21 and 22.  Arbitrary-order
saturation is proved separately by a coarse area-seven loss classification in
the high-even-descent scope, the general decorated signature, and an isolated
heavy-block zero-row argument.  This is not a complete area-seven collision
classification.  No target coefficients or solver are used.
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

from . import area_three_triple_padding_saturation as previous
from . import area_three_source_reverse_transport as transport
from . import inert_corner_collision_propagation as decoration

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-three-quadruple-padding-saturation.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes
path_record = previous.path_record
root_filter_partition = previous.root_filter_partition
path_from_partition = previous.path_from_partition
generalized_word = previous.generalized_word
generalized_partition = previous.generalized_partition
generalized_signature = previous.generalized_signature
validate_order = previous.validate_order
safe_binomial = previous.safe_binomial
run_successors = previous.run_successors
odd_zero_rows = previous.odd_zero_rows


def area_three_record(n: int, family: str, parameters: tuple[int, ...], check: bool) -> dict:
    return transport.record_from_family(n, (family, parameters), check)


# ROUND217_SHARED_BODY_START
BASE_INPUT = previous.BASE_INPUT
FULL_REPLAY_ORDERS = tuple(range(21, 25))
COMPLETE_CENSUS_ORDERS = (21, 22)
HIGH_ORDER_REPLAY_ORDERS = (50, 100, 1000)
EXPECTED_BASE_FAMILY_COUNTS = {"triple_corner": 147, "adjacent_two_one": 8}
EXPECTED_LIFTED_FAMILY_COUNTS = {"seven_corners": 147, "two_one_four_singles": 8}
BASE_HEAVY_OFFSETS = previous.BASE_HEAVY_OFFSETS
EXPECTED_COMPLETE_CENSUS_COUNTS = {21: 200980, 22: 280707}


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def validate_rows(n: int, rows: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n)
    require(type(rows) is tuple and list(rows) == sorted(set(rows)) and
            all(type(row) is int and 0 <= row < n for row in rows), (n, rows))
    return rows


def reading_decoration(
        n: int, reading: tuple[str, tuple[int, ...]]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Return support and heavy rows for the two high-even area-seven families."""
    validate_order(n, 21)
    family, parameters = reading
    if family == "seven_corners":
        require(len(parameters) == 7, reading)
        support = validate_rows(n, tuple(parameters))
        require(len(support) == 7, reading)
        return support, ()
    require(family == "two_one_four_singles" and len(parameters) == 5, reading)
    h, singles = parameters[0], tuple(parameters[1:])
    require(type(h) is int and 0 <= h <= n - 2, reading)
    singles = validate_rows(n, singles)
    require(len(singles) == 4 and not {h, h + 1} & set(singles), reading)
    support = tuple(sorted((h, h + 1, *singles)))
    require(len(support) == 6, reading)
    return support, (h,)


def area_seven_partition(n: int, reading: tuple[str, tuple[int, ...]]) -> tuple[int, ...]:
    support, heavy = reading_decoration(n, reading)
    partition = decoration.decorated_partition(n, support, heavy)
    require(n * n - sum(partition) == 7, (n, reading))
    return partition


def area_seven_components(
        n: int, reading: tuple[str, tuple[int, ...]]) -> tuple[set[int], set[int]]:
    support, heavy = reading_decoration(n, reading)
    return decoration.decorated_components(n, support, heavy)


def area_seven_signature_fast(
        n: int, reading: tuple[str, tuple[int, ...]]) -> tuple[int, ...]:
    """The proved Z/E formula, without rebuilding the strict partition in a census."""
    validate_order(n, 21)
    family, parameters = reading
    if family == "seven_corners":
        support = validate_rows(n, tuple(parameters))
        require(len(support) == 7, reading)
        heavy = ()
    else:
        require(family == "two_one_four_singles" and len(parameters) == 5, reading)
        h = parameters[0]
        singles = tuple(parameters[1:])
        require(type(h) is int and 0 <= h <= n - 2, reading)
        require(validate_rows(n, singles) == singles and len(singles) == 4 and
                not {h, h + 1} & set(singles), reading)
        support = tuple(sorted((h, h + 1, *singles)))
        heavy = (h,)
    heavy_set = set(heavy)
    zero = ((set(support) - {row + 1 for row in heavy}) |
            run_successors(n, support))
    even = {2 * row + 2 for row in support
            if row < n - 1 and row not in heavy_set and row - 1 not in heavy_set}
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(odd | even))


def area_seven_record(
        n: int, reading: tuple[str, tuple[int, ...]], check: bool) -> dict:
    support, heavy = reading_decoration(n, reading)
    partition = area_seven_partition(n, reading)
    record = decoration.decorated_record(n, support, heavy, check, include_partition=True)
    require(tuple(record["strict_partition"]) == partition and record["area"] == 7 and
            tuple(record["descent_positions"]) == area_seven_signature_fast(n, reading),
            (n, reading, record))
    return {"family": reading[0], "parameters": list(reading[1]), **record}


def decode_area_seven_high_even_signature_slow(
        n: int, signature: list[int]) -> list[tuple[str, tuple[int, ...]]]:
    """Complete inverse in the proved high-even scope; reject every other input."""
    validate_order(n, 21)
    require(type(signature) is list and
            all(type(position) is int for position in signature), (n, signature))
    require(signature == sorted(set(signature)) and
            all(1 <= position < 2 * n for position in signature), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    require(len(even) >= 4, (n, signature, "outside the high-even scope"))
    candidates = []
    if len(even) in (6, 7):
        rows = [(position - 2) // 2 for position in even]
        if len(rows) == 6:
            rows.append(n - 1)
        if (len(rows) == 7 and rows == sorted(set(rows)) and
                0 <= rows[0] <= rows[-1] < n):
            reading = ("seven_corners", tuple(rows))
            if tuple(signature) == area_seven_signature_fast(n, reading):
                candidates.append(reading)
    elif len(even) == 4:
        singles = tuple((position - 2) // 2 for position in even)
        if (singles == tuple(sorted(set(singles))) and
                0 <= singles[0] <= singles[-1] < n - 1):
            for h in range(n - 1):
                if {h, h + 1} & set(singles):
                    continue
                reading = ("two_one_four_singles", (h, *singles))
                if tuple(signature) == area_seven_signature_fast(n, reading):
                    candidates.append(reading)
    return sorted(set(candidates))


def decode_area_seven_high_even_signature(
        n: int, signature: list[int]) -> list[tuple[str, tuple[int, ...]]]:
    """Equivalent H scan using odd-zero rows as a non-candidate-eliminating screen.

    The screen only avoids signature construction on rows whose already proved Z
    set differs.  Every accepted candidate is checked against the full signature.
    """
    validate_order(n, 21)
    require(type(signature) is list and signature == sorted(set(signature)) and
            all(type(position) is int and 1 <= position < 2 * n for position in signature),
            (n, signature))
    even = [position for position in signature if position % 2 == 0]
    require(len(even) >= 4, (n, signature, "outside the high-even scope"))
    if len(even) != 4:
        return decode_area_seven_high_even_signature_slow(n, signature)
    singles = tuple((position - 2) // 2 for position in even)
    if not (singles == tuple(sorted(set(singles))) and
            0 <= singles[0] <= singles[-1] < n - 1):
        return []
    target_zero = set(odd_zero_rows(n, signature))
    candidates = []
    for h in range(n - 1):
        if {h, h + 1} & set(singles):
            continue
        support = tuple(sorted((h, h + 1, *singles)))
        zero = (set(support) - {h + 1}) | run_successors(n, support)
        if zero != target_zero:
            continue
        reading = ("two_one_four_singles", (h, *singles))
        if tuple(signature) == area_seven_signature_fast(n, reading):
            candidates.append(reading)
    return sorted(set(candidates))


def quadruple_padding_cell_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return safe_binomial(n - 17, 4)


def is_quadruple_padding_cell(n: int, F: tuple[int, int, int, int]) -> bool:
    return (type(n) is int and n >= 21 and type(F) is tuple and len(F) == 4 and
            all(type(row) is int for row in F) and
            0 <= F[0] and all(right - left >= 2 for left, right in zip(F, F[1:])) and
            F[-1] <= n - 15)


def quadruple_padding_cell_by_index(n: int, index: int) -> tuple[int, int, int, int]:
    """Lexicographic unranking through (a,b,c,d) |-> (a,b-1,c-2,d-3)."""
    require(type(index) is int and 0 <= index < quadruple_padding_cell_count(n),
            (n, index))
    size = n - 17
    ordinary = []
    start = 0
    for position in range(4):
        remaining = 4 - position
        for value in range(start, size - remaining + 1):
            count = safe_binomial(size - value - 1, remaining - 1)
            if index < count:
                ordinary.append(value)
                start = value + 1
                break
            index -= count
        else:
            require(False, (n, index, ordinary))
    result = tuple(value + position for position, value in enumerate(ordinary))
    require(is_quadruple_padding_cell(n, result), (n, index, result))
    return result


def quadruple_padding_cells(n: int) -> tuple[tuple[int, int, int, int], ...]:
    require(type(n) is int and n >= 1, n)
    if n < 21:
        return ()
    return tuple(quadruple_padding_cell_by_index(n, index)
                 for index in range(quadruple_padding_cell_count(n)))


def low_even_rows(k: int, signature: tuple[int, ...]) -> tuple[int, ...]:
    require(type(k) is int and k >= 0 and type(signature) is tuple, (k, signature))
    return tuple((position - 2) // 2 for position in signature
                 if position % 2 == 0 and 2 <= position <= 2 * k)


def mapped_reading(
        n: int, F: tuple[int, int, int, int], family: str,
        parameters: tuple[int, ...]) -> tuple[str, tuple[int, ...]]:
    require(is_quadruple_padding_cell(n, F), (n, F))
    k = n - 13
    if family == "triple_corner":
        require(len(parameters) == 3, parameters)
        i, j, h = parameters
        require(0 <= i < j < h < 13, parameters)
        rows = tuple(F) + (k + i, k + j, k + h)
        require(len(rows) == 7 and list(rows) == sorted(set(rows)) and rows[-1] < n,
                (n, F, parameters, rows))
        return "seven_corners", rows
    require(family == "adjacent_two_one" and len(parameters) == 1,
            (family, parameters))
    i = parameters[0]
    require(i in BASE_HEAVY_OFFSETS, i)
    h = k + i
    require(n - 10 <= h <= n - 2 and not {h, h + 1} & set(F), (n, F, i, h))
    return "two_one_four_singles", (h, *F)


def base_census() -> dict:
    rows = []
    counts = collections.Counter()
    for code, family, parameters, signature, word in BASE_INPUT:
        record = area_three_record(13, family, parameters, True)
        require(record["word"] == word and record["area"] == 3 and
                tuple(record["descent_positions"]) == signature and
                record["strict_inverse_checked"], (code, record))
        counts[family] += 1
        rows.append({"source_key_code": code, "base_family": family,
                     "base_parameters": list(parameters),
                     "base_descent_positions": list(signature),
                     "base_word": word, "base_area": 3, "base_fiber_size": 1,
                     "base_strict_partition": record["strict_partition"]})
    require(len(rows) == 155 and dict(counts) == EXPECTED_BASE_FAMILY_COUNTS, counts)
    require(len({row["source_key_code"] for row in rows}) == 155 and
            len({row["base_word"] for row in rows}) == 155 and
            len({tuple(row["base_descent_positions"]) for row in rows}) == 155, rows)
    require([row["source_key_code"] for row in rows] ==
            [f"ts{index:03d}" for index in range(1, 156)], rows)
    return {"order": 13, "source_key_count": 155, "source_path_count": 155,
            "source_family_counts": dict(counts), "fixed_input_used": True,
            "complete_area_three_decoder_checked": True, "source_keys": rows}


def symbolic_certificates() -> list[dict]:
    rows = []
    for code, family, parameters, _signature, _word in BASE_INPUT:
        if family == "triple_corner":
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "seven_corners",
                         "lifted_parameter_formula": "(r,s,t,u,k+i,k+j,k+h)",
                         "quadruple_padding_count": 4,
                         "lifted_even_descent_count": "six or seven",
                         "collision_exclusion": "the even set recovers all seven rows, appending n-1 exactly when needed; every other area-seven loss family has at most three even descents",
                         "exact_singleton_at_every_order": True})
        else:
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "two_one_four_singles",
                         "lifted_parameter_formula": "(k+i,r,s,t,u)",
                         "heavy_row_formula": "n-13+i",
                         "heavy_row_minimum": "n-10",
                         "ordinary_single_rows": "F={r,s,t,u}",
                         "quadruple_padding_count": 4,
                         "lifted_even_descent_count": 4,
                         "collision_exclusion": "the four even descents recover F; any alternative heavy start is at least n-13 and isolated from F, and equality of the high zero-row increments forces the same start",
                         "exact_singleton_at_every_order": True})
    require(len(rows) == 155 and
            collections.Counter(row["lifted_family"] for row in rows) ==
            EXPECTED_LIFTED_FAMILY_COUNTS, rows)
    return rows


def unit_replay(n: int, F: tuple[int, int, int, int], check_strict_inverse: bool,
                optimized: bool = True) -> dict:
    require(type(check_strict_inverse) is bool and type(optimized) is bool and
            is_quadruple_padding_cell(n, F), (n, F, check_strict_inverse, optimized))
    k = n - 13
    certificates = []
    family_counts = collections.Counter()
    for code, base_family, parameters, base_signature, base_word in BASE_INPUT:
        reading = mapped_reading(n, F, base_family, parameters)
        mapped = area_seven_record(n, reading, check_strict_inverse)
        constructed = generalized_word(n, base_word, F)
        base_partition = root_filter_partition(13, base_word)
        partition = generalized_partition(n, base_partition, F)
        signature = generalized_signature(k, base_signature, F)
        actual = path_record(constructed)
        require(mapped["word"] == constructed and
                mapped["area"] == actual["area"] == 7 and
                tuple(mapped["descent_positions"]) ==
                tuple(actual["descent_positions"]) == signature and
                tuple(mapped["strict_partition"]) == partition,
                (n, F, code, reading))
        decoder = (decode_area_seven_high_even_signature if optimized else
                   decode_area_seven_high_even_signature_slow)
        require(decoder(n, list(signature)) == [reading],
                (n, F, code, reading, decoder(n, list(signature))))
        if check_strict_inverse:
            require(root_filter_partition(n, constructed) == partition and
                    path_from_partition(n, partition) == constructed, (n, F, code))
        require(low_even_rows(k, signature) == F, (n, F, code, signature))
        family, lifted_parameters = reading
        family_counts[family] += 1
        certificates.append({"source_key_code": code, "base_family": base_family,
                             "base_parameters": list(parameters),
                             "lifted_family": family,
                             "lifted_parameters": list(lifted_parameters),
                             "descent_positions": list(signature),
                             "actual_words": [constructed],
                             "actual_global_fiber_size": 1, "actual_key_deficit": 0,
                             "is_actual_collision_key": False,
                             "additional_actual_source_words": [],
                             "additional_actual_source_word_count": 0,
                             "strict_inverse_checked": check_strict_inverse,
                             "complete_area_seven_high_even_decoder_checked": True,
                             "optimized_odd_zero_screen_used": optimized,
                             "exact_singleton_at_this_unit": True})
    require(dict(family_counts) == EXPECTED_LIFTED_FAMILY_COUNTS and
            len({tuple(row["descent_positions"]) for row in certificates}) == 155 and
            len({row["actual_words"][0] for row in certificates}) == 155,
            (n, F, family_counts))
    return {"order": n, "k": k, "padding_rows": list(F), "padding_size": 4,
            "source_area": 7, "selected_source_key_count": 155,
            "selected_source_path_count": 155,
            "source_family_counts": dict(family_counts),
            "actual_collision_key_count": 0, "actual_key_deficit": 0,
            "additional_actual_source_word_count": 0,
            "all_155_fibers_exact_singletons": True,
            "all_strict_inverses_checked": check_strict_inverse,
            "optimized_odd_zero_screen_used": optimized,
            "low_even_rows": list(F),
            "low_even_descents": [2 * row + 2 for row in F],
            "inherited_ten_family_separation_from_round213": True,
            "fiber_certificates": certificates}


def check_cross_unit_replays(rows: list[dict]) -> None:
    for n in sorted({row["order"] for row in rows}):
        selected = [row for row in rows if row["order"] == n]
        signatures = [tuple(certificate["descent_positions"])
                      for row in selected for certificate in row["fiber_certificates"]]
        words = [certificate["actual_words"][0]
                 for row in selected for certificate in row["fiber_certificates"]]
        require(len(signatures) == len(set(signatures)) == 155 * len(selected),
                (n, "cross-unit signatures"))
        require(len(words) == len(set(words)) == 155 * len(selected),
                (n, "cross-unit words"))
        for row in selected:
            require(tuple(row["low_even_rows"]) == tuple(row["padding_rows"]), row)


def finite_replays() -> list[dict]:
    rows = [unit_replay(n, F, True) for n in FULL_REPLAY_ORDERS
            for F in quadruple_padding_cells(n)]
    require(len(rows) == 56 and
            sum(row["selected_source_key_count"] for row in rows) == 8680,
            len(rows))
    check_cross_unit_replays(rows)
    return rows


def high_order_replays() -> list[dict]:
    rows = []
    for n in HIGH_ORDER_REPLAY_ORDERS:
        count = quadruple_padding_cell_count(n)
        selected = {quadruple_padding_cell_by_index(n, index)
                    for index in (0, count // 2, count - 1)}
        for F in sorted(selected):
            rows.append(unit_replay(n, F, False))
    require(len(rows) == 9 and
            sum(row["selected_source_key_count"] for row in rows) == 1395,
            len(rows))
    check_cross_unit_replays(rows)
    return rows


def area_seven_loss_partitions(n: int):
    """Stream every fitted strict partition of area seven by staircase losses.

    At a positive part, loss=s_i-lambda_i.  Strictness is exactly
    loss_i<=loss_(i+1)+1 while both parts exist.  Trimming to a zero tail is
    legal precisely when the omitted staircase size (n-row)^2 equals the
    remaining area.  The recursion branches on at most seven unit losses.
    """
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


def loss_type(losses: tuple[int, ...]) -> str:
    values = sorted((loss for loss in losses if loss), reverse=True)
    labels = {1: "1", 2: "2", 3: "3"}
    require(values and set(values) <= set(labels) and sum(values) == 7, losses)
    return "^".join(labels[value] for value in values)


def reading_from_area_seven_losses(
        n: int, losses: tuple[int, ...]) -> tuple[str, tuple[int, ...]] | None:
    """Recognize Q and H; every other loss vector is handled by strict inversion."""
    require(len(losses) == n and sum(losses) == 7, (n, losses))
    nonzero = [(row, loss) for row, loss in enumerate(losses) if loss]
    values = tuple(sorted((loss for _row, loss in nonzero), reverse=True))
    if values == (1,) * 7:
        return "seven_corners", tuple(row for row, _loss in nonzero)
    if values == (2, 1, 1, 1, 1, 1):
        heavy = [row for row, loss in nonzero if loss == 2]
        require(len(heavy) == 1, (n, losses))
        h = heavy[0]
        require(h + 1 < n and losses[h + 1] == 1, (n, losses))
        singles = tuple(row for row, loss in nonzero
                        if loss == 1 and row != h + 1)
        require(len(singles) == 4, (n, losses))
        return "two_one_four_singles", (h, *singles)
    return None


@functools.lru_cache(maxsize=None)
def complete_area_seven_census(n: int) -> dict:
    """Exact selected fibers from all area-seven strict partitions at one small order."""
    require(n in COMPLETE_CENSUS_ORDERS, n)
    units = [unit_replay(n, F, True) for F in quadruple_padding_cells(n)]
    check_cross_unit_replays(units)
    selected = {}
    for unit in units:
        F = tuple(unit["padding_rows"])
        for certificate in unit["fiber_certificates"]:
            signature = tuple(certificate["descent_positions"])
            require(signature not in selected, (n, signature))
            reading = (certificate["lifted_family"],
                       tuple(certificate["lifted_parameters"]))
            selected[signature] = (F, certificate["source_key_code"], reading,
                                   certificate["actual_words"][0])
    require(len(selected) == 155 * len(units), (n, len(selected)))
    actual_fibers = collections.defaultdict(list)
    family_counts = collections.Counter()
    parity_histograms = collections.defaultdict(collections.Counter)
    staircase_rows = staircase(n)
    path_count = 0
    for partition in area_seven_loss_partitions(n):
        path_count += 1
        losses = tuple(staircase_rows[row] -
                       (partition[row] if row < len(partition) else 0)
                       for row in range(n))
        require(sum(losses) == 7, (n, partition, losses))
        kind = loss_type(losses)
        family_counts[kind] += 1
        reading = reading_from_area_seven_losses(n, losses)
        if reading is not None:
            signature = area_seven_signature_fast(n, reading)
            word = (area_seven_record(n, reading, False)["word"]
                    if signature in selected else None)
        else:
            word = path_from_partition(n, partition)
            actual = path_record(word)
            require(actual["area"] == 7, (n, partition, actual))
            signature = tuple(actual["descent_positions"])
        even_count = sum(position % 2 == 0 for position in signature)
        parity_histograms[kind][even_count] += 1
        if reading is None:
            require(even_count <= 3, (n, partition, signature))
        if signature in selected:
            require(word is not None and root_filter_partition(n, word) == partition,
                    (n, signature, partition))
            actual_fibers[signature].append(word)
    require(path_count == EXPECTED_COMPLETE_CENSUS_COUNTS[n],
            (n, path_count, EXPECTED_COMPLETE_CENSUS_COUNTS[n]))
    fibers = []
    for signature, (F, code, reading, constructed) in sorted(
            selected.items(), key=lambda item: (item[1][0], item[1][1])):
        words = sorted(actual_fibers[signature])
        additional = sorted(set(words) - {constructed})
        require(words == [constructed] and not additional and
                decode_area_seven_high_even_signature(n, list(signature)) == [reading],
                (n, F, code, words, constructed))
        fibers.append({"padding_rows": list(F), "source_key_code": code,
                       "lifted_family": reading[0], "lifted_parameters": list(reading[1]),
                       "descent_positions": list(signature), "actual_words": words,
                       "actual_global_fiber_size": 1,
                       "additional_actual_source_words": additional,
                       "additional_actual_source_word_count": 0,
                       "actual_key_deficit": 0, "is_actual_collision_key": False})
    other_maximum = max((even_count for kind, histogram in parity_histograms.items()
                         if kind not in ("1^1^1^1^1^1^1", "2^1^1^1^1^1")
                         for even_count in histogram), default=0)
    require(other_maximum == 3, (n, other_maximum, parity_histograms))
    return {"order": n, "legal_quadruple_padding_unit_count": len(units),
            "complete_area_seven_strict_partition_count": path_count,
            "complete_area_seven_actual_path_count": path_count,
            "strict_partition_path_bijection_used": True,
            "full_ballot_path_set_enumerated": False,
            "loss_family_path_counts": dict(sorted(family_counts.items())),
            "loss_family_even_descent_histograms": {
                kind: {str(even_count): histogram[even_count]
                       for even_count in sorted(histogram)}
                for kind, histogram in sorted(parity_histograms.items())},
            "non_Q_H_maximum_even_descent_count": other_maximum,
            "selected_key_count": len(selected),
            "selected_fiber_size_histogram": {"1": len(selected)},
            "selected_additional_actual_word_count": 0,
            "selected_actual_collision_key_count": 0,
            "selected_actual_key_deficit": 0,
            "finite_evidence_not_the_arbitrary_order_proof": True,
            "selected_fibers": fibers}


@functools.lru_cache(maxsize=1)
def complete_area_seven_censuses() -> list[dict]:
    rows = [complete_area_seven_census(n) for n in COMPLETE_CENSUS_ORDERS]
    require(sum(row["complete_area_seven_actual_path_count"] for row in rows) == 481687 and
            sum(row["selected_key_count"] for row in rows) == 930, rows)
    return rows


def lower_bound_pair(n: int, area: int) -> tuple[int, int]:
    return previous.lower_bound_pair(n, area)


def lower_bound_replays() -> list[dict]:
    rows = []
    for n in range(13, 22):
        for area in range(3, 14):
            collision, deficit = lower_bound_pair(n, area)
            z213 = (safe_binomial(n - area - 10, area - 3)
                    if area >= 3 and n >= 2 * area + 7 else 0)
            if area == 7:
                require(z213 == quadruple_padding_cell_count(n),
                        (n, area, z213, quadruple_padding_cell_count(n)))
            rows.append({"order": n, "area": area,
                         "round216_collision_key_lower_bound": collision,
                         "round216_cardinality_weighted_deficit_lower_bound": deficit,
                         "round217_collision_key_increment": 0,
                         "round217_deficit_increment": 0,
                         "round217_collision_key_lower_bound": collision,
                         "round217_cardinality_weighted_deficit_lower_bound": deficit,
                         "round213_z": z213,
                         "quadruple_padding_cell_count_at_area_seven":
                             quadruple_padding_cell_count(n) if area == 7 else 0})
    require(len(rows) == 99, len(rows))
    examples = {(13, 3): (0, 0), (13, 4): (1, 1), (13, 5): (12, 12),
                (15, 6): (53, 54), (16, 6): (66, 67), (17, 7): (181, 188),
                (13, 7): (41, 44), (14, 7): (52, 56), (16, 7): (128, 134),
                (13, 9): (38, 70), (13, 10): (18, 43), (14, 10): (22, 54)}
    for (n, area), expected in examples.items():
        require(lower_bound_pair(n, area) == expected,
                (n, area, lower_bound_pair(n, area), expected))
    require(lower_bound_pair(13, 5) == (12, 12) and (12, 12) != (18, 18),
            "the exact 18/18 census remains separate from the 12/12 lower bound")
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "range": "n>=21, k=n-13, F={r,s,t,u} is nonadjacent with 0<=r and u<=k-2=n-15; source area is seven",
        "legal_unit_count": "binomial(n-17,4), with the empty range giving zero",
        "Q_lift": "each triple-corner (i,j,h) maps to seven_corners(r,s,t,u,k+i,k+j,k+h)",
        "H_lift": "each selected adjacent-(2,1) parameter i maps to two_one_four_singles(k+i,r,s,t,u), with k+i>=n-10",
        "word_and_partition_identification": "both sides have the same strict loss partition; the strict root-filter bijection identifies their actual words",
        "loss_exhaustiveness": "if q=n-len(lambda), the omitted staircase tail has size q^2, so q is 0,1,2. For q=0 or 1, losses above two are impossible except for a contiguous (3,2,1); all remaining losses at most two are covered by the general decoration theorem. For q=2 the existing loss total is three, leaving three singles, a (2,1) pair, an earlier single with terminal loss two, or one terminal loss three",
        "high_even_classification": "Q has six or seven even descents and H has three or four. Other decorated loss types have at most two; a (3,2,1) block plus one single has at most two; the four q=2 terminal shapes have respectively three, zero, one and one. Hence every area-seven signature with at least four even descents is decoded completely by Q in size six or seven, or H in size four",
        "Q_inverse": "the six or seven even positions recover the nonterminal corner rows; append n-1 in the six-even case. The complete Q signature check leaves exactly one strict partition and actual word",
        "H_zero_rows": "for ordinary singles S and heavy start h, Z(S,h)=S union {h} union run_successors(S union {h,h+1}); the even positions recover S whenever there are four even descents",
        "H_isolated_high_block": "for selected S=F and target h0>=n-10, max S<=n-15. If an alternative h'<=n-14, every element of Z(S,h') is at most n-12, so it cannot contain h0. Thus h'>=n-13, the heavy block is isolated from S, and Z differs from the common low baseline only by A(h)={h} if h=n-2 and {h,h+2} otherwise. Equality A(h')=A(h0) forces h'=h0",
        "complete_fiber_conclusion": "the complete high-even area-seven decoder returns only the mapped reading; all 155 selected actual fibers are exact singletons in every legal quadruple-padding unit",
        "unit_and_cross_unit_separation": "each unit has 147 Q keys and eight H keys; the four low even descents 2r+2,2s+2,2t+2,2u+2 recover F and separate distinct units",
        "old_family_separation": "the keys are exactly the Round-213 m=4 core keys. T377 is an arbitrary-n,m,F theorem: its nine structured groups have fewer than m low even descents and all seventeen old output/seed families use at most m-1 paddings, so the ten-group separation applies unchanged",
        "lower_bound": "extra actual words, collision keys and key deficit are all zero in these selected fibers; deletion-of-padding sources remain old and the Round-216 lower bounds remain unchanged",
        "finite_census_scope": "orders 21 and 22 stream all 200980 and 280707 area-seven fitted strict partitions and invert the root-filter bijection; they do not enumerate the full ballot sets. These finite censuses check but do not replace the arbitrary-order proof",
        "scope_boundary": "only the high-even area-seven scope and the 155 selected m=4 fibers are classified. No complete area-seven path/collision classification, m>=5 saturation, target-fiber saturation, natural area partner, actual individual second exponent, saved-target identity, complete target decomposition, or solution of the original problem is asserted"
    }


def metadata() -> dict:
    return {"round": 217, "section": 223, "date": "2026-12-09",
            "title": "面积三源纤维四填充饱和与零新增下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": "the strict-partition/path bijection, the arbitrary-area decorated Z/E formula, a new arbitrary-order coarse area-seven loss classification in the high-even scope, and the isolated-heavy-block zero-row lemma",
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round216_witness_sha256": "ea10bc6c48e451a6b904886da1c0efdd118de769416c7a8135c4a39d89d24c0f",
            "round213_witness_sha256": "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00",
            "round197_witness_sha256": "e77e0ca58edc3babfb0d89872c32880a92b1def5cbfc9b6d8c37b9b417438f25",
            "independent_replay_scope": "independent paths, area, complete descents, strict diagrams, fixed area-three inputs, loss-constrained partition streaming, Q/H signatures and the complete high-even decoder; old-family separation is inherited symbolically, not re-enumerated"}


def build_analysis() -> dict:
    base = base_census()
    certificates = symbolic_certificates()
    full = finite_replays()
    high = high_order_replays()
    censuses = complete_area_seven_censuses()
    bounds = lower_bound_replays()
    all_units = full + high
    return {"metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
            "order_thirteen_fixed_base_census": base,
            "symbolic_quadruple_padding_certificates": certificates,
            "full_strict_inverse_replays": full, "high_order_formula_replays": high,
            "complete_area_seven_strict_partition_censuses": censuses,
            "unchanged_lower_bound_replays": bounds,
            "summary": {"legal_quadruple_padding_unit_count_at_order_n": "binomial(n-17,4)",
                        "exact_keys_per_unit": 155, "exact_paths_per_unit": 155,
                        "Q_keys_per_unit": 147, "H_keys_per_unit": 8,
                        "additional_actual_words_per_unit": 0,
                        "actual_collision_keys_per_unit": 0,
                        "actual_key_deficit_per_unit": 0,
                        "full_strict_inverse_unit_count": len(full),
                        "full_strict_inverse_fiber_count": 8680,
                        "high_order_unit_count": len(high),
                        "high_order_fiber_count": 1395,
                        "total_replayed_unit_count": len(all_units),
                        "total_replayed_fiber_count":
                            sum(row["selected_source_key_count"] for row in all_units),
                        "complete_census_order_count": len(censuses),
                        "complete_census_area_seven_path_count": 481687,
                        "complete_census_selected_fiber_count": 930,
                        "complete_census_additional_actual_word_count": 0,
                        "lower_bound_replay_count": len(bounds),
                        "new_collision_key_increment": 0,
                        "new_deficit_increment": 0,
                        "lower_bound_formula_changed": False,
                        "quadruple_padding_arbitrary_order_saturation_proved": True,
                        "area_seven_high_even_decoder_proved": True,
                        "complete_area_seven_classification_claimed": False,
                        "complete_area_seven_collision_classification_claimed": False,
                        "all_positive_padding_saturation_claimed": False,
                        "m_at_least_five_classified": False,
                        "natural_area_partner_constructed": False,
                        "actual_individual_second_exponent_constructed": False,
                        "arbitrary_order_actual_saved_target_constructed": False,
                        "complete_target_decomposition_constructed": False,
                        "original_problem_solved": False}}
# ROUND217_SHARED_BODY_END


def validate_against_round216() -> None:
    require(previous.metadata()["round"] == 216, "Round-216 predecessor mismatch")
    previous.validate_against_round215()
    require(tuple(BASE_INPUT) == tuple(previous.BASE_INPUT), "fixed source table mismatch")
    for n in range(13, 22):
        for area in range(3, 14):
            require(lower_bound_pair(n, area) == previous.lower_bound_pair(n, area),
                    (n, area))
    require(sum(1 for _partition in area_seven_loss_partitions(13)) == 6972,
            "the loss enumerator must reproduce the proved order-thirteen area-seven count")


def write_new(result: dict, path: Path = DEFAULT_WITNESS) -> None:
    require(not path.exists(), f"refusing to overwrite formal witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), path)
    validate_against_round216()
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
    validate_against_round216()
    result = build_analysis()
    if arguments.write_new:
        write_new(result)
    else:
        sys.stdout.buffer.write(canonical_bytes(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
