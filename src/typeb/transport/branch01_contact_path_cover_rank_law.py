#!/usr/bin/env python3
"""Branch 01, Round 009: contact external blocks and the all-rank path law.

External zero rows split into parity-two blocks.  External H candidates are
path edges with possible endpoint loops; a present left loop consumes one
rank charge unavailable to internal candidates.  Path-cover polynomials merge
coefficientwise into one block.  Explicit path and period-three constructions
attain the resulting finite closed form at every rank, including rank zero.

Finite censuses are audits, not the arbitrary-m proof.  No saved coefficient
target or solver is used.  Old witnesses are never read by the constructor and
are never overwritten.  The theorem concerns the contact subfamily only.
"""
from __future__ import annotations

import argparse
import collections
import functools
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from . import branch01_contact_m_h_rank_law as contact
from . import branch01_residual_fixed_gap_fibers as residual

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-contact-path-cover-rank-law.json"
VerificationError = contact.VerificationError
require = contact.require
canonical_bytes = contact.canonical_bytes
safe_binomial = contact.safe_binomial

BRANCH = "01"
ROUND = 9
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = contact.PUBLIC_BASE_COMMIT
PREVIOUS_ROUND_COMMIT = "e4e70ae7f4b65c0e92f2ab5b0b6c112951534851"
CENSUS_MAX_ORDERS = {1: 11, 2: 12, 3: 12, 4: 12}
CENSUS_SPECS = tuple((m, n) for m, maximum in CENSUS_MAX_ORDERS.items()
                     for n in range(2 * m, maximum + 1))
BRUTE_COVER_MAX_D = 9
MERGE_MAX_D = 8
MULTIBLOCK_MAX_D = 7
FORMULA_TABLE_CORE_COUNTS = tuple(range(1, 6))
FORMULA_TABLE_RANKS = tuple(range(13))
FORMULA_REPLAY_SPECS = tuple(
    (m, rank) for m in range(1, 6)
    for rank in sorted({0, 1, m, m + 1, 3 * m - 1, 1000}))


def _trim(polynomial) -> tuple[int, ...]:
    values = list(polynomial)
    require(all(type(value) is int for value in values), polynomial)
    while values and values[-1] == 0:
        values.pop()
    return tuple(values)


def polynomial_coefficient(polynomial, degree: int) -> int:
    require(type(degree) is int and degree >= 0, degree)
    return polynomial[degree] if degree < len(polynomial) else 0


def polynomial_add(left, right) -> tuple[int, ...]:
    size = max(len(left), len(right))
    return _trim((left[index] if index < len(left) else 0) +
                 (right[index] if index < len(right) else 0)
                 for index in range(size))


def polynomial_shift(polynomial) -> tuple[int, ...]:
    return _trim((0,) + tuple(polynomial))


def polynomial_product(left, right) -> tuple[int, ...]:
    if not left or not right:
        return ()
    output = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            output[i + j] += a * b
    return _trim(output)


def polynomial_leq(left, right) -> bool:
    return all(polynomial_coefficient(left, degree) <=
               polynomial_coefficient(right, degree)
               for degree in range(max(len(left), len(right))))


def binomial_polynomial(rank: int) -> tuple[int, ...]:
    require(type(rank) is int and rank >= 0, rank)
    return tuple(math.comb(rank, degree) for degree in range(rank + 1))


@functools.lru_cache(None)
def g_polynomial(d: int) -> tuple[int, ...]:
    """Covers of a d-vertex path with both endpoint loops allowed."""
    require(type(d) is int and d >= 0, d)
    if d == 0:
        return (1, 1)
    if d == 1:
        return (0, 2, 1)
    return polynomial_shift(polynomial_add(g_polynomial(d - 1), g_polynomial(d - 2)))


@functools.lru_cache(None)
def h_polynomial(d: int) -> tuple[int, ...]:
    """The same covers after deleting the left endpoint loop."""
    require(type(d) is int and d >= 1, d)
    return (0, 1) if d == 1 else polynomial_shift(g_polynomial(d - 2))


def path_cover_value(core_count: int, rank: int, d: int) -> int:
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 0 and type(d) is int, (core_count, rank, d))
    if rank == 0:
        require(1 <= d <= 2 * core_count, (core_count, rank, d))
        return polynomial_coefficient(h_polynomial(d), core_count)
    require(0 <= d <= 2 * core_count, (core_count, rank, d))
    polynomial = polynomial_product(binomial_polynomial(rank - 1), g_polynomial(d))
    return polynomial_coefficient(polynomial, core_count)


def rank_maximizers(core_count: int, rank: int) -> tuple[int, ...]:
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 0, rank)
    values = {d: path_cover_value(core_count, rank, d)
              for d in range(0 if rank else 1, 2 * core_count + 1)}
    maximum = max(values.values())
    return tuple(d for d, value in values.items() if value == maximum)


def exact_rank_maximum(core_count: int, rank: int) -> int:
    maximizers = rank_maximizers(core_count, rank)
    return path_cover_value(core_count, rank, maximizers[0])


# Defined after the polynomial routines; no saved target is consulted.
PATH_FULL_SPECS = tuple(
    (m, rank, d) for m in range(1, 5) for rank in range(6)
    for d in range(0 if rank else 1, 2 * m + 1)
    if 0 < path_cover_value(m, rank, d) <= 60)


def external_blocks(n: int, even_rows, zero) -> tuple[tuple[int, ...], ...]:
    rows = tuple(even_rows)
    closure = residual.ordinary_closure(n, rows)
    zero = set(zero)
    require(zero <= set(range(n)) and closure <= zero, (n, rows, sorted(zero)))
    external = sorted(zero - closure)
    blocks = []
    for row in external:
        if not blocks or row - blocks[-1][-1] != 2:
            blocks.append([row])
        else:
            blocks[-1].append(row)
    return tuple(tuple(block) for block in blocks)


def old_three_term_value(core_count: int, rank: int) -> int:
    """The discarded positive-rank conjecture, under the old zero convention."""
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 1, rank)
    p = safe_binomial(rank, core_count)
    v = (safe_binomial(rank, core_count - 1) +
         safe_binomial(rank - 1, core_count - 1))
    w = (safe_binomial(rank + 1, core_count - 1) +
         safe_binomial(rank - 1, core_count - 2))
    return max(p, v, w)


def small_m_law(core_count: int, rank: int) -> int:
    require(core_count in (1, 2) and type(rank) is int and rank >= 0,
            (core_count, rank))
    if core_count == 1:
        return {0: 1, 1: 2, 2: 2}.get(rank, rank)
    return max(rank + 2, 2 * rank - 1, safe_binomial(rank, 2))


def block_cover_bound_from_key(n: int, core_count: int, area: int, signature) -> dict:
    """Exact inverse plus the per-block and merged coefficientwise bounds."""
    fiber = contact.contact_fiber_from_key(n, core_count, area, signature, False, False)
    rows = tuple(fiber["even_rows"])
    rank = fiber["rank"]
    zero = set(fiber["zero_rows"])
    blocks = external_blocks(n, rows, zero)
    d = sum(map(len, blocks))
    internal = tuple(fiber["internal_candidates"])
    external = tuple(fiber["external_candidates"])
    external_set = set(external)
    internal_charges = tuple(fiber["internal_charge_rows"])
    q = sum(bool(block) and block[0] - 2 in external_set for block in blocks)
    require(len(internal) + q <= rank,
            (n, core_count, rows, internal, blocks, q, "left-loop charge failure"))

    allowed_by_block = []
    block_rows = []
    polynomial = binomial_polynomial(rank - q)
    for block in blocks:
        allowed = {block[0] - 2} | set(block)
        actual = tuple(row for row in external if row in allowed)
        allowed_by_block.append(allowed)
        has_left_loop = block[0] - 2 in external_set
        if has_left_loop:
            charge = block[0] - 3
            require(charge in rows and charge not in internal_charges,
                    (n, core_count, block, charge, internal_charges))
        block_polynomial = g_polynomial(len(block)) if has_left_loop else h_polynomial(len(block))
        polynomial = polynomial_product(polynomial, block_polynomial)
        block_rows.append({
            "external_zero_rows": list(block), "length": len(block),
            "possible_external_starts": sorted(allowed),
            "actual_external_starts": list(actual),
            "left_loop_present": has_left_loop,
            "left_loop_charge_row": block[0] - 3 if has_left_loop else None,
            "relaxation_polynomial": "G" if has_left_loop else "H",
            "polynomial_coefficients": list(block_polynomial),
        })
    allowed_union = set().union(*allowed_by_block) if allowed_by_block else set()
    require(external_set <= allowed_union and
            sum(len(row["actual_external_starts"]) for row in block_rows) == len(external),
            (n, core_count, external, blocks, "external candidate outside its block"))
    raw_bound = polynomial_coefficient(polynomial, core_count)
    if d == 0:
        merged_bound = safe_binomial(rank, core_count)
        merged_polynomial = binomial_polynomial(rank)
    elif rank == 0:
        merged_polynomial = h_polynomial(d)
        merged_bound = polynomial_coefficient(merged_polynomial, core_count)
    else:
        merged_polynomial = polynomial_product(binomial_polynomial(rank - 1), g_polynomial(d))
        merged_bound = polynomial_coefficient(merged_polynomial, core_count)
    size = fiber["complete_contact_subfamily_fiber_size"]
    global_maximum = exact_rank_maximum(core_count, rank)
    require(size <= raw_bound <= merged_bound <= global_maximum,
            (n, core_count, rank, d, size, raw_bound, merged_bound, global_maximum))
    return {
        "order": n, "core_count": core_count, "area": area,
        "signature": list(signature), "rank": rank, "external_size": d,
        "even_rows": list(rows), "zero_rows": sorted(zero),
        "complete_contact_subfamily_fiber_size": size,
        "candidate_starts": fiber["candidate_starts"],
        "internal_candidates": list(internal), "external_candidates": list(external),
        "internal_charge_rows": list(internal_charges),
        "left_loop_count": q, "block_count": len(blocks), "blocks": block_rows,
        "block_cover_bound": raw_bound, "merged_single_block_bound": merged_bound,
        "exact_cross_order_rank_maximum": global_maximum,
        "actual_leq_block_leq_merged_leq_global": True,
        "heavy_start_tuples": fiber["heavy_start_tuples"],
    }


def summarize_fiber(fiber: dict) -> dict:
    return {key: value for key, value in fiber.items() if key != "members"}


def path_parameters(core_count: int, rank: int, d: int):
    """One positive-rank external block followed by a period-three chain."""
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 1 and type(d) is int and 1 <= d <= 2 * core_count,
            (core_count, rank, d))
    n = 3 * rank + 2 * d
    rows = (0,) + tuple(2 * d + 3 + 3 * index for index in range(rank - 1))
    external = tuple(2 * index + 1 for index in range(d + 1))
    internal = tuple(2 * d + 4 + 3 * index for index in range(rank - 1))
    external_zero = tuple(2 * index + 3 for index in range(d))
    return n, rows, external, internal, external_zero


def zero_rank_parameters(core_count: int, d: int):
    contact.validate_core_count(core_count)
    require(type(d) is int and 1 <= d <= 2 * core_count, (core_count, d))
    n = 2 * d
    candidates = tuple(range(0, n, 2))
    return n, (), candidates, candidates


def cover_selection_g(d: int, size: int) -> tuple[int, ...]:
    """Construct one G-cover by following its recurrence, not a solver."""
    require(polynomial_coefficient(g_polynomial(d), size) > 0, (d, size))
    if d == 0:
        return () if size == 0 else (0,)
    if d == 1:
        return (0,) if size == 1 else (0, 1)
    if polynomial_coefficient(g_polynomial(d - 1), size - 1) > 0:
        return cover_selection_g(d - 1, size - 1) + (d,)
    require(polynomial_coefficient(g_polynomial(d - 2), size - 1) > 0,
            (d, size, "missing no-right-loop branch"))
    return cover_selection_g(d - 2, size - 1) + (d - 1,)


def cover_selection_h(d: int, size: int) -> tuple[int, ...]:
    require(polynomial_coefficient(h_polynomial(d), size) > 0, (d, size))
    if d == 1:
        return (0,)
    suffix = cover_selection_g(d - 2, size - 1)
    return (0,) + tuple(index + 1 for index in suffix)


def _path_representative(core_count: int, rank: int, d: int):
    n, rows, external, internal, external_zero = path_parameters(core_count, rank, d)
    choices = []
    for external_size in range(core_count + 1):
        internal_size = core_count - external_size
        if (0 <= internal_size <= len(internal) and
                polynomial_coefficient(g_polynomial(d), external_size) > 0):
            choices.append(external_size)
    require(choices, (core_count, rank, d, "empty path construction"))
    external_size = choices[0]
    selected = cover_selection_g(d, external_size)
    heavy = tuple(sorted([external[index] for index in selected] +
                         list(internal[:core_count - external_size])))
    return (n, rows, external, internal, external_zero, heavy,
            external_size, selected)


def _zero_rank_representative(core_count: int, d: int):
    n, rows, candidates, external_zero = zero_rank_parameters(core_count, d)
    selected = cover_selection_h(d, core_count)
    heavy = tuple(candidates[index] for index in selected)
    return n, rows, candidates, external_zero, heavy, selected


def _expected_path_heavy_tuples(core_count: int, rank: int, d: int):
    n, rows, external, internal, external_zero = path_parameters(core_count, rank, d)
    target = set(external_zero)
    expected = []
    for external_size in range(core_count + 1):
        internal_size = core_count - external_size
        if not 0 <= internal_size <= len(internal):
            continue
        for chosen in itertools.combinations(external, external_size):
            covered = set().union(*(residual.h_token(n, row) for row in chosen)) if chosen else set()
            if not target <= covered:
                continue
            for rest in itertools.combinations(internal, internal_size):
                expected.append(list(tuple(sorted(chosen + rest))))
    return sorted(expected)


def path_cover_fiber(core_count: int, rank: int, d: int,
                     include_words: bool = False, check_skeleton: bool = False) -> dict:
    value = path_cover_value(core_count, rank, d)
    require(rank >= 1 and d >= 1 and value > 0, (core_count, rank, d, value))
    (n, rows, external, internal, external_zero, heavy,
     external_size, selected) = _path_representative(core_count, rank, d)
    fiber = contact.complete_contact_fiber(n, core_count, heavy, rows,
                                           include_words, check_skeleton)
    expected = _expected_path_heavy_tuples(core_count, rank, d)
    require(tuple(fiber["candidate_starts"]) == tuple(sorted(external + internal)) and
            tuple(fiber["external_candidates"]) == external and
            tuple(fiber["internal_candidates"]) == internal and
            tuple(fiber["external_zero_rows"]) == external_zero and
            fiber["heavy_start_tuples"] == expected and len(expected) == value,
            (core_count, rank, d, fiber, len(expected), value))
    result = summarize_fiber(fiber)
    result.update({"construction": "positive_rank_path", "path_d": d,
                   "path_cover_value": value, "representative_external_size": external_size,
                   "representative_external_indices": list(selected)})
    return result


def zero_rank_path_fiber(core_count: int, d: int,
                         include_words: bool = False, check_skeleton: bool = False) -> dict:
    value = path_cover_value(core_count, 0, d)
    require(value > 0, (core_count, d, value))
    n, rows, candidates, external_zero, heavy, selected = _zero_rank_representative(core_count, d)
    fiber = contact.complete_contact_fiber(n, core_count, heavy, rows,
                                           include_words, check_skeleton)
    expected = []
    for chosen in itertools.combinations(candidates, core_count):
        covered = set().union(*(residual.h_token(n, row) for row in chosen))
        if set(external_zero) <= covered:
            expected.append(list(chosen))
    require(tuple(fiber["candidate_starts"]) == candidates and
            tuple(fiber["external_candidates"]) == candidates and
            not fiber["internal_candidates"] and
            tuple(fiber["external_zero_rows"]) == external_zero and
            fiber["heavy_start_tuples"] == expected and len(expected) == value,
            (core_count, d, fiber, len(expected), value))
    result = summarize_fiber(fiber)
    result.update({"construction": "zero_rank_terminal_path", "path_d": d,
                   "path_cover_value": value,
                   "representative_external_indices": list(selected)})
    return result


def _representative_hashes(member: dict) -> dict:
    return {
        "representative_word_sha256": hashlib.sha256(member["word"].encode()).hexdigest(),
        "representative_signature_sha256": hashlib.sha256(
            json.dumps(member["signature"], separators=(",", ":")).encode()).hexdigest(),
        "representative_skeleton": member["skeleton"],
    }


def path_formula_replay(core_count: int, rank: int, d: int | None = None,
                        enumerate_fiber: bool = False) -> dict:
    contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 0, rank)
    if d is None:
        d = rank_maximizers(core_count, rank)[0]
    value = path_cover_value(core_count, rank, d)
    require(value > 0, (core_count, rank, d, value))
    maximum = exact_rank_maximum(core_count, rank)
    if rank > 0 and d == 0:
        base = contact.periodic_formula_replay(core_count, rank, enumerate_fiber)
        return {"core_count": core_count, "rank": rank, "path_d": d,
                "construction": "period_three", "path_cover_value": value,
                "exact_cross_order_rank_maximum": maximum,
                "is_maximizing_d": value == maximum,
                "complete_fiber_enumerated": enumerate_fiber,
                "candidate_start_count": base["candidate_start_count"],
                "representative_check_level": base["representative_check_level"],
                "representative_word_sha256": base["representative_word_sha256"],
                "representative_signature_sha256": base["representative_signature_sha256"],
                "representative_skeleton": base["representative_skeleton"]}
    if rank == 0:
        n, rows, candidates, external_zero, heavy, selected = _zero_rank_representative(core_count, d)
        if enumerate_fiber:
            zero_rank_path_fiber(core_count, d, False, False)
        construction = "zero_rank_terminal_path"
    else:
        (n, rows, external, internal, external_zero, heavy,
         external_size, selected) = _path_representative(core_count, rank, d)
        candidates = tuple(sorted(external + internal))
        if enumerate_fiber:
            path_cover_fiber(core_count, rank, d, False, False)
        construction = "positive_rank_path"
    member = contact.contact_member(n, core_count, heavy, rows, True)
    closure = residual.ordinary_closure(n, rows)
    zero = set(member["zero_rows"])
    require(zero - closure == set(external_zero) and
            contact.contact_candidate_starts(n, rows, zero) == candidates,
            (core_count, rank, d, "representative candidate set mismatch"))
    result = {"core_count": core_count, "rank": rank, "path_d": d,
              "construction": construction, "path_cover_value": value,
              "exact_cross_order_rank_maximum": maximum,
              "is_maximizing_d": value == maximum,
              "complete_fiber_enumerated": enumerate_fiber,
              "candidate_start_count": len(candidates),
              "representative_external_indices": list(selected),
              "representative_check_level": "linear_loss_word_area_signature_skeleton_and_exact_candidates_checked"}
    result.update(_representative_hashes(member))
    return result


def brute_path_cover_polynomial(d: int, left_loop: bool = True,
                                right_loop: bool = True) -> tuple[int, ...]:
    require(type(d) is int and d >= 1, d)
    candidates = []
    if left_loop:
        candidates.append((0,))
    candidates.extend((index, index + 1) for index in range(d - 1))
    if right_loop:
        candidates.append((d - 1,))
    coefficients = [0] * (len(candidates) + 1)
    for mask in range(1 << len(candidates)):
        covered = set()
        for index, token in enumerate(candidates):
            if mask & (1 << index):
                covered.update(token)
        if covered == set(range(d)):
            coefficients[mask.bit_count()] += 1
    return _trim(coefficients)


def path_polynomial_audit() -> dict:
    rows = []
    for d in range(1, BRUTE_COVER_MAX_D + 1):
        both = brute_path_cover_polynomial(d)
        no_left = brute_path_cover_polynomial(d, False, True)
        no_right = brute_path_cover_polynomial(d, True, False)
        neither = brute_path_cover_polynomial(d, False, False)
        require(both == g_polynomial(d) and no_left == h_polynomial(d) and
                polynomial_leq(no_right, g_polynomial(d)) and
                polynomial_leq(neither, h_polynomial(d)),
                (d, both, no_left, no_right, neither))
        rows.append({"d": d, "G": list(both), "H": list(no_left),
                     "omitted_right_dominated": True,
                     "omitted_both_dominated": True,
                     "subset_enumeration_count": (1 << (d + 1)) + (1 << d) +
                                                 (1 << d) + (1 << (d - 1))})
    return {"rows": rows, "violations": 0,
            "finite_subset_audit_not_arbitrary_d_proof": True}


def polynomial_merge_audit() -> dict:
    one_x = (1, 1)
    counts = collections.Counter()
    for a in range(MERGE_MAX_D + 1):
        for b in range(1, MERGE_MAX_D + 1):
            require(polynomial_leq(polynomial_product(g_polynomial(a), h_polynomial(b)),
                                   g_polynomial(a + b)), ("A", a, b))
            counts["A_GH"] += 1
        for b in range(MERGE_MAX_D + 1):
            require(polynomial_leq(polynomial_product(g_polynomial(a), g_polynomial(b)),
                                   polynomial_product(one_x, g_polynomial(a + b))),
                    ("B", a, b))
            counts["B_GG"] += 1
    for a in range(1, MERGE_MAX_D + 1):
        require(polynomial_leq(polynomial_product(one_x, h_polynomial(a)),
                               g_polynomial(a)), ("aux", a))
        counts["auxiliary_one_x_H"] += 1
        for b in range(1, MERGE_MAX_D + 1):
            require(polynomial_leq(
                polynomial_product(one_x, polynomial_product(h_polynomial(a), h_polynomial(b))),
                g_polynomial(a + b)), ("C", a, b))
            counts["C_HH"] += 1
    for d in range(2, MERGE_MAX_D + 2):
        require(polynomial_leq(
            polynomial_product((0, 1), polynomial_product(one_x, g_polynomial(d - 2))),
            g_polynomial(d)), ("recurrence relaxation", d))
        counts["x_one_x_G"] += 1
    return {"maximum_index": MERGE_MAX_D, "checks": dict(sorted(counts.items())),
            "violations": 0, "finite_coefficient_audit_not_arbitrary_d_proof": True}


def multiblock_merge_audit() -> dict:
    checked_blocks = 0
    checked_products = 0
    for total in range(1, MULTIBLOCK_MAX_D + 1):
        for block_count in range(1, total + 1):
            for composition in residual.positive_compositions(total, block_count):
                for mask in range(1 << block_count):
                    product = (1,)
                    q = 0
                    for index, length in enumerate(composition):
                        has_left = bool(mask & (1 << index))
                        q += has_left
                        factor = g_polynomial(length) if has_left else h_polynomial(length)
                        product = polynomial_product(product, factor)
                    if q:
                        target = polynomial_product(binomial_polynomial(q - 1), g_polynomial(total))
                    else:
                        target = h_polynomial(total)
                    require(polynomial_leq(product, target),
                            (total, composition, mask, product, target))
                    checked_products += 1
                    checked_blocks += block_count
    return {"maximum_total_d": MULTIBLOCK_MAX_D,
            "composition_and_left_loop_patterns_checked": checked_products,
            "block_occurrences_checked": checked_blocks, "violations": 0,
            "finite_merge_audit_not_arbitrary_partition_proof": True}


def reading_census(n: int, core_count: int) -> dict:
    groups = {}
    words = set()
    rank_counts = collections.Counter()
    for heavy, rows in contact.contact_readings(n, core_count):
        member = contact.contact_member(n, core_count, heavy, rows, False)
        require(member["word"] not in words, (n, core_count, heavy, rows, "duplicate word"))
        words.add(member["word"])
        rank_counts[len(rows)] += 1
        key = (member["area"], tuple(member["signature"]))
        groups.setdefault(key, []).append(tuple(heavy))
    require(len(words) == contact.contact_total_count(n, core_count) and
            dict(rank_counts) == {rank: contact.contact_rank_count(n, core_count, rank)
                                  for rank in range(n)
                                  if contact.contact_rank_count(n, core_count, rank)},
            (n, core_count, len(words), rank_counts))

    old_violations = collections.Counter()
    first_old_violation = None
    block_count_histogram = collections.Counter()
    maximum_size = maximum_d = maximum_q = 0
    actual_equals_block = block_equals_merged = global_attaining = 0
    external_keys = multi_block_keys = 0
    for (area, signature), expected in groups.items():
        info = block_cover_bound_from_key(n, core_count, area, signature)
        require(info["heavy_start_tuples"] == [list(heavy) for heavy in expected],
                (n, core_count, area, signature, "complete inverse mismatch"))
        size = info["complete_contact_subfamily_fiber_size"]
        rank = info["rank"]
        d = info["external_size"]
        maximum_size = max(maximum_size, size)
        maximum_d = max(maximum_d, d)
        maximum_q = max(maximum_q, info["left_loop_count"])
        external_keys += bool(d)
        multi_block_keys += info["block_count"] >= 2
        block_count_histogram[info["block_count"]] += 1
        actual_equals_block += size == info["block_cover_bound"]
        block_equals_merged += info["block_cover_bound"] == info["merged_single_block_bound"]
        global_attaining += size == info["exact_cross_order_rank_maximum"]
        if rank >= 1:
            old = old_three_term_value(core_count, rank)
            if size > old:
                old_violations[rank] += 1
                if first_old_violation is None:
                    first_old_violation = {"rank": rank, "external_size": d,
                                           "fiber_size": size, "old_three_term_value": old,
                                           "area": area, "signature": list(signature)}
        if core_count <= 2:
            require(size <= small_m_law(core_count, rank),
                    (n, core_count, rank, size, "small-m law violation"))
    return {
        "core_count": core_count, "order": n, "reading_count": len(words),
        "predicted_reading_count": contact.contact_total_count(n, core_count),
        "distinct_contact_key_count": len(groups), "full_inverse_key_count": len(groups),
        "all_reading_words_loss_area_signature_checked": True,
        "actual_or_block_or_merged_or_global_bound_violations": 0,
        "complete_inverse_mismatches": 0,
        "maximum_fiber_size": maximum_size, "maximum_external_size": maximum_d,
        "maximum_left_loop_count": maximum_q,
        "external_key_count": external_keys, "multi_block_key_count": multi_block_keys,
        "block_count_histogram": [[key, block_count_histogram[key]]
                                  for key in sorted(block_count_histogram)],
        "actual_equals_block_bound_key_count": actual_equals_block,
        "block_equals_merged_bound_key_count": block_equals_merged,
        "global_rank_maximum_attaining_key_count": global_attaining,
        "old_three_term_violation_count": sum(old_violations.values()),
        "old_three_term_violations_by_rank": [[rank, old_violations[rank]]
                                               for rank in sorted(old_violations)],
        "first_old_three_term_violation": first_old_violation,
    }


def selected_examples() -> dict:
    examples = {}
    for name, m, rank, d in [
        ("minimal_order_three_core_counterexample", 3, 1, 3),
        ("three_core_rank_two_path", 3, 2, 4),
        ("three_core_rank_three_path", 3, 3, 3),
        ("four_core_rank_four_d_three", 4, 4, 3),
        ("four_core_rank_four_d_four", 4, 4, 4),
    ]:
        fiber = path_cover_fiber(m, rank, d, False, False)
        examples[name] = {
            "order": fiber["order"], "core_count": m, "rank": rank, "path_d": d,
            "even_rows": fiber["even_rows"], "zero_rows": fiber["zero_rows"],
            "fiber_size": fiber["complete_contact_subfamily_fiber_size"],
            "old_positive_rank_three_term_value": old_three_term_value(m, rank),
            "exact_cross_order_rank_maximum": exact_rank_maximum(m, rank),
            "heavy_start_tuples": fiber["heavy_start_tuples"],
        }
    zero = zero_rank_path_fiber(3, 4, False, False)
    examples["zero_rank_terminal_path"] = {
        "order": zero["order"], "core_count": 3, "rank": 0, "path_d": 4,
        "fiber_size": zero["complete_contact_subfamily_fiber_size"],
        "exact_cross_order_rank_maximum": exact_rank_maximum(3, 0),
        "heavy_start_tuples": zero["heavy_start_tuples"],
    }
    require(examples["minimal_order_three_core_counterexample"]["fiber_size"] == 4 and
            examples["minimal_order_three_core_counterexample"]["old_positive_rank_three_term_value"] == 1 and
            examples["four_core_rank_four_d_three"]["fiber_size"] == 22 and
            examples["four_core_rank_four_d_four"]["fiber_size"] == 26,
            examples)
    return examples


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T046", "name": "external parity-two blocks, path covers and left-loop charges",
         "statement": "For a complete contact key, D=Z\\B(R) splits into maximal difference-two blocks. Every external candidate associated with a block is its left loop, one of its path edges, or its right loop; terminal truncation is allowed. Each member restricts to a vertex cover of every block. Internal candidates charge injectively by h to h-1 in R, and each present left loop witnesses a distinct additional uncharged R row, so c+q<=r. Omitting candidate compatibility and omitting an absent endpoint loop gives the explicit per-block coefficient bound."},
        {"id": "B01-T047", "name": "path-cover polynomial recurrence and coefficientwise merging",
         "statement": "Let G_0=1+x, G_1=2x+x^2 and G_d=x(G_{d-1}+G_{d-2}); let H_1=x and H_d=xG_{d-2} for d>=2. These count full and left-loop-deleted path covers. For all admissible indices, G_a H_b <= G_{a+b}, G_a G_b <= (1+x)G_{a+b}, and (1+x)H_a H_b <= G_{a+b} coefficientwise; moreover (1+x)H_d <= G_d and products of H polynomials are bounded by H of the total length. Hence every positive-rank per-key bound is at most [x^m](1+x)^{r-1}G_d, while rank zero is at most [x^m]H_d."},
        {"id": "B01-T048", "name": "sharp path constructions at every d and rank",
         "statement": "For r>=1 and 1<=d<=2m, order n=3r+2d with R={0} union {2d+3+3j:0<=j<=r-2} has external starts 1,3,...,2d+1, internal starts 2d+4+3j, and D={3,5,...,2d+1}. Its complete contact fiber is exactly all external full covers plus arbitrary internal completions, of size [x^m](1+x)^{r-1}G_d. At rank zero, order 2d with R empty and even starts realizes exactly [x^m]H_d by terminal truncation. The d=0 period-three family realizes C(r,m)."},
        {"id": "B01-T049", "name": "exact arbitrary-m all-rank cross-order multiplicity law",
         "statement": "For every fixed m>=1 and r>=1, the maximum complete contact-subfamily fiber size across all orders is exactly max_{0<=d<=2m}[x^m](1+x)^{r-1}G_d(x). At r=0 it is exactly max_{1<=d<=2m}[x^m]H_d(x). The finite maximum is therefore a closed form, not merely an eventual bound. It recovers 1,2,2,r for m=1 and max(r+2,2r-1,C(r,2)) for m=2. The discarded positive-rank three-term maximum is false already at order nine for m=3; no uniform 3m-1 periodic-dominance threshold is asserted."},
    ]


def build_analysis() -> dict:
    polynomial_audit = path_polynomial_audit()
    merge_audit = polynomial_merge_audit()
    multiblock_audit = multiblock_merge_audit()
    census = [reading_census(n, m) for m, n in CENSUS_SPECS]
    full_replays = [path_formula_replay(m, rank, d, True)
                    for m, rank, d in PATH_FULL_SPECS]
    formula_replays = [path_formula_replay(m, rank, None, False)
                       for m, rank in FORMULA_REPLAY_SPECS]
    table = []
    for m in FORMULA_TABLE_CORE_COUNTS:
        for rank in FORMULA_TABLE_RANKS:
            maximum = exact_rank_maximum(m, rank)
            row = {"core_count": m, "rank": rank, "exact_maximum": maximum,
                   "maximizing_d": list(rank_maximizers(m, rank)),
                   "periodic_value": safe_binomial(rank, m),
                   "old_three_term_value": old_three_term_value(m, rank) if rank else None}
            if m <= 2:
                require(maximum == small_m_law(m, rank), (m, rank, maximum))
            table.append(row)
    selected = selected_examples()
    require(all(row["old_three_term_violation_count"] == 0 for row in census
                if row["core_count"] <= 2), "old formula must hold for m<=2")
    require(all(row["old_three_term_violation_count"] == 0 for row in census
                if row["core_count"] == 3 and row["order"] < 9),
            "order-nine counterexample is not minimal in the complete m=3 census")
    require(any(row["core_count"] == 3 and row["order"] == 9 and
                row["old_three_term_violation_count"] > 0 for row in census),
            "missing order-nine counterexample")
    require(all(row["complete_fiber_enumerated"] for row in full_replays) and
            all(not row["complete_fiber_enumerated"] for row in formula_replays),
            "replay check-level labeling failure")
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "contact external path covers and the exact all-rank multiplicity law",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "external_two_block_path_cover_theorem_proved": True,
            "left_loop_charge_theorem_proved": True,
            "path_polynomial_merging_theorem_proved": True,
            "all_path_constructions_attain_closed_form": True,
            "contact_m_h_all_rank_maximum_classified": True,
            "rank_zero_terminal_path_law_classified": True,
            "three_term_conjecture_disproved": True,
            "periodic_dominance_threshold_claimed_optimal": False,
            "uniform_three_m_minus_one_threshold_asserted": False,
            "unrestricted_gap_three_m_classified_for_m_at_least_three": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "path_polynomial_definitions": {
            "G_0": [1, 1], "G_1": [0, 2, 1],
            "G_recurrence": "G_d=x(G_{d-1}+G_{d-2}) for d>=2",
            "H_1": [0, 1], "H_recurrence": "H_d=xG_{d-2} for d>=2",
            "positive_rank_formula": "max_{0<=d<=2m}[x^m](1+x)^(r-1)G_d",
            "zero_rank_formula": "max_{1<=d<=2m}[x^m]H_d",
        },
        "brute_path_cover_audit": polynomial_audit,
        "polynomial_merge_audit": merge_audit,
        "multiblock_merge_audit": multiblock_audit,
        "finite_contact_key_census": census,
        "complete_path_fiber_replays": full_replays,
        "extremal_formula_replays": formula_replays,
        "exact_rank_formula_table": table,
        "selected_counterexamples_and_terminal_example": selected,
        "evidence_summary": {
            "census_specs": [[m, n] for m, n in CENSUS_SPECS],
            "census_reading_count": sum(row["reading_count"] for row in census),
            "census_full_inverse_key_count": sum(row["full_inverse_key_count"] for row in census),
            "actual_or_block_or_merged_or_global_bound_violations": 0,
            "complete_inverse_mismatches": 0,
            "complete_path_fiber_replay_count": len(full_replays),
            "complete_path_fiber_replay_spec_count_by_rank": {
                str(rank): sum(row["rank"] == rank for row in full_replays)
                for rank in range(6)},
            "extremal_formula_replay_count": len(formula_replays),
            "highest_replay_rank": max(rank for m, rank in FORMULA_REPLAY_SPECS),
            "high_rank_replays_do_not_enumerate_complete_fibers": True,
            "old_three_term_violation_count": sum(row["old_three_term_violation_count"]
                                                   for row in census),
            "minimal_order_m_three_counterexample_order": 9,
            "finite_audits_are_not_the_arbitrary_m_or_rank_proof": True,
        },
        "scope_boundary": "the exact maximum is for complete fibers intersected with the explicit contact m-H subfamily. It does not classify unrestricted gap-(3m) fibers for m>=3, give arbitrary-gap multiplicity closed forms, construct a natural area partner, or solve the original problem. No optimal periodic-dominance threshold is asserted",
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), (str(path), "noncanonical bytes"))
    require(raw == canonical_bytes(build_analysis()), (str(path), "content mismatch"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {DEFAULT_WITNESS}", file=sys.stderr)
        return
    result = build_analysis()
    if args.write:
        write_new(result)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
