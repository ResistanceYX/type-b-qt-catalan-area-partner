#!/usr/bin/env python3
"""Round 204: the seven-word double-heavy pair system around sk15 and sk17.

Six legal pairs selected from four double-heavy rows and one terminal triple-heavy
word form three keys of sizes 2, 4 and 1.  The two extra actual sk17 words lift to
arbitrary order, so the Round-203 deficit coefficient increases from 52 to 54;
the additional singleton satellite has zero net deficit.  Constructed outdegrees
lift as base_outdegree+k-m and exactly four pre-existing edges enter the three
sextuple target cores.  A separate complete order-thirteen census proves that the
seven words are the exact union of the three actual fibers at that order only.
No saved target or solver is read.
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

from typeb.core import research
from . import inert_corner_collision_propagation as base
from . import residual_sextuple_core_confluence as residual
from . import sextuple_incoming_graph_transport as incoming

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "sk17-block-pair-fiber.json"

REPLAY_ORDERS = tuple(range(13, 21))
REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREAS = tuple(range(9, 21))
HIGH_ORDER_CASES = (
    (50, (9, 10, 11, 12, 13, 25)),
    (1000, (9, 10, 11, 12, 13, 25)),
)
EXPECTED_REPLAY_COUNT = 54
EXPECTED_ORDER_THIRTEEN_PATH_COUNT = 10400600
EXPECTED_AREA_NINE_PATH_COUNT = 17025
EXPECTED_AREA_NINE_KEY_COUNT = 14669
EXPECTED_AREA_NINE_HISTOGRAM = ((1, 12621), (2, 1784), (3, 226), (4, 32), (5, 6))
PAIR_ROWS = (3, 6, 8, 10)
SK17_PAIRS = ((3, 8), (6, 8), (6, 10), (8, 10))
EXTRA_SK17_PAIRS = ((6, 10), (8, 10))
KEY_CODES = ("sk15", "sk17", "satellite_singleton")

VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes


def pair_support(pair: tuple[int, int]) -> tuple[int, ...]:
    require(pair in tuple((left, right) for index, left in enumerate(PAIR_ROWS)
                          for right in PAIR_ROWS[index + 1:]), pair)
    return tuple(sorted((2, 5, 12) + pair + tuple(row + 1 for row in pair)))


@functools.lru_cache(maxsize=1)
def member_specs() -> tuple[dict, ...]:
    specs = []
    for left_index, left in enumerate(PAIR_ROWS):
        for right in PAIR_ROWS[left_index + 1:]:
            pair = (left, right)
            if pair == (3, 6):
                key_code, status = "sk15", "previous_constructed"
            elif pair in SK17_PAIRS:
                key_code = "sk17"
                status = ("extra_actual_sk17" if pair in EXTRA_SK17_PAIRS
                          else "previous_constructed")
            else:
                require(pair == (3, 10), pair)
                key_code, status = "satellite_singleton", "new_singleton_satellite"
            specs.append({
                "member_code": f"pair_{left:02d}_{right:02d}",
                "member_kind": "double_heavy_pair", "pair_rows": pair,
                "base_support": pair_support(pair), "base_heavy_rows": pair,
                "key_code": key_code, "round203_status": status,
                "base_outdegree": 9 if key_code != "sk17" else 8,
            })
    specs.append({
        "member_code": "terminal_triple_08_09_10",
        "member_kind": "terminal_triple_heavy", "pair_rows": None,
        "base_support": (2, 5, 8, 9, 10, 11), "base_heavy_rows": (8, 9, 10),
        "key_code": "sk15", "round203_status": "previous_constructed",
        "base_outdegree": 9,
    })
    require(len(specs) == 7 and len({row["member_code"] for row in specs}) == 7, specs)
    require(collections.Counter(row["key_code"] for row in specs) ==
            {"sk15": 2, "sk17": 4, "satellite_singleton": 1}, specs)
    return tuple(specs)


def expected_components(
        key_code: str, n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    require(key_code in KEY_CODES, key_code)
    residual.validate_padding(n, padding_rows)
    k = n - 13
    core_zero = {
        "sk15": {2, 3, 5, 6, 8, 12},
        "sk17": {2, 3, 5, 6, 8, 10, 12},
        "satellite_singleton": {2, 3, 5, 6, 10, 12},
    }[key_code]
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {k + row for row in core_zero})
    even = ({2 * row + 2 for row in padding_rows} | {2 * k + 6, 2 * k + 12})
    return zero, even


def shifted_decoration(
        spec: dict, n: int, padding_rows: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    residual.validate_padding(n, padding_rows)
    k = n - 13
    support = tuple(sorted(padding_rows + tuple(k + row for row in spec["base_support"])))
    heavy = tuple(k + row for row in spec["base_heavy_rows"])
    return support, heavy


def canonical_padding_rows(area: int) -> tuple[int, ...]:
    require(type(area) is int and area >= 9, area)
    return tuple(range(0, 2 * (area - 9), 2))


def block_replay(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True, exhaustive_outdegree: bool = True,
        check_old_key_separation: bool = False) -> dict:
    """Replay the seven constructed words; never claim an arbitrary-order actual fiber."""
    residual.validate_padding(n, padding_rows)
    k, m = n - 13, len(padding_rows)
    previous_graph = incoming.base_incoming_graph()
    previous_target_words = {
        incoming.lift_word(n, target["word"], padding_rows)
        for target in previous_graph["targets"]
    }
    require(len(previous_target_words) == 18, (n, padding_rows))
    previous_source_map = collections.defaultdict(list)
    for edge in incoming.lifted_incoming_edges(n, padding_rows):
        previous_source_map[edge["source_word"]].append(edge)

    records = []
    for spec in member_specs():
        support, heavy = shifted_decoration(spec, n, padding_rows)
        record = base.decorated_record(n, support, heavy, check_strict_inverse,
                                       include_partition)
        zero, even = expected_components(spec["key_code"], n, padding_rows)
        expected_signature = base.signature_from_components(n, zero, even)
        require(record["area"] == 9 + m and
                record["odd_zero_rows"] == sorted(zero) and
                record["even_descent_positions"] == sorted(even) and
                record["descent_positions"] == expected_signature,
                (n, padding_rows, spec, record, zero, even))
        record.update({
            "member_code": spec["member_code"], "member_kind": spec["member_kind"],
            "pair_rows": list(spec["pair_rows"]) if spec["pair_rows"] else None,
            "key_code": spec["key_code"], "round203_status": spec["round203_status"],
            "base_outdegree": spec["base_outdegree"],
        })
        previous_edges = previous_source_map.get(record["word"], [])
        expected_previous = spec["round203_status"] == "previous_constructed"
        require(len(previous_edges) == int(expected_previous),
                (n, padding_rows, spec["member_code"], len(previous_edges)))
        record["previous_incoming_edge_count"] = len(previous_edges)
        if exhaustive_outdegree:
            legal_rows, blocked_rows, target_hit_rows = [], [], []
            for row in range(n):
                target, reason = incoming.augmented_loss_word(n, record["word"], row)
                if target is None:
                    blocked_rows.append({"row": row, "reason": reason})
                    continue
                legal_rows.append(row)
                if target in previous_target_words:
                    target_hit_rows.append(row)
            expected_degree = spec["base_outdegree"] + k - m
            require(len(legal_rows) == expected_degree and
                    len(target_hit_rows) == int(expected_previous),
                    (n, padding_rows, spec["member_code"], legal_rows,
                     target_hit_rows, expected_degree))
            record.update({
                "legal_single_row_outdegree": len(legal_rows),
                "outdegree_formula_base_plus_k_minus_m_verified": True,
                "legal_rows": legal_rows, "blocked_rows": blocked_rows,
                "constructed_sextuple_target_hit_rows": target_hit_rows,
            })
        else:
            record.update({
                "legal_single_row_outdegree": spec["base_outdegree"] + k - m,
                "outdegree_formula_base_plus_k_minus_m_verified": False,
                "outdegree_formula_proved_symbolically_not_replayed_here": True,
            })
        records.append(record)

    require(len({row["word"] for row in records}) == 7, (n, padding_rows))
    grouped = collections.defaultdict(list)
    for record in records:
        grouped[record["key_code"]].append(record)
    require({key: len(grouped[key]) for key in KEY_CODES} ==
            {"sk15": 2, "sk17": 4, "satellite_singleton": 1}, grouped)
    groups = []
    group_signatures = set()
    for key_code in KEY_CODES:
        members = grouped[key_code]
        signatures = {tuple(row["descent_positions"]) for row in members}
        require(len(signatures) == 1, (n, padding_rows, key_code, signatures))
        signature = next(iter(signatures))
        group_signatures.add(signature)
        require(incoming.source_padding_from_signature(n, signature) == padding_rows,
                (n, padding_rows, key_code, signature))
        groups.append({
            "key_code": key_code, "descent_positions": list(signature),
            "member_codes": [row["member_code"] for row in members],
            "constructed_words": [row["word"] for row in members],
            "constructed_word_count": len(members),
            "previous_constructed_word_count": sum(
                row["round203_status"] == "previous_constructed" for row in members),
            "extra_actual_sk17_word_count": sum(
                row["round203_status"] == "extra_actual_sk17" for row in members),
            "new_singleton_satellite_word_count": sum(
                row["round203_status"] == "new_singleton_satellite" for row in members),
            "legal_outdegree_per_constructed_word": (
                members[0]["legal_single_row_outdegree"] if exhaustive_outdegree else
                members[0]["base_outdegree"] + k - m),
            "outdegree_exhaustively_replayed": exhaustive_outdegree,
            "actual_global_fiber_size_claimed_for_arbitrary_order": False,
        })
    require(len(group_signatures) == 3, (n, padding_rows))
    singleton_signature = tuple(groups[-1]["descent_positions"])
    previous_core_signatures = {
        incoming.lift_signature(n, row["descent_positions"], padding_rows)
        for row in previous_graph["source_keys"]
    }
    require(len(previous_core_signatures) == 40 and
            singleton_signature not in previous_core_signatures,
            (n, padding_rows, singleton_signature))
    old_batch_count = None
    if check_old_key_separation:
        old_batches = incoming.old_constructed_key_batches(n, 9 + m, include_seeds=True)
        old_signatures = {tuple(row["descent_positions"]) for row in old_batches}
        require(group_signatures.isdisjoint(old_signatures),
                (n, padding_rows, group_signatures & old_signatures))
        old_batch_count = len(old_batches)

    total_outdegree = sum(row["legal_single_row_outdegree"] for row in records)
    expected_total = 59 + 7 * (k - m)
    require(total_outdegree == expected_total,
            (n, padding_rows, total_outdegree, expected_total))
    target_edge_count = (sum(len(row["constructed_sextuple_target_hit_rows"])
                             for row in records) if exhaustive_outdegree else 4)
    return {
        "order": n, "padding_rows": list(padding_rows), "added_corner_count": m,
        "source_area": 9 + m, "shift_k": k,
        "constructed_word_count": 7, "constructed_key_count": 3,
        "key_cardinalities": {"sk15": 2, "sk17": 4, "satellite_singleton": 1},
        "previous_constructed_word_count": 4,
        "extra_actual_sk17_word_count": 2, "new_singleton_satellite_word_count": 1,
        "new_key_count_relative_to_round203_core": 1,
        "net_actual_deficit_increment_over_round203": 2,
        "singleton_net_deficit_increment": 0,
        "strict_inverse_checked": check_strict_inverse,
        "outdegree_exhaustively_replayed": exhaustive_outdegree,
        "total_constructed_outdegree": total_outdegree,
        "expected_total_outdegree_formula_59_plus_7k_minus_7m": expected_total,
        "edges_into_constructed_three_sextuple_targets": target_edge_count,
        "edges_into_other_targets": total_outdegree - target_edge_count,
        "only_four_previous_edges_enter_constructed_targets": target_edge_count == 4,
        "old_output_and_seed_batch_count": old_batch_count,
        "all_three_keys_disjoint_from_old_outputs_and_seeds": (
            True if check_old_key_separation else None),
        "source_padding_recovered_from_each_key": True,
        "members": records, "key_groups": groups,
        "actual_global_fibers_enumerated_for_arbitrary_order": False,
    }


@functools.lru_cache(maxsize=1)
def base_block_system() -> dict:
    result = block_replay(13, (), True, True, True, True)
    graph = incoming.base_incoming_graph()
    by_code = {row["source_key_code"]: row for row in graph["source_keys"]}
    groups = {row["key_code"]: row for row in result["key_groups"]}
    for code in ("sk15", "sk17"):
        require(groups[code]["descent_positions"] == by_code[code]["descent_positions"],
                (code, groups[code], by_code[code]))
    require(sorted(groups["sk15"]["constructed_words"]) ==
            sorted(by_code["sk15"]["constructed_words"]),
            (groups["sk15"], by_code["sk15"]))
    previous_sk17 = sorted(row["word"] for row in result["members"]
                           if row["key_code"] == "sk17" and
                           row["round203_status"] == "previous_constructed")
    extra_sk17 = sorted(row["word"] for row in result["members"]
                        if row["round203_status"] == "extra_actual_sk17")
    require(previous_sk17 == sorted(by_code["sk17"]["constructed_words"]) and
            len(extra_sk17) == 2 and
            not set(extra_sk17) & set(by_code["sk17"]["constructed_words"]),
            (previous_sk17, extra_sk17, by_code["sk17"]))
    singleton = next(row for row in result["members"]
                     if row["key_code"] == "satellite_singleton")
    certificate = incoming.symbolic_separation_certificate(
        [{"source_key_code": "satellite_singleton",
          "descent_positions": singleton["descent_positions"]}],
        incoming.old_family_invariants())
    require(certificate[0]["initial_old_candidates_after_O_C_H14"] == [], certificate)
    result.update({
        "round203_sk15_word_set_reproduced_exactly": True,
        "round203_sk17_two_constructed_words_reproduced_exactly": True,
        "two_extra_sk17_words_are_new_actual_members_not_previous_sources": True,
        "singleton_satellite_symbolic_old_key_certificate": certificate,
        "base_constructed_outdegrees": {"sk15": 9, "sk17": 8, "satellite_singleton": 9},
        "base_total_outdegree": 59,
        "base_edges_into_constructed_targets": 4,
        "base_edges_into_other_targets": 55,
    })
    return result


def lifted_replays() -> list[dict]:
    records = []
    for n in REPLAY_ORDERS:
        for added in range(REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in residual.confluence_padding_choices(n, added):
                records.append(block_replay(
                    n, choice, check_strict_inverse=True, include_partition=False,
                    exhaustive_outdegree=True, check_old_key_separation=True))
    require(len(records) == EXPECTED_REPLAY_COUNT, len(records))
    return records


def minimal_area_replays() -> list[dict]:
    records = []
    for area in MINIMAL_AREAS:
        n = 2 * area - 5
        padding = canonical_padding_rows(area)
        residual.validate_padding(n, padding)
        record = block_replay(n, padding, True, True, True, False)
        record["minimal_order_for_source_area"] = True
        records.append(record)
    return records


def high_order_replays() -> list[dict]:
    records = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            padding = canonical_padding_rows(area)
            residual.validate_padding(n, padding)
            record = block_replay(n, padding, False, False, False, False)
            record.update({
                "selected_high_order_representative_only": True,
                "full_area_fiber_enumerated": False,
                "strict_partition_inverse_replayed": False,
                "outdegree_exhaustively_replayed": False,
            })
            records.append(record)
    return records


def exact_order_thirteen_block_census() -> dict:
    """A separate finite census: the seven constructed words are exact at order thirteen."""
    constructed = base_block_system()
    expected_by_signature = {
        tuple(group["descent_positions"]): group for group in constructed["key_groups"]
    }
    require(len(expected_by_signature) == 3, expected_by_signature)
    actual_words = collections.defaultdict(list)
    area_nine_counts = collections.Counter()
    words = research.enumerate_paths(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        if research.area(word) != 9:
            continue
        signature = incoming.signature(word)
        area_nine_counts[signature] += 1
        if signature in expected_by_signature:
            actual_words[signature].append(word)
    histogram = tuple(sorted(collections.Counter(area_nine_counts.values()).items()))
    require((sum(area_nine_counts.values()), len(area_nine_counts), histogram) ==
            (EXPECTED_AREA_NINE_PATH_COUNT, EXPECTED_AREA_NINE_KEY_COUNT,
             EXPECTED_AREA_NINE_HISTOGRAM),
            (sum(area_nine_counts.values()), len(area_nine_counts), histogram))
    fiber_rows = []
    for signature, group in sorted(expected_by_signature.items()):
        expected = sorted(group["constructed_words"])
        actual = sorted(actual_words[signature])
        require(actual == expected, (group["key_code"], actual, expected))
        fiber_rows.append({
            "key_code": group["key_code"], "descent_positions": list(signature),
            "constructed_words": expected, "actual_words": actual,
            "actual_global_fiber_size": len(actual),
            "constructed_word_set_saturated_at_order_thirteen": True,
            "exact_for_order_thirteen_only": True,
        })
    require([row["actual_global_fiber_size"] for row in fiber_rows] == [2, 4, 1] or
            sorted(row["actual_global_fiber_size"] for row in fiber_rows) == [1, 2, 4],
            fiber_rows)
    return {
        "order": 13, "complete_path_enumeration_performed": True,
        "all_shifted_ballot_paths_at_order": len(words),
        "area_nine_path_count": sum(area_nine_counts.values()),
        "area_nine_different_key_count": len(area_nine_counts),
        "area_nine_key_deficit": sum(area_nine_counts.values()) - len(area_nine_counts),
        "area_nine_fiber_size_histogram": [
            {"fiber_size": size, "key_count": count} for size, count in histogram],
        "area_nine_maximum_actual_fiber_size": max(area_nine_counts.values()),
        "three_key_actual_fibers": fiber_rows,
        "actual_union_word_count": sum(len(row["actual_words"]) for row in fiber_rows),
        "constructed_union_word_count": 7,
        "seven_constructed_words_exactly_equal_three_actual_fiber_union": True,
        "sk15_actual_fiber_size": 2, "sk17_actual_fiber_size": 4,
        "satellite_singleton_actual_fiber_size": 1,
        "arbitrary_order_actual_saturation_claimed": False,
        "area_nine_arbitrary_order_complete_classification_claimed": False,
    }


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = incoming.old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    collision = b + t + q + u + 3 * v + 29 * w
    old_deficit = b + 2 * t + 3 * q + 4 * u + 15 * v + 52 * w
    new_deficit = b + 2 * t + 3 * q + 4 * u + 15 * v + 54 * w
    require(new_deficit - old_deficit == 2 * w, (n, area, bounds))
    return {
        "order": n, "area": area, **bounds,
        "collision_key_lower_bound_unchanged_from_round203": collision,
        "round203_deficit_lower_bound": old_deficit,
        "extra_sk17_actual_deficit_increment": 2 * w,
        "singleton_satellite_net_deficit_increment": 0,
        "improved_deficit_lower_bound": new_deficit,
        "deficit_coefficient_before": 52, "deficit_coefficient_after": 54,
        "actual_fiber_cardinalities_are_lower_bounds_not_exact_arbitrary_order_sizes": True,
    }


def lower_bound_replays() -> list[dict]:
    records = []
    for n in REPLAY_ORDERS:
        for added in range(REPLAY_MAX_ADDED_CORNERS + 1):
            area = 9 + added
            record = improved_lower_bound(n, area)
            record["padding_cells_in_replay_section"] = len(
                residual.confluence_padding_choices(n, added))
            require(record["w"] == record["padding_cells_in_replay_section"],
                    (n, area, record))
            records.append(record)
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = improved_lower_bound(n, area)
            record["padding_cells_in_replay_section"] = incoming.source_bound(n, area)
            records.append(record)
    base_record = improved_lower_bound(13, 9)
    require(base_record["collision_key_lower_bound_unchanged_from_round203"] == 32 and
            base_record["round203_deficit_lower_bound"] == 62 and
            base_record["improved_deficit_lower_bound"] == 64, base_record)
    return records


def arbitrary_order_theorem() -> dict:
    base_result = base_block_system()
    return {
        "seven_word_three_key_decoding": (
            "Choose two of the four double-heavy rows {3,6,8,10}; each heavy row r "
            "contributes losses (r,2),(r+1,1), over the common ordinary rows {2,5,12}. "
            "All six pairs are strict and legal. Pair (3,6) and the terminal triple-heavy "
            "word with support {2,5,8,9,10,11} and heavy rows {8,9,10} form sk15. "
            "Pairs (3,8),(6,8),(6,10),(8,10) form sk17. Pair (3,10) is a separate singleton"
        ),
        "symbolic_components": (
            "After k=n-13 shifts and padding F, all three keys have core even descents "
            "{2k+6,2k+12} and padding evens {2r+2:r in F}. Their core zero sets are "
            "{2,3,5,6,8,12}, {2,3,5,6,8,10,12}, and {2,3,5,6,10,12}, shifted by k. "
            "Thus the three keys are distinct, and low even descents recover F"
        ),
        "arbitrary_order_sk17_lower_bound": (
            "The four constructed sk17 words remain pairwise distinct and share one key "
            "for every n>=13 and every legal padding. Only two were in the Round-203 "
            "constructed source set, so the actual sk17 fiber has at least four words. "
            "No arbitrary-order upper bound or saturation is asserted"
        ),
        "singleton_separation": (
            "The satellite pair (3,10) is not one of the 40 Round-203 core keys. Its "
            "base symbolic invariant (O,C,H14)=(7,2,empty) has no old-family candidate, "
            "so it is also disjoint from every old output and seed key for arbitrary n "
            "and padding. It contributes one new word and one new key, hence zero deficit"
        ),
        "outdegree_and_target_avoidance": (
            "At order thirteen the constructed outdegrees are 9 for each sk15 word, 8 "
            "for each sk17 word and 9 for the singleton. NE-suspension adds k legal low "
            "rows and each padding row adds one strict-decrease block, so every "
            "constructed outdegree is base_outdegree+k-m. The total is 59+7(k-m). "
            "Membership in the exact Round-203 incoming source set leaves exactly four "
            "pre-existing edges into the eighteen constructed sextuple targets; every "
            "edge from the two extra sk17 words and from the singleton misses those targets"
        ),
        "deficit_improvement": (
            "For each of w_a=v_{a+1} padding cells, two extra actual words enter the "
            "existing sk17 key and increase sum(f-1) by two. The new singleton adds "
            "one path and one key and cancels. Hence the collision-key coefficient "
            "stays 29 while the source-deficit coefficient rises from 52 to 54"
        ),
        "improved_formulas": (
            "c_a(n)>=b_a+t_a+q_a+u_a+3v_a+29v_{a+1}; "
            "P_a(n)-K_a(n)>=b_a+2t_a+3q_a+4u_a+15v_a+54v_{a+1}. "
            "At n=13,a=9 the bounds are 32 collision keys and deficit 64, replacing "
            "only the old deficit bound 62"
        ),
        "finite_census_boundary": (
            "A separate complete order-thirteen area-nine census proves that the three "
            "actual fibers have exactly 2,4,1 words and their union is exactly these "
            "seven constructed words. This is not an arbitrary-order saturation claim"
        ),
        "singleton_symbolic_certificate":
            base_result["singleton_satellite_symbolic_old_key_certificate"],
        "general_actual_sk15_sk17_or_satellite_saturation_claimed": False,
        "other_target_keys_classified": False,
        "general_actual_target_fiber_saturation_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 204, "section": 210, "date": "2026-12-08",
        "title": "The sk17 double-heavy pair system and actual deficit transport",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "six legal pairs from four double-heavy rows, one terminal triple-heavy "
            "word, their 2+4+1 parity-key decomposition, and strict-loss outdegree blocks"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "packaging_deferred_until_after_round_205": True,
    }


def build_analysis() -> dict:
    base_result = base_block_system()
    replays = lifted_replays()
    minimal = minimal_area_replays()
    high = high_order_replays()
    bounds = lower_bound_replays()
    census = exact_order_thirteen_block_census()
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "order_thirteen_seven_word_block_system": base_result,
        "lifted_block_replays": replays,
        "minimal_order_source_area_replays": minimal,
        "high_order_selected_replays": high,
        "improved_lower_bound_replays": bounds,
        "order_thirteen_exact_block_census": census,
        "summary": {
            "constructed_word_count": 7, "constructed_key_count": 3,
            "key_cardinalities": {"sk15": 2, "sk17": 4, "satellite_singleton": 1},
            "previous_constructed_word_count": 4,
            "extra_actual_sk17_word_count": 2, "new_singleton_satellite_word_count": 1,
            "net_actual_deficit_increment_per_padding_cell": 2,
            "base_total_outdegree": 59,
            "base_edges_into_constructed_targets": 4,
            "base_edges_into_other_targets": 55,
            "lifted_replay_count": len(replays),
            "minimal_order_replay_count": len(minimal), "high_order_replay_count": len(high),
            "strict_inverse_and_outdegree_replay_count": len(replays) + len(minimal),
            "old_key_separation_replay_count": len(replays),
            "old_output_and_seed_batches_checked": sum(
                row["old_output_and_seed_batch_count"] for row in replays),
            "lower_bound_replay_count": len(bounds),
            "collision_key_coefficient_unchanged": 29,
            "deficit_coefficient_before": 52, "deficit_coefficient_after": 54,
            "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
            "exact_order_thirteen_three_key_sizes": {"sk15": 2, "sk17": 4,
                                                       "satellite_singleton": 1},
            "seven_words_exactly_saturate_three_keys_at_order_thirteen": True,
            "general_actual_source_saturation_claimed": False,
            "general_actual_target_saturation_claimed": False,
            "other_target_keys_classified": False,
            "area_nine_arbitrary_order_classification_claimed": False,
            "area_ten_arbitrary_order_classification_claimed": False,
            "saved_target_coefficients_used": False, "solver_used": False,
            "natural_area_partner_constructed": False, "natural_area_partner_excluded": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


def write_new(result: dict, path: Path = DEFAULT_WITNESS) -> None:
    require(not path.exists(), f"refusing to overwrite formal witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), path)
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
    result = build_analysis()
    if arguments.write_new:
        write_new(result)
    else:
        sys.stdout.buffer.write(canonical_bytes(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
