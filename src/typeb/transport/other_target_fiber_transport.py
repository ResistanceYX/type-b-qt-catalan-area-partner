#!/usr/bin/env python3
"""Round 205: target-key grouping and actual fibers of the 55 other edges.

The seven-word Round-204 system has 55 core outedges missing the eighteen
constructed sextuple targets.  They hit 54 words in 33 descent keys.  A separate
complete order-thirteen census gives 57 actual words in those keys, with size
histogram 19/6/6/2 and deficit 24.  Lifting all 57 actual representatives gives
only arbitrary-order lower bounds, never general saturation.  Symbolic certificates
separate the 33 keys from every old output/seed key and, across the one-padding
mismatch, from all 41 previous source keys.  Hence the v_a coefficients become
17 collision keys and 39 weighted deficit.  No saved target or solver is read.
"""
from __future__ import annotations

import argparse
import collections
import copy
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
from . import sk17_block_pair_fiber as block

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "other-target-fiber-transport.json"

VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes
path_record = base.path_record
root_filter_partition = base.root_filter_partition
path_from_partition = base.path_from_partition
base_block_system = block.base_block_system
base_target_records = incoming.base_target_records
base_incoming_graph = incoming.base_incoming_graph
augmented_loss_word = incoming.augmented_loss_word
lift_word = incoming.lift_word
lift_signature = incoming.lift_signature
source_padding_from_signature = incoming.source_padding_from_signature
old_constructed_key_batches = incoming.old_constructed_key_batches
old_family_invariants = incoming.old_family_invariants
source_base_invariants = incoming.source_base_invariants
old_output_bounds = incoming.old_output_bounds
source_bound = incoming.source_bound
validate_padding = residual.validate_padding
confluence_padding_choices = residual.confluence_padding_choices
residual_bound = residual.residual_bound
enumerate_all_words = research.enumerate_paths
word_area = research.area

# ROUND205_SHARED_BODY_START
REPLAY_ORDERS = tuple(range(13, 21))
REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREAS = tuple(range(10, 22))
HIGH_ORDER_CASES = (
    (50, (10, 11, 12, 13, 20, 25)),
    (1000, (10, 11, 12, 13, 25, 100)),
)
EXPECTED_REPLAY_COUNT = 54
EXPECTED_ORDER_THIRTEEN_PATH_COUNT = 10400600
EXPECTED_AREA_TEN_PATH_COUNT = 24147
EXPECTED_AREA_TEN_KEY_COUNT = 19892
EXPECTED_AREA_TEN_HISTOGRAM = ((1, 16390), (2, 2906), (3, 474),
                               (4, 90), (5, 29), (6, 3))
EXPECTED_TARGET_HISTOGRAM = ((1, 19), (2, 6), (3, 6), (4, 2))
EXPECTED_INCOMING_HISTOGRAM = ((1, 19), (2, 8), (3, 4), (4, 2))
EXPECTED_TARGET_KEY_SIGNATURES = (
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
EXPECTED_UNHIT_ACTUAL_WORDS = (
    "NENENNEENENENNNEEENENNNENN",
    "NENENNEENENENNNEENNEENNEEE",
    "NENENNENNEEENENENNNEENNEEE",
)
EXPECTED_DUPLICATE_TARGET_WORD = "NENENNEENENNEENENNNENENEEN"


@functools.lru_cache(maxsize=1)
def base_other_target_system() -> dict:
    """Mechanically rebuild all 55 non-target outedges and their 33 key groups."""
    sources = base_block_system()
    constructed_targets = {row["word"] for row in base_target_records()}
    require(len(constructed_targets) == 18, constructed_targets)
    edges = []
    for member in sources["members"]:
        for row in member["legal_rows"]:
            target, reason = augmented_loss_word(13, member["word"], row)
            require(target is not None and reason == "legal", (member, row, reason))
            if target in constructed_targets:
                continue
            actual = path_record(target)
            require(actual["area"] == 10, (member, row, target, actual))
            edges.append({
                "edge_code": member["member_code"] + f":row{row:02d}",
                "source_member": member["member_code"],
                "source_key_code": member["key_code"],
                "source_status": member["round203_status"],
                "source_word": member["word"], "row": row,
                "target_word": target,
                "target_signature": actual["descent_positions"],
            })
    require(len(edges) == 55, len(edges))
    require(len({row["edge_code"] for row in edges}) == 55, edges)
    require(len({(row["source_word"], row["row"], row["target_word"])
                 for row in edges}) == 55, "duplicate edge")
    require(collections.Counter(
        row["source_status"] == "previous_constructed" for row in edges
    ) == {True: 30, False: 25}, edges)
    grouped = collections.defaultdict(list)
    for edge in edges:
        grouped[tuple(edge["target_signature"])].append(edge)
    require(tuple(sorted(grouped)) == EXPECTED_TARGET_KEY_SIGNATURES, sorted(grouped))
    keys = []
    for index, target_signature in enumerate(sorted(grouped), 1):
        incident = sorted(grouped[target_signature], key=lambda row: row["edge_code"])
        words = sorted({row["target_word"] for row in incident})
        for edge in incident:
            edge["target_key_code"] = f"ot{index:02d}"
        keys.append({
            "target_key_code": f"ot{index:02d}",
            "descent_positions": list(target_signature),
            "incoming_edges": incident,
            "incoming_edge_count": len(incident),
            "incoming_source_count": len({row["source_word"] for row in incident}),
            "previous_source_edge_count": sum(
                row["source_status"] == "previous_constructed" for row in incident),
            "new_source_edge_count": sum(
                row["source_status"] != "previous_constructed" for row in incident),
            "constructed_target_words": words,
            "constructed_target_word_count": len(words),
            "edge_minus_distinct_word_count": len(incident) - len(words),
        })
    incoming_histogram = tuple(sorted(collections.Counter(
        row["incoming_edge_count"] for row in keys).items()))
    require(incoming_histogram == EXPECTED_INCOMING_HISTOGRAM, incoming_histogram)
    target_word_counts = collections.Counter(row["target_word"] for row in edges)
    duplicate_rows = []
    for key in keys:
        for word in key["constructed_target_words"]:
            if target_word_counts[word] > 1:
                duplicate_rows.append({
                    "target_key_code": key["target_key_code"], "target_word": word,
                    "incoming_edge_count": target_word_counts[word],
                    "edge_codes": [row["edge_code"] for row in key["incoming_edges"]
                                   if row["target_word"] == word],
                })
    require(len(duplicate_rows) == 1 and
            duplicate_rows[0]["target_key_code"] == "ot14" and
            duplicate_rows[0]["target_word"] == EXPECTED_DUPLICATE_TARGET_WORD and
            duplicate_rows[0]["incoming_edge_count"] == 2, duplicate_rows)
    return {
        "order": 13, "source_area": 9, "target_area": 10,
        "source_word_count": 7, "source_key_count": 3,
        "total_source_outdegree": 59,
        "edges_into_eighteen_constructed_sextuple_targets": 4,
        "other_target_edges": edges, "other_target_edge_count": 55,
        "previous_constructed_source_other_edge_count": 30,
        "three_new_source_other_edge_count": 25,
        "distinct_constructed_target_word_count": len(target_word_counts),
        "target_keys": keys, "target_key_count": len(keys),
        "incoming_edges_per_key_histogram": [
            {"incoming_edge_count": size, "key_count": count}
            for size, count in incoming_histogram],
        "duplicate_constructed_target_word_rows": duplicate_rows,
        "edge_count_is_not_actual_fiber_size": True,
        "actual_fibers_enumerated_here": False,
    }


@functools.lru_cache(maxsize=1)
def exact_order_thirteen_other_target_census() -> dict:
    """Complete finite census; its exact fiber sizes are not arbitrary-order claims."""
    constructed = base_other_target_system()
    expected = {tuple(row["descent_positions"]): row for row in constructed["target_keys"]}
    actual_words = collections.defaultdict(list)
    area_ten_counts = collections.Counter()
    words = enumerate_all_words(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        if word_area(word) != 10:
            continue
        target_signature = tuple(path_record(word)["descent_positions"])
        area_ten_counts[target_signature] += 1
        if target_signature in expected:
            actual_words[target_signature].append(word)
    histogram = tuple(sorted(collections.Counter(area_ten_counts.values()).items()))
    require((sum(area_ten_counts.values()), len(area_ten_counts), histogram) ==
            (EXPECTED_AREA_TEN_PATH_COUNT, EXPECTED_AREA_TEN_KEY_COUNT,
             EXPECTED_AREA_TEN_HISTOGRAM),
            (sum(area_ten_counts.values()), len(area_ten_counts), histogram))
    fibers = []
    for key in constructed["target_keys"]:
        target_signature = tuple(key["descent_positions"])
        actual = sorted(actual_words[target_signature])
        constructed_words = key["constructed_target_words"]
        require(actual and set(constructed_words) <= set(actual),
                (key["target_key_code"], actual, constructed_words))
        unhit = sorted(set(actual) - set(constructed_words))
        fibers.append({
            "target_key_code": key["target_key_code"],
            "descent_positions": key["descent_positions"],
            "incoming_edge_count": key["incoming_edge_count"],
            "constructed_target_words": constructed_words,
            "constructed_target_word_count": len(constructed_words),
            "actual_words": actual, "actual_global_fiber_size": len(actual),
            "actual_key_deficit": len(actual) - 1,
            "is_actual_collision_key": len(actual) >= 2,
            "unhit_actual_words": unhit, "unhit_actual_word_count": len(unhit),
            "all_constructed_target_words_belong_to_actual_fiber": True,
            "exact_for_order_thirteen_only": True,
        })
    target_histogram = tuple(sorted(collections.Counter(
        row["actual_global_fiber_size"] for row in fibers).items()))
    require(target_histogram == EXPECTED_TARGET_HISTOGRAM, target_histogram)
    unhit_words = tuple(sorted(word for row in fibers for word in row["unhit_actual_words"]))
    require(unhit_words == EXPECTED_UNHIT_ACTUAL_WORDS, unhit_words)
    require(sum(row["actual_global_fiber_size"] for row in fibers) == 57, fibers)
    require(sum(row["actual_key_deficit"] for row in fibers) == 24, fibers)
    return {
        "order": 13, "complete_path_enumeration_performed": True,
        "all_shifted_ballot_paths_at_order": len(words),
        "area_ten_path_count": sum(area_ten_counts.values()),
        "area_ten_different_key_count": len(area_ten_counts),
        "area_ten_key_deficit": sum(area_ten_counts.values()) - len(area_ten_counts),
        "area_ten_fiber_size_histogram": [
            {"fiber_size": size, "key_count": count} for size, count in histogram],
        "area_ten_maximum_actual_fiber_size": max(area_ten_counts.values()),
        "target_key_fibers": fibers,
        "target_actual_fiber_size_histogram": [
            {"fiber_size": size, "key_count": count}
            for size, count in target_histogram],
        "target_actual_word_count": 57,
        "target_actual_collision_key_count": 14,
        "target_actual_key_deficit": 24,
        "constructed_target_word_count": 54,
        "constructed_words_outside_actual_fibers": 0,
        "unhit_actual_words": list(unhit_words), "unhit_actual_word_count": 3,
        "actual_word_count_minus_constructed_word_count": 3,
        "arbitrary_order_actual_saturation_claimed": False,
        "area_ten_arbitrary_order_complete_classification_claimed": False,
    }


@functools.lru_cache(maxsize=1)
def base_target_fiber_system() -> dict:
    result = copy.deepcopy(base_other_target_system())
    census = exact_order_thirteen_other_target_census()
    by_code = {row["target_key_code"]: row for row in census["target_key_fibers"]}
    for key in result["target_keys"]:
        fiber = by_code[key["target_key_code"]]
        for field in ("actual_words", "actual_global_fiber_size", "actual_key_deficit",
                      "is_actual_collision_key", "unhit_actual_words",
                      "unhit_actual_word_count"):
            key[field] = fiber[field]
    result["actual_fibers_enumerated_here"] = True
    result["actual_fibers_exact_at_order_thirteen_only"] = True
    return result


@functools.lru_cache(maxsize=1)
def other_source_keys_41() -> tuple[dict, ...]:
    graph = base_incoming_graph()
    rows = [{"source_key_code": row["source_key_code"],
             "descent_positions": row["descent_positions"]}
            for row in graph["source_keys"]]
    satellite = next(row for row in base_block_system()["key_groups"]
                     if row["key_code"] == "satellite_singleton")
    rows.append({"source_key_code": "satellite_singleton",
                 "descent_positions": satellite["descent_positions"]})
    require(len(rows) == 41 and len({tuple(row["descent_positions"])
                                    for row in rows}) == 41, rows)
    return tuple(rows)


@functools.lru_cache(maxsize=1)
def old_target_key_certificates() -> tuple[dict, ...]:
    """Exclude old outputs/seeds without misapplying the older H2-only interface."""
    grouped = collections.defaultdict(list)
    for old in old_family_invariants():
        grouped[(old["odd_constant_O"], old["even_constant_C"],
                 tuple(old["high_tail_above_14"]))].append(old)
    certificates = []
    for key in base_other_target_system()["target_keys"]:
        invariant = source_base_invariants(tuple(key["descent_positions"]))
        triple = (invariant["odd_constant_O"], invariant["even_constant_C"],
                  tuple(invariant["high_tail_above_14"]))
        candidates = grouped.get(triple, [])
        eliminations = []
        for old in candidates:
            if old["medium_tail_above_2"] is not None:
                require(old["medium_tail_above_2"] != invariant["medium_tail_above_2"],
                        (key["target_key_code"], old, invariant))
                eliminations.append({
                    "family_code": old["family_code"],
                    "reason": "fixed_H2_tail_differs",
                    "old_H2": old["medium_tail_above_2"],
                    "target_H2": invariant["medium_tail_above_2"],
                })
            else:
                # quadruple_output has mandatory core offsets 8,18 relative to k=n-13;
                # its variable padding can only add offsets <=4.  The unique candidate
                # ot13 has H2={6,12,18}, so mandatory offset 8 is impossible.
                require(old["family_code"] == "quadruple_output" and
                        old["maximum_padding_even_offset"] == 4 and
                        key["target_key_code"] == "ot13" and
                        invariant["medium_tail_above_2"] == [6, 12, 18] and
                        8 not in invariant["medium_tail_above_2"],
                        (key["target_key_code"], old, invariant))
                eliminations.append({
                    "family_code": old["family_code"],
                    "reason": "mandatory_old_even_offset_8_absent_from_target_H2",
                    "old_mandatory_core_offsets_above_2": [8, 18],
                    "old_maximum_variable_padding_offset": 4,
                    "target_H2": invariant["medium_tail_above_2"],
                })
        certificates.append({
            "target_key_code": key["target_key_code"], **invariant,
            "initial_old_candidates_after_O_C_H14": [
                row["family_code"] for row in candidates],
            "candidate_eliminations": eliminations,
            "all_initial_candidates_eliminated": True,
            "separated_from_old_family_codes": [row["family_code"] for row in candidates],
        })
    require(len(certificates) == 33 and
            sum(bool(row["initial_old_candidates_after_O_C_H14"])
                for row in certificates) == 1 and
            certificates[12]["initial_old_candidates_after_O_C_H14"] ==
            ["quadruple_output"], certificates)
    return tuple(certificates)


@functools.lru_cache(maxsize=1)
def cross_source_key_certificates() -> tuple[dict, ...]:
    """Compare target padding m with source padding m+1, then use position 2k+2."""
    certificates = []
    for key in base_other_target_system()["target_keys"]:
        target = source_base_invariants(tuple(key["descent_positions"]))
        candidates = []
        for source in other_source_keys_41():
            invariant = source_base_invariants(tuple(source["descent_positions"]))
            if (invariant["odd_constant_O"] == target["odd_constant_O"] + 2 and
                    invariant["even_constant_C"] == target["even_constant_C"] - 1 and
                    invariant["high_tail_above_14"] == target["high_tail_above_14"] and
                    invariant["medium_tail_above_2"] == target["medium_tail_above_2"]):
                candidates.append({"source_key_code": source["source_key_code"],
                                   **invariant})
        eliminations = []
        for source in candidates:
            source_row = next(row for row in other_source_keys_41()
                              if row["source_key_code"] == source["source_key_code"])
            target_has_two = 2 in key["descent_positions"]
            source_has_two = 2 in source_row["descent_positions"]
            require(target_has_two and not source_has_two,
                    (key["target_key_code"], source, target_has_two, source_has_two))
            eliminations.append({
                "source_key_code": source["source_key_code"],
                "reason": "target_base_even_2_lifts_to_2k+2_but_source_padding_stops_at_2k-2",
                "target_base_contains_even_2": target_has_two,
                "source_base_contains_even_2": source_has_two,
            })
        certificates.append({
            "target_key_code": key["target_key_code"],
            "target_invariants": target,
            "required_source_invariant_relation": {
                "odd_constant_O": target["odd_constant_O"] + 2,
                "even_constant_C": target["even_constant_C"] - 1,
                "high_tail_above_14": target["high_tail_above_14"],
                "medium_tail_above_2": target["medium_tail_above_2"],
            },
            "initial_source_candidates_after_padding_adjustment": [
                row["source_key_code"] for row in candidates],
            "candidate_eliminations": eliminations,
            "all_initial_candidates_eliminated": True,
        })
    expected = {
        "ot31": ["sk15", "satellite_singleton"],
        "ot32": ["sk15", "satellite_singleton"],
        "ot33": ["sk14", "sk17"],
    }
    actual = {row["target_key_code"]:
              row["initial_source_candidates_after_padding_adjustment"]
              for row in certificates
              if row["initial_source_candidates_after_padding_adjustment"]}
    require(actual == expected, actual)
    return tuple(certificates)


def target_canonical_padding_rows(area: int) -> tuple[int, ...]:
    require(type(area) is int and area >= 10, area)
    return tuple(range(0, 2 * (area - 10), 2))


def target_replay(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        exhaustive_edges: bool = True, check_old_key_separation: bool = False,
        check_cross_source_separation: bool = False, include_words: bool = True) -> dict:
    """Lift 57 actual representatives and optionally replay the 55 core edges."""
    validate_padding(n, padding_rows)
    k, m = n - 13, len(padding_rows)
    area = 10 + m
    base_result = base_target_fiber_system()
    lifted_edges = []
    if exhaustive_edges:
        for edge in base_result["other_target_edges"]:
            source = lift_word(n, edge["source_word"], padding_rows)
            target = lift_word(n, edge["target_word"], padding_rows)
            row = k + edge["row"]
            actual, reason = augmented_loss_word(n, source, row)
            require(actual == target and reason == "legal",
                    (n, padding_rows, edge, actual, reason))
            actual_record = path_record(target)
            require(actual_record["area"] == area and
                    tuple(actual_record["descent_positions"]) == lift_signature(
                        n, edge["target_signature"], padding_rows),
                    (n, padding_rows, edge, actual_record))
            lifted_edges.append({
                "base_edge_code": edge["edge_code"],
                "target_key_code": edge["target_key_code"],
                "source_member": edge["source_member"], "row": row,
                "source_word": source if include_words else None,
                "target_word": target if include_words else None,
                "source_word_sha256": hashlib.sha256(source.encode("ascii")).hexdigest(),
                "target_word_sha256": hashlib.sha256(target.encode("ascii")).hexdigest(),
                "strict_forward_augmentation_replayed": True,
            })
        require(len(lifted_edges) == 55 and
                len({row["target_word_sha256"] for row in lifted_edges}) == 54,
                (n, padding_rows, len(lifted_edges)))
    key_rows = []
    lifted_signatures = set()
    all_actual_hashes = set()
    for key in base_result["target_keys"]:
        target_signature = lift_signature(n, key["descent_positions"], padding_rows)
        require(source_padding_from_signature(n, target_signature) == padding_rows,
                (n, padding_rows, key["target_key_code"], target_signature))
        actual_words = [lift_word(n, word, padding_rows) for word in key["actual_words"]]
        constructed_words = [lift_word(n, word, padding_rows)
                             for word in key["constructed_target_words"]]
        unhit_words = [lift_word(n, word, padding_rows)
                       for word in key["unhit_actual_words"]]
        require(len(actual_words) == key["actual_global_fiber_size"] and
                len(set(actual_words)) == len(actual_words) and
                set(constructed_words) <= set(actual_words) and
                set(unhit_words) == set(actual_words) - set(constructed_words),
                (n, padding_rows, key["target_key_code"]))
        for word in actual_words:
            actual = path_record(word)
            require(actual["area"] == area and
                    tuple(actual["descent_positions"]) == target_signature,
                    (n, padding_rows, key["target_key_code"], word, actual))
            if check_strict_inverse:
                partition = root_filter_partition(n, word)
                require(path_from_partition(n, partition) == word,
                        (n, padding_rows, key["target_key_code"], word))
        hashes = [hashlib.sha256(word.encode("ascii")).hexdigest() for word in actual_words]
        all_actual_hashes.update(hashes)
        lifted_signatures.add(target_signature)
        key_rows.append({
            "target_key_code": key["target_key_code"],
            "descent_positions": list(target_signature),
            "base_actual_fiber_size_exact_at_order_thirteen":
                key["actual_global_fiber_size"],
            "actual_representative_count": len(actual_words),
            "actual_global_fiber_size_lower_bound": len(actual_words),
            "actual_key_deficit_lower_bound": len(actual_words) - 1,
            "is_actual_collision_key_lower_bound": len(actual_words) >= 2,
            "actual_representative_words": actual_words if include_words else [],
            "actual_representative_word_sha256": hashes,
            "constructed_target_word_count": len(constructed_words),
            "constructed_target_words": constructed_words if include_words else [],
            "constructed_target_word_sha256": [
                hashlib.sha256(word.encode("ascii")).hexdigest()
                for word in constructed_words],
            "unhit_actual_representative_count": len(unhit_words),
            "unhit_actual_representative_words": unhit_words if include_words else [],
            "base_incoming_edge_count": key["incoming_edge_count"],
            "strict_inverse_checked_for_every_actual_representative": check_strict_inverse,
            "actual_global_fiber_enumerated_at_this_order": False,
            "arbitrary_order_saturation_claimed": False,
        })
    require(len(key_rows) == len(lifted_signatures) == 33 and
            len(all_actual_hashes) == 57 and
            sum(row["actual_representative_count"] for row in key_rows) == 57 and
            sum(row["is_actual_collision_key_lower_bound"] for row in key_rows) == 14 and
            sum(row["actual_key_deficit_lower_bound"] for row in key_rows) == 24 and
            sum(row["constructed_target_word_count"] for row in key_rows) == 54 and
            sum(row["unhit_actual_representative_count"] for row in key_rows) == 3,
            (n, padding_rows))
    old_batch_count = None
    if check_old_key_separation:
        old_batches = old_constructed_key_batches(n, area, include_seeds=True)
        old_signatures = {tuple(row["descent_positions"]) for row in old_batches}
        require(lifted_signatures.isdisjoint(old_signatures),
                (n, padding_rows, lifted_signatures & old_signatures))
        old_batch_count = len(old_batches)
    source_padding_cell_count = None
    source_signature_count = None
    if check_cross_source_separation:
        source_signatures = set()
        source_cells = confluence_padding_choices(n, m + 1)
        for source_padding in source_cells:
            for source in other_source_keys_41():
                source_signatures.add(lift_signature(
                    n, source["descent_positions"], source_padding))
        require(len(source_signatures) == 41 * len(source_cells) and
                lifted_signatures.isdisjoint(source_signatures),
                (n, padding_rows, len(source_cells), len(source_signatures),
                 lifted_signatures & source_signatures))
        source_padding_cell_count = len(source_cells)
        source_signature_count = len(source_signatures)
    return {
        "order": n, "padding_rows": list(padding_rows), "added_corner_count": m,
        "shift_k": k, "source_area_of_core_edges": 9 + m, "target_area": area,
        "other_core_edge_count_replayed": len(lifted_edges),
        "other_core_edges": lifted_edges,
        "exhaustive_core_edge_replay": exhaustive_edges,
        "additional_low_row_outgoing_edges_classified": False,
        "target_key_count": 33, "distinct_constructed_target_word_count": 54,
        "actual_representative_word_count": 57,
        "actual_collision_key_lower_bound": 14,
        "actual_key_deficit_lower_bound": 24,
        "unhit_actual_representative_word_count": 3,
        "strict_inverse_checked": check_strict_inverse,
        "words_included": include_words,
        "source_padding_recovered_from_every_target_key": True,
        "old_output_and_seed_batch_count": old_batch_count,
        "all_33_keys_disjoint_from_old_outputs_and_seeds": (
            True if check_old_key_separation else None),
        "cross_source_padding_cell_count": source_padding_cell_count,
        "cross_source_lifted_signature_count": source_signature_count,
        "all_33_keys_disjoint_from_41_shifted_source_keys": (
            True if check_cross_source_separation else None),
        "target_keys": key_rows,
        "actual_global_fibers_enumerated_for_arbitrary_order": False,
        "actual_representatives_give_lower_bounds_only": True,
    }


def lifted_replays() -> list[dict]:
    records = []
    for n in REPLAY_ORDERS:
        for added in range(REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in confluence_padding_choices(n, added):
                records.append(target_replay(
                    n, choice, check_strict_inverse=True, exhaustive_edges=True,
                    check_old_key_separation=True, check_cross_source_separation=True,
                    include_words=False))
    require(len(records) == EXPECTED_REPLAY_COUNT, len(records))
    return records


def minimal_area_replays() -> list[dict]:
    records = []
    for area in MINIMAL_AREAS:
        n = 2 * area - 7
        padding = target_canonical_padding_rows(area)
        validate_padding(n, padding)
        require(residual_bound(n, area) == 1 and
                len(confluence_padding_choices(n, area - 10)) == 1,
                (n, area, padding))
        record = target_replay(
            n, padding, check_strict_inverse=True, exhaustive_edges=True,
            check_old_key_separation=False, check_cross_source_separation=False,
            include_words=True)
        record["minimal_order_for_target_area"] = True
        records.append(record)
    return records


def high_order_replays() -> list[dict]:
    records = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            padding = target_canonical_padding_rows(area)
            validate_padding(n, padding)
            record = target_replay(
                n, padding, check_strict_inverse=False, exhaustive_edges=False,
                check_old_key_separation=False, check_cross_source_separation=False,
                include_words=False)
            record.update({
                "selected_high_order_representative_only": True,
                "full_area_fiber_enumerated": False,
                "strict_partition_inverse_replayed": False,
                "core_edges_symbolically_lifted_not_rerun": True,
                "arithmetic_target_padding_keys": residual_bound(n, area),
            })
            records.append(record)
    return records


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    round204_collision = b + t + q + u + 3 * v + 29 * w
    round204_deficit = b + 2 * t + 3 * q + 4 * u + 15 * v + 54 * w
    collision = round204_collision + 14 * v
    deficit = round204_deficit + 24 * v
    return {
        "order": n, "area": area, **bounds,
        "round204_collision_key_lower_bound": round204_collision,
        "round204_deficit_lower_bound": round204_deficit,
        "other_target_new_actual_key_count_lower_bound": 33 * v,
        "other_target_new_actual_path_count_lower_bound": 57 * v,
        "other_target_new_collision_key_increment": 14 * v,
        "other_target_new_deficit_increment": 24 * v,
        "improved_collision_key_lower_bound": collision,
        "improved_cardinality_weighted_deficit_lower_bound": deficit,
        "v_coefficient_collision_before": 3, "v_coefficient_collision_after": 17,
        "v_coefficient_deficit_before": 15, "v_coefficient_deficit_after": 39,
        "source_v_next_coefficient_collision_unchanged": 29,
        "source_v_next_coefficient_deficit_unchanged": 54,
        "actual_fiber_cardinalities_are_lower_bounds_not_exact_arbitrary_order_sizes": True,
    }


def lower_bound_replays() -> list[dict]:
    records = []
    for n in REPLAY_ORDERS:
        for added in range(REPLAY_MAX_ADDED_CORNERS + 1):
            area = 10 + added
            record = improved_lower_bound(n, area)
            cells = len(confluence_padding_choices(n, added))
            require(record["v"] == cells == residual_bound(n, area),
                    (n, area, record, cells))
            record["target_padding_cells_in_replay_section"] = cells
            record["source_padding_cells_at_same_area"] = record["w"]
            records.append(record)
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            record = improved_lower_bound(n, area)
            record["target_padding_cells_in_replay_section"] = residual_bound(n, area)
            record["source_padding_cells_at_same_area"] = source_bound(n, area)
            records.append(record)
    base_ten = improved_lower_bound(13, 10)
    require((base_ten["round204_collision_key_lower_bound"],
             base_ten["improved_collision_key_lower_bound"],
             base_ten["round204_deficit_lower_bound"],
             base_ten["improved_cardinality_weighted_deficit_lower_bound"]) ==
            (4, 18, 19, 43), base_ten)
    base_nine = improved_lower_bound(13, 9)
    require((base_nine["round204_collision_key_lower_bound"],
             base_nine["improved_collision_key_lower_bound"],
             base_nine["round204_deficit_lower_bound"],
             base_nine["improved_cardinality_weighted_deficit_lower_bound"]) ==
            (32, 32, 64, 64), base_nine)
    require(len(records) == 52, len(records))
    return records


def arbitrary_order_theorem() -> dict:
    return {
        "base_edge_and_key_grouping": (
            "Among the 59 outedges of the seven-word system, exactly four enter the "
            "eighteen constructed sextuple targets. The other 55 edges hit 54 distinct "
            "words in 33 keys. Incoming multiplicities 1,2,3,4 occur for 19,8,4,2 keys. "
            "At ot14 two edges hit the same word, so edge count is not path count"
        ),
        "actual_representative_lifting": (
            "The separate complete order-thirteen census gives exactly 57 actual words "
            "in the 33 fibers, with size histogram 19,6,6,2 for sizes 1,2,3,4. Lift every "
            "one of these 57 words by NE-suspension and the same nonadjacent padding. "
            "This preserves distinctness, area shift and full descent key, proving at "
            "least 14 collision keys and deficit 24 in every target padding cell. Three "
            "actual words are not hit by the 55 edges and are included among the 57"
        ),
        "padding_recovery": (
            "For n>=13 put k=n-13 and t=|F|. The target area is 10+t. Every lifted "
            "signature has low even descents exactly {2r+2:r in F}, below the shifted "
            "base even positions. Thus F is recovered and different padding cells do "
            "not overlap. Their number is v_a(n)=binomial(n-a-3,a-10) for a>=10 and "
            "n>=2a-7, and zero outside that range"
        ),
        "old_output_and_seed_separation": (
            "Compare base (O,C,H14). Thirty-two target keys have no old candidate. "
            "The only candidate is ot13 versus quadruple_output. That old family has "
            "mandatory shifted even positions 2k+8 and 2k+18 and variable padding "
            "positions at most 2k+4, while ot13 has above-2 offsets {6,12,18}; hence "
            "mandatory 2k+8 cannot occur in ot13. All 33 target keys are new"
        ),
        "cross_source_padding_mismatch": (
            "At the same area a=10+t, the 41 previous source keys use t+1 padding "
            "rows. Equality would force O_s=O_t+2, C_s=C_t-1 and equal H14,H2. Only "
            "ot31/ot32 versus sk15 and satellite_singleton, and ot33 versus sk14 and "
            "sk17 survive. Each such target base signature contains even position 2 "
            "and the candidate source does not. It lifts to 2k+2, whereas source "
            "padding even positions stop at 2k-2, eliminating every candidate"
        ),
        "improved_formulas": (
            "c_a(n)>=b_a+t_a+q_a+u_a+17v_a+29v_{a+1}; "
            "P_a(n)-K_a(n)>=b_a+2t_a+3q_a+4u_a+39v_a+54v_{a+1}. "
            "At n=13,a=10 the extra quintuple term is u=1, so the complete constructive "
            "lower bounds become 18 and 43 instead of 4 and 19; 17 and 39 are the v_a "
            "coefficients, not that cell's totals. At n=13,a=9 they remain 32 and 64"
        ),
        "old_target_key_symbolic_certificates": list(old_target_key_certificates()),
        "cross_source_symbolic_certificates": list(cross_source_key_certificates()),
        "core_edge_classification_scope": (
            "Only the 55 lifted core outedges are grouped. Additional legal low-row "
            "outedges at higher order are not classified by this theorem"
        ),
        "finite_census_boundary": (
            "The exact sizes 19/6/6/2, total 57 and deficit 24 are exact only for the "
            "33 order-thirteen fibers. Their lifts prove arbitrary-order lower bounds; "
            "no general-order actual saturation or area-ten complete classification "
            "is asserted"
        ),
        "general_actual_target_saturation_claimed": False,
        "area_ten_arbitrary_order_complete_classification_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 205, "section": 211, "date": "2026-12-08",
        "title": "Other-target key grouping, actual fibers and the 17/39 lower bounds",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "the target-side outgoing graph of the seven-word system and the complete "
            "actual fibers of its 33 non-constructed target keys"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "update_package_created": False,
        "packaging_requires_independent_note_after_round_205": True,
    }


def build_analysis() -> dict:
    base_result = base_other_target_system()
    census = exact_order_thirteen_other_target_census()
    replays = lifted_replays()
    minimal = minimal_area_replays()
    high = high_order_replays()
    bounds = lower_bound_replays()
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "order_thirteen_other_target_edge_system": base_result,
        "order_thirteen_exact_other_target_census": census,
        "lifted_other_target_replays": replays,
        "minimal_order_target_area_replays": minimal,
        "high_order_selected_target_replays": high,
        "improved_lower_bound_replays": bounds,
        "summary": {
            "source_word_count": 7, "base_total_outdegree": 59,
            "edges_into_constructed_targets": 4, "other_target_edge_count": 55,
            "previous_source_other_edge_count": 30, "new_source_other_edge_count": 25,
            "distinct_constructed_target_word_count": 54, "target_key_count": 33,
            "incoming_edges_per_key_histogram": {
                str(size): count for size, count in EXPECTED_INCOMING_HISTOGRAM},
            "duplicate_constructed_target_word_count": 1,
            "order_thirteen_actual_target_word_count": 57,
            "order_thirteen_actual_fiber_histogram": {
                str(size): count for size, count in EXPECTED_TARGET_HISTOGRAM},
            "order_thirteen_actual_collision_key_count": 14,
            "order_thirteen_actual_key_deficit": 24,
            "unhit_actual_word_count": 3,
            "constructed_words_outside_actual_fibers": 0,
            "lifted_replay_count": len(replays),
            "minimal_order_replay_count": len(minimal),
            "high_order_replay_count": len(high),
            "strict_inverse_target_replay_count": len(replays) + len(minimal),
            "core_edges_replayed_per_strict_unit": 55,
            "total_strict_unit_core_edge_replays": 55 * (len(replays) + len(minimal)),
            "actual_representatives_per_unit": 57,
            "total_strict_unit_actual_representatives": 57 * (len(replays) + len(minimal)),
            "old_key_separation_replay_count": len(replays),
            "cross_source_separation_replay_count": len(replays),
            "old_output_and_seed_batches_checked": sum(
                row["old_output_and_seed_batch_count"] for row in replays),
            "cross_source_padding_cells_checked": sum(
                row["cross_source_padding_cell_count"] for row in replays),
            "cross_source_lifted_signatures_checked": sum(
                row["cross_source_lifted_signature_count"] for row in replays),
            "lower_bound_replay_count": len(bounds),
            "v_coefficient_collision_before": 3, "v_coefficient_collision_after": 17,
            "v_coefficient_deficit_before": 15, "v_coefficient_deficit_after": 39,
            "v_next_source_coefficients_unchanged": [29, 54],
            "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
            "area_ten_path_count": EXPECTED_AREA_TEN_PATH_COUNT,
            "area_ten_key_count": EXPECTED_AREA_TEN_KEY_COUNT,
            "general_actual_target_saturation_claimed": False,
            "additional_low_row_outgoing_edges_classified": False,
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

# ROUND205_SHARED_BODY_END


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
