#!/usr/bin/env python3
"""Round 203: complete single-row incoming graphs of the three sextuple cores.

The 92 base core-reduction edges lift by NE-suspension and padding.  Each padded
row adds one ordinary incoming edge per target member.  Low even descents recover
the source padding, giving 40+3m source keys and 92+18m distinct source words in
each constructed output cell.  Padding-deletion source keys are exactly the old
output keys with one fewer padding row, so they add no new global lower bound.
The 40 core source keys give 29 collision keys and deficit 52 per padding cell.
A complete order-thirteen source-fiber census finds one constructed source key
with two extra actual words; their sixteen forward edges all miss the three
sextuple targets.  No saved target or solver is read.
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

from typeb.core import research
from . import inert_corner_collision_propagation as base
from . import residual_sextuple_core_confluence as residual

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "sextuple-incoming-graph-transport.json"

CONFLUENCE_REPLAY_ORDERS = tuple(range(13, 21))
CONFLUENCE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(10, 21))
HIGH_ORDER_CASES = (
    (50, (10, 11, 12, 13, 25)),
    (1000, (10, 11, 12, 13, 25, 100)),
)
EXPECTED_CONFLUENCE_REPLAY_COUNT = 54
EXPECTED_ORDER_THIRTEEN_PATH_COUNT = 10400600
EXPECTED_AREA_NINE_PATH_COUNT = 17025
EXPECTED_AREA_NINE_KEY_COUNT = 14669
EXPECTED_AREA_NINE_HISTOGRAM = ((1, 12621), (2, 1784), (3, 226), (4, 32), (5, 6))
EXPECTED_AREA_TEN_PATH_COUNT = 24147
EXPECTED_AREA_TEN_KEY_COUNT = 19892
EXPECTED_AREA_TEN_HISTOGRAM = ((1, 16390), (2, 2906), (3, 474),
                               (4, 90), (5, 29), (6, 3))
FAMILIES = ("two_heavy", "three_heavy", "terminal_compression")
HEAVY_OFFSET_PAIRS = tuple(itertools.combinations((2, 5, 8, 11), 2))
OPERATION_NAMES = {
    1: "ordinary_support_0_to_1",
    2: "double_loss_1_to_2",
    3: "triple_loss_2_to_3",
}

VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes


def signature(word: str) -> tuple[int, ...]:
    return tuple(base.path_record(word)["descent_positions"])


def strict_losses(n: int, word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    partition = base.root_filter_partition(n, word)
    delta = base.staircase(n)
    losses = tuple(delta[row] - (partition[row] if row < len(partition) else 0)
                   for row in range(n))
    require(sum(losses) == research.area(word), (n, word, partition, losses))
    return partition, losses


def reduced_loss_word(n: int, word: str, row: int) -> str | None:
    """Delete one unit of target loss, hence increasing one strict part by one."""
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
    delta = base.staircase(n)
    if any(candidate[i] > delta[i] for i in range(len(candidate))):
        return None
    try:
        source = base.path_from_partition(n, tuple(candidate))
    except VerificationError:
        return None
    require(research.area(source) == research.area(word) - 1, (n, word, row, source))
    return source


def augmented_loss_word(n: int, word: str, row: int) -> tuple[str | None, str]:
    """Increase one row loss by one, or return the precise local blocking reason."""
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
    # Decreasing a part cannot violate the shifted-staircase upper bound.
    try:
        target = base.path_from_partition(n, tuple(candidate))
    except VerificationError as error:
        return None, "strict_inverse_" + str(error.args[0])
    require(research.area(target) == research.area(word) + 1, (n, word, row, target))
    return target, "legal"


def base_target_records() -> list[dict]:
    records = []
    for x_offset, y_offset in HEAVY_OFFSET_PAIRS:
        support = tuple(sorted((1, 4, 7, 10, x_offset, x_offset + 1,
                                y_offset, y_offset + 1)))
        word = base.decorated_word(13, support, (x_offset, y_offset))
        records.append({
            "target_id": f"two_heavy:x{x_offset}_y{y_offset}",
            "family": "two_heavy", "member_code": f"x{x_offset}_y{y_offset}",
            "seed_group": "near" if x_offset == 2 else "far", "word": word,
        })
    for family in residual.RESIDUAL_FAMILIES:
        for group, member_code, losses in residual.member_specs(family):
            word = residual.suspended_padded_word(13, losses, ())
            records.append({
                "target_id": f"{family}:{group}:{member_code}", "family": family,
                "member_code": member_code, "seed_group": group, "word": word,
                "base_losses": [list(row) for row in losses],
            })
    require(len(records) == 18 and len({row["word"] for row in records}) == 18, records)
    family_signatures = {}
    for record in records:
        word = record["word"]
        actual = base.path_record(word)
        partition, losses = strict_losses(13, word)
        record.update({
            "area": actual["area"], "descent_positions": actual["descent_positions"],
            "losses": [[row, loss] for row, loss in enumerate(losses) if loss],
            "strict_partition_length": len(partition),
        })
        require(actual["area"] == 10, record)
        family_signatures.setdefault(record["family"], set()).add(signature(word))
    require([len(family_signatures[family]) for family in FAMILIES] == [1, 1, 1],
            family_signatures)
    return records


# ROUND203_BODY_START
@functools.lru_cache(maxsize=1)
def base_incoming_graph() -> dict:
    targets = base_target_records()
    edges = []
    for target in targets:
        for row, target_loss in enumerate(dict(target["losses"]).get(row, 0)
                                            for row in range(13)):
            if not target_loss:
                continue
            source = reduced_loss_word(13, target["word"], row)
            if source is None:
                continue
            require(target_loss <= 3, (target, row, target_loss))
            source_signature = signature(source)
            edges.append({
                "edge_code": target["target_id"] + f":row{row}",
                "family": target["family"], "target_id": target["target_id"],
                "row": row, "operation": OPERATION_NAMES[target_loss],
                "source_loss": target_loss - 1, "target_loss": target_loss,
                "source_word": source, "target_word": target["word"],
                "source_signature": list(source_signature),
                "target_signature": list(target["descent_positions"]),
            })
    require(len(edges) == 92 and len({row["edge_code"] for row in edges}) == 92, len(edges))
    require(len({row["source_word"] for row in edges}) == 92, "base source-word collision")
    require(len({(row["source_word"], row["target_word"], row["row"])
                 for row in edges}) == 92, "duplicate base edge")
    grouped = collections.defaultdict(list)
    for edge in edges:
        grouped[tuple(edge["source_signature"])].append(edge)
    require(len(grouped) == 40, len(grouped))
    old_keys = old_constructed_key_batches(13, 9, include_seeds=True)
    old_signatures = {tuple(row["descent_positions"]) for row in old_keys}
    require(len(old_signatures) == 9, len(old_signatures))
    source_keys = []
    for source_signature in sorted(grouped):
        incident = grouped[source_signature]
        words = sorted({edge["source_word"] for edge in incident})
        families = sorted({edge["family"] for edge in incident})
        require(len(families) == 1 and len(words) == len(incident),
                (source_signature, families, len(words), len(incident)))
        source_keys.append({
            "source_key_code": f"sk{len(source_keys):02d}",
            "descent_positions": list(source_signature),
            "family": families[0], "operations": sorted({edge["operation"] for edge in incident}),
            "rows": sorted({edge["row"] for edge in incident}),
            "incident_edge_codes": [edge["edge_code"] for edge in incident],
            "constructed_words": words, "constructed_word_count": len(words),
            "constructed_deficit": len(words) - 1,
            "is_constructed_collision_key": len(words) >= 2,
            "contains_nonordinary_edge": any(edge["target_loss"] >= 2 for edge in incident),
            "is_previous_output_or_seed_key": source_signature in old_signatures,
        })
    by_signature = {tuple(row["descent_positions"]): row["source_key_code"]
                    for row in source_keys}
    for edge in edges:
        edge["source_key_code"] = by_signature[tuple(edge["source_signature"])]
    for target in targets:
        incident = [edge for edge in edges if edge["target_id"] == target["target_id"]]
        target["base_total_indegree"] = len(incident)
        target["base_ordinary_indegree"] = sum(edge["target_loss"] == 1 for edge in incident)
        target["base_double_indegree"] = sum(edge["target_loss"] == 2 for edge in incident)
        target["base_triple_indegree"] = sum(edge["target_loss"] == 3 for edge in incident)
    require([row["base_total_indegree"] for row in targets[:6]] == [6] * 6, targets[:6])
    require([row["base_total_indegree"] for row in targets[6:12]] == [4] * 6, targets[6:12])
    require([row["base_total_indegree"] for row in targets[12:]] == [6, 6, 5, 4, 5, 6],
            targets[12:])
    new_keys = [row for row in source_keys if not row["is_previous_output_or_seed_key"]]
    heavy_keys = [row for row in source_keys if row["contains_nonordinary_edge"]]
    require((len(new_keys), sum(row["constructed_word_count"] for row in new_keys),
             sum(row["constructed_deficit"] for row in new_keys)) == (34, 74, 40), new_keys)
    require((len(heavy_keys), sum(row["constructed_word_count"] for row in heavy_keys),
             sum(row["constructed_deficit"] for row in heavy_keys)) == (15, 46, 31), heavy_keys)
    require(sum(row["is_constructed_collision_key"] for row in source_keys) == 29, source_keys)
    require(sum(row["constructed_word_count"] for row in source_keys) == 92, source_keys)
    require(sum(row["constructed_deficit"] for row in source_keys) == 52, source_keys)
    family_summaries = []
    for family in FAMILIES:
        these = [edge for edge in edges if edge["family"] == family]
        keys = [row for row in source_keys if row["family"] == family]
        family_summaries.append({
            "family": family, "incoming_edge_count": len(these),
            "source_key_count": len(keys),
            "source_word_count": len({edge["source_word"] for edge in these}),
            "ordinary_edge_count": sum(edge["target_loss"] == 1 for edge in these),
            "double_edge_count": sum(edge["target_loss"] == 2 for edge in these),
            "triple_edge_count": sum(edge["target_loss"] == 3 for edge in these),
        })
    require([(row["incoming_edge_count"], row["source_key_count"]) for row in family_summaries]
            == [(36, 18), (24, 7), (32, 15)], family_summaries)
    return {
        "order": 13, "source_area": 9, "target_area": 10,
        "targets": targets, "edges": edges, "source_keys": source_keys,
        "family_summaries": family_summaries,
        "incoming_edge_count": 92, "distinct_source_word_count": 92,
        "distinct_source_key_count": 40,
        "ordinary_edge_count": 50, "double_edge_count": 39, "triple_edge_count": 3,
        "cross_family_source_key_count": 0, "cross_family_source_word_count": 0,
        "previous_output_or_seed_key_count": 6,
        "new_source_key_count": 34, "new_source_constructed_word_count": 74,
        "new_source_collision_key_count": 23, "new_source_constructed_deficit": 40,
        "nonordinary_source_key_count": 15,
        "nonordinary_source_constructed_word_count_including_shared_ordinary_edges": 46,
        "all_source_collision_key_count": 29, "all_source_constructed_deficit": 52,
        "actual_global_fiber_claimed_here": False,
    }


def lift_word(n: int, base_word: str, padding_rows: tuple[int, ...]) -> str:
    residual.validate_padding(n, padding_rows)
    require(type(base_word) is str and len(base_word) == 26, base_word)
    word = "NE" * (n - 13) + base_word
    for row in padding_rows:
        position = 2 * row
        require(word[position:position + 4] == "NENE", (n, padding_rows, row))
        word = word[:position] + "NNEE" + word[position + 4:]
    require(len(word) == 2 * n, (n, padding_rows))
    return word


def lift_signature(
        n: int, base_signature: tuple[int, ...] | list[int],
        padding_rows: tuple[int, ...]) -> tuple[int, ...]:
    residual.validate_padding(n, padding_rows)
    k = n - 13
    result = {2 * row + 1 for row in range(k)} | {2 * k + int(x) for x in base_signature}
    for row in padding_rows:
        result.difference_update((2 * row + 1, 2 * row + 3))
        result.add(2 * row + 2)
    return tuple(sorted(result))


def source_padding_from_signature(n: int, positions: tuple[int, ...]) -> tuple[int, ...]:
    """The low even descents recover exactly the padding of a lifted core source key."""
    residual.validate_order(n)
    k = n - 13
    rows = tuple((position - 2) // 2 for position in positions
                 if position % 2 == 0 and position <= 2 * k - 2)
    require(all(2 * row + 2 in positions for row in rows), (n, positions, rows))
    return rows


def lifted_incoming_edges(n: int, padding_rows: tuple[int, ...]) -> list[dict]:
    residual.validate_padding(n, padding_rows)
    graph = base_incoming_graph()
    k = n - 13
    result = []
    for base_edge in graph["edges"]:
        source = lift_word(n, base_edge["source_word"], padding_rows)
        target = lift_word(n, base_edge["target_word"], padding_rows)
        source_signature = lift_signature(n, base_edge["source_signature"], padding_rows)
        target_signature = lift_signature(n, base_edge["target_signature"], padding_rows)
        result.append({
            "edge_code": base_edge["edge_code"], "origin": "core_reduction",
            "family": base_edge["family"], "target_id": base_edge["target_id"],
            "row": k + base_edge["row"], "operation": base_edge["operation"],
            "source_loss": base_edge["source_loss"], "target_loss": base_edge["target_loss"],
            "source_word": source, "target_word": target,
            "source_signature": list(source_signature),
            "target_signature": list(target_signature),
            "source_key_code": base_edge["source_key_code"],
        })
    for target in graph["targets"]:
        for row in padding_rows:
            reduced_padding = tuple(x for x in padding_rows if x != row)
            source = lift_word(n, target["word"], reduced_padding)
            target_word = lift_word(n, target["word"], padding_rows)
            source_signature = lift_signature(n, target["descent_positions"], reduced_padding)
            target_signature = lift_signature(n, target["descent_positions"], padding_rows)
            result.append({
                "edge_code": target["target_id"] + f":padding_row{row}",
                "origin": "padding_deletion", "family": target["family"],
                "target_id": target["target_id"], "row": row,
                "operation": OPERATION_NAMES[1], "source_loss": 0, "target_loss": 1,
                "source_word": source, "target_word": target_word,
                "source_signature": list(source_signature),
                "target_signature": list(target_signature),
                "source_key_code": "padding:" + target["family"] + ":" +
                                   ",".join(map(str, reduced_padding)),
            })
    m = len(padding_rows)
    require(len(result) == 92 + 18 * m, (n, padding_rows, len(result)))
    require(len({edge["source_word"] for edge in result}) == len(result),
            (n, padding_rows, "lifted source-word collision"))
    for edge in result:
        source_actual = base.path_record(edge["source_word"])
        target_actual = base.path_record(edge["target_word"])
        require(source_actual["area"] == 9 + m and target_actual["area"] == 10 + m,
                (n, padding_rows, edge, source_actual, target_actual))
        require(source_actual["descent_positions"] == edge["source_signature"] and
                target_actual["descent_positions"] == edge["target_signature"],
                (n, padding_rows, edge))
    return result


def incoming_replay(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_source_keys: bool = True) -> dict:
    edges = lifted_incoming_edges(n, padding_rows)
    m = len(padding_rows)
    if check_strict_inverse:
        constructed_by_target = collections.defaultdict(set)
        for edge in edges:
            constructed_by_target[edge["target_id"]].add(
                (edge["source_word"], edge["target_word"], edge["row"]))
        for target in base_incoming_graph()["targets"]:
            target_word = lift_word(n, target["word"], padding_rows)
            actual = set()
            for row in range(n):
                source = reduced_loss_word(n, target_word, row)
                if source is not None:
                    actual.add((source, target_word, row))
            require(actual == constructed_by_target[target["target_id"]],
                    (n, padding_rows, target["target_id"],
                     len(actual), len(constructed_by_target[target["target_id"]])))
    grouped = collections.defaultdict(list)
    for edge in edges:
        grouped[tuple(edge["source_signature"])].append(edge)
    require(len(grouped) == 40 + 3 * m, (n, padding_rows, len(grouped)))
    require(all(len({edge["family"] for edge in incident}) == 1
                for incident in grouped.values()), (n, padding_rows, "cross-family key"))
    source_keys = []
    for source_signature, incident in sorted(grouped.items()):
        origin = incident[0]["origin"]
        require(all(edge["origin"] == origin for edge in incident), (n, padding_rows))
        words = sorted({edge["source_word"] for edge in incident})
        source_keys.append({
            "descent_positions": list(source_signature), "family": incident[0]["family"],
            "origin": origin, "edge_count": len(incident), "source_word_count": len(words),
            "source_words_sha256": hashlib.sha256(canonical_bytes(words)).hexdigest(),
        })
    target_rows = []
    for target in base_incoming_graph()["targets"]:
        incident = [edge for edge in edges if edge["target_id"] == target["target_id"]]
        counts = [sum(edge["target_loss"] == loss for edge in incident) for loss in (1, 2, 3)]
        require(counts == [target["base_ordinary_indegree"] + m,
                           target["base_double_indegree"], target["base_triple_indegree"]],
                (n, padding_rows, target, counts))
        target_rows.append({
            "target_id": target["target_id"], "family": target["family"],
            "total_indegree": len(incident), "ordinary_indegree": counts[0],
            "double_indegree": counts[1], "triple_indegree": counts[2],
            "base_indegree_plus_padding_verified": len(incident) ==
                                                   target["base_total_indegree"] + m,
        })
    # Every padding-deletion key and word set is literally an old output key with F\{r}.
    padding_groups = [row for row in source_keys if row["origin"] == "padding_deletion"]
    require(len(padding_groups) == 3 * m, (n, padding_rows, len(padding_groups)))
    for family in FAMILIES:
        for row in padding_rows:
            reduced = tuple(x for x in padding_rows if x != row)
            expected_signature = lift_signature(
                n, base_incoming_graph()["targets"][[x["family"] for x in
                    base_incoming_graph()["targets"]].index(family)]["descent_positions"], reduced)
            matches = [edge for edge in edges if edge["origin"] == "padding_deletion" and
                       edge["family"] == family and edge["row"] == row]
            require(len(matches) == 6 and
                    all(tuple(edge["source_signature"]) == expected_signature for edge in matches),
                    (n, padding_rows, family, row))
    result = {
        "order": n, "padding_rows": list(padding_rows), "added_corner_count": m,
        "source_area": 9 + m, "target_area": 10 + m,
        "incoming_edge_count": len(edges), "distinct_source_word_count": len(edges),
        "distinct_source_key_count": len(grouped),
        "core_source_key_count": 40, "padding_deletion_source_key_count": 3 * m,
        "ordinary_edge_count": 50 + 18 * m, "double_edge_count": 39, "triple_edge_count": 3,
        "cross_family_source_key_count": 0, "cross_family_source_word_count": 0,
        "source_keys": source_keys if include_source_keys else [],
        "target_indegrees": target_rows,
        "padding_deletion_keys_and_words_are_previous_output_keys": True,
        "strict_inverse_and_exhaustiveness_checked": check_strict_inverse,
        "edge_ledger_sha256": hashlib.sha256(canonical_bytes(edges)).hexdigest(),
        "actual_global_fibers_enumerated": False,
    }
    return result


def confluence_replays() -> list[dict]:
    records = []
    for n in CONFLUENCE_REPLAY_ORDERS:
        for added in range(CONFLUENCE_REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in residual.confluence_padding_choices(n, added):
                records.append(incoming_replay(n, choice, True, True))
    require(len(records) == EXPECTED_CONFLUENCE_REPLAY_COUNT, len(records))
    return records


def minimal_area_replays() -> list[dict]:
    records = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 7
        padding = residual.canonical_padding_rows(area)
        record = incoming_replay(n, padding, True, True)
        require(residual.residual_bound(n, area) == 1 and
                len(residual.confluence_padding_choices(n, area - 10)) == 1,
                (n, area, padding))
        record["minimal_order_for_target_area"] = True
        records.append(record)
    return records


def high_order_replays() -> list[dict]:
    records = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            padding = residual.canonical_padding_rows(area)
            record = incoming_replay(n, padding, False, False)
            record["arithmetic_target_padding_keys"] = residual.residual_bound(n, area)
            record["strict_partition_inverse_replayed"] = False
            records.append(record)
    return records


def nonconsecutive_choices(candidate_count: int, added: int) -> list[tuple[int, ...]]:
    if added < 0:
        return []
    return [choice for choice in itertools.combinations(range(max(0, candidate_count)), added)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def components_signature(n: int, zero: set[int], even: set[int]) -> tuple[int, ...]:
    return tuple(base.signature_from_components(n, zero, even))


def padding_even(padding: tuple[int, ...]) -> set[int]:
    return {2 * row + 2 for row in padding}


def two_heavy_seed_components(
        n: int, padding: tuple[int, ...], near: bool) -> tuple[set[int], set[int]]:
    k = n - 13
    zero = (set(padding) | {row + 1 for row in padding} |
            {k + 4, k + 5, k + 7, k + 8, k + 10, k + 11})
    if near:
        zero.add(k + 2)
    return zero, padding_even(padding) | {2 * k + 10, 2 * k + 16, 2 * k + 22}


def old_constructed_key_batches(n: int, area: int, include_seeds: bool) -> list[dict]:
    """All old output keys, optionally with the six old sextuple seed types."""
    require(type(n) is int and n >= 13 and type(area) is int and area >= 9, (n, area))
    records = []
    def add(code: str, padding: tuple[int, ...], zero: set[int], even: set[int]) -> None:
        records.append({"family_code": code, "padding_rows": list(padding),
                        "descent_positions": list(components_signature(n, zero, even))})
    for padding in nonconsecutive_choices(n - 6, area - 4):
        add("binary", padding,
            set(padding) | {row + 1 for row in padding} | {n - 5, n - 4, n - 2},
            padding_even(padding) | {2 * n - 8})
    for padding in nonconsecutive_choices(n - 10, area - 6):
        add("ternary", padding,
            set(padding) | {row + 1 for row in padding} |
            {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2},
            padding_even(padding) | {2 * n - 16, 2 * n - 10, 2 * n - 4})
    for padding in nonconsecutive_choices(n - 11, area - 8):
        k = n - 10
        add("quadruple_output", padding,
            set(padding) | {row + 1 for row in padding} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8},
            padding_even(padding) | {2 * k + 2, 2 * k + 12})
    for padding in nonconsecutive_choices(n - 12, area - 9):
        k = n - 11
        add("quintuple_output", padding,
            set(padding) | {row + 1 for row in padding} |
            {k, k + 1, k + 3, k + 5, k + 6, k + 8, k + 9},
            padding_even(padding) | {2 * k + 2, 2 * k + 12, 2 * k + 18})
    if area >= 10:
        for padding in residual.confluence_padding_choices(n, area - 10):
            k = n - 13
            add("two_heavy_output", padding,
                set(padding) | {row + 1 for row in padding} |
                {k + 1, k + 2, k + 4, k + 5, k + 7, k + 8, k + 10, k + 11},
                padding_even(padding) | {2 * k + 4, 2 * k + 10, 2 * k + 16, 2 * k + 22})
            for family in residual.RESIDUAL_FAMILIES:
                zero, even = residual.expected_components(family, n, padding, "merged")
                add(family + "_output", padding, zero, even)
    if include_seeds:
        for padding in residual.confluence_padding_choices(n, area - 9):
            for near, code in ((True, "two_heavy_near_seed"),
                               (False, "two_heavy_far_seed")):
                zero, even = two_heavy_seed_components(n, padding, near)
                add(code, padding, zero, even)
            for family in residual.RESIDUAL_FAMILIES:
                for group in ("near", "far"):
                    zero, even = residual.expected_components(
                        family, n, padding, group + "_seed")
                    add(f"{family}_{group}_seed", padding, zero, even)
    return records


def old_family_invariants() -> list[dict]:
    """Symbolic necessary invariants; O+k-2m odd descents, C+m even descents."""
    rows = [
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
    ]
    return [{"family_code": code, "odd_constant_O": odd, "even_constant_C": even,
             "high_tail_above_14": list(high),
             "medium_tail_above_2": list(medium) if medium is not None else None,
             "maximum_padding_even_offset": maximum}
            for code, odd, even, high, medium, maximum in rows]


def signature_invariants(n: int, area: int, positions: tuple[int, ...]) -> dict:
    k = n - 13
    m = area - 9
    odd = sum(position % 2 for position in positions)
    even = [position for position in positions if position % 2 == 0]
    return {
        "odd_constant_O": odd - k + 2 * m,
        "even_constant_C": len(even) - m,
        "high_tail_above_14": [position - 2 * k for position in even
                               if position > 2 * k + 14],
        "medium_tail_above_2": [position - 2 * k for position in even
                                if position > 2 * k + 2],
    }


def source_base_invariants(positions: tuple[int, ...]) -> dict:
    odd = sum(position % 2 for position in positions)
    even = [position for position in positions if position % 2 == 0]
    return {"odd_constant_O": odd, "even_constant_C": len(even),
            "high_tail_above_14": [position for position in even if position > 14],
            "medium_tail_above_2": [position for position in even if position > 2]}


def symbolic_separation_certificate(source_keys: list[dict], old_families: list[dict]) -> list[dict]:
    """Finite table proof valid for every n and padding, not a replay substitute."""
    grouped = collections.defaultdict(list)
    for old in old_families:
        triple = (old["odd_constant_O"], old["even_constant_C"],
                  tuple(old["high_tail_above_14"]))
        grouped[triple].append(old)
    certificates = []
    for source in source_keys:
        invariant = source_base_invariants(tuple(source["descent_positions"]))
        triple = (invariant["odd_constant_O"], invariant["even_constant_C"],
                  tuple(invariant["high_tail_above_14"]))
        candidates = grouped.get(triple, [])
        # All old padding even positions are at most 2k+14, so H_14 is necessary.
        # If a candidate survives, its padding is at most 2k+2 and H_2 is necessary too.
        require(all(old["maximum_padding_even_offset"] <= 2 for old in candidates),
                (source["source_key_code"], candidates))
        survivors = [old["family_code"] for old in candidates
                     if old["medium_tail_above_2"] == invariant["medium_tail_above_2"]]
        require(not survivors, (source["source_key_code"], invariant, survivors))
        certificates.append({
            "source_key_code": source["source_key_code"], **invariant,
            "initial_old_candidates_after_O_C_H14": [old["family_code"] for old in candidates],
            "all_initial_candidates_eliminated_by_H2": bool(candidates),
            "separated_from_old_family_codes": [old["family_code"] for old in candidates],
        })
    return certificates


def old_key_separation_replays() -> list[dict]:
    graph = base_incoming_graph()
    old_families = old_family_invariants()
    old_by_code = {row["family_code"]: row for row in old_families}
    records = []
    for n in CONFLUENCE_REPLAY_ORDERS:
        for added in range(CONFLUENCE_REPLAY_MAX_ADDED_CORNERS + 1):
            for padding in residual.confluence_padding_choices(n, added):
                area = 9 + added
                source_signatures = {lift_signature(n, row["descent_positions"], padding)
                                     for row in graph["source_keys"]}
                require(len(source_signatures) == 40, (n, padding, len(source_signatures)))
                require({source_padding_from_signature(n, sig) for sig in source_signatures}
                        == {padding}, (n, padding))
                old_batches = old_constructed_key_batches(n, area, include_seeds=True)
                for batch in old_batches:
                    actual = signature_invariants(n, area, tuple(batch["descent_positions"]))
                    expected = old_by_code[batch["family_code"]]
                    for field in ("odd_constant_O", "even_constant_C", "high_tail_above_14"):
                        require(actual[field] == expected[field],
                                (n, area, padding, batch, field, actual, expected))
                output_signatures = {tuple(row["descent_positions"]) for row in old_batches
                                     if row["family_code"].endswith("_output") or
                                     row["family_code"] in ("binary", "ternary")}
                all_old_signatures = {tuple(row["descent_positions"]) for row in old_batches}
                novel_signatures = {
                    lift_signature(n, row["descent_positions"], padding)
                    for row in graph["source_keys"] if not row["is_previous_output_or_seed_key"]}
                require(len(novel_signatures) == 34 and
                        source_signatures.isdisjoint(output_signatures) and
                        novel_signatures.isdisjoint(all_old_signatures),
                        (n, padding, len(source_signatures & output_signatures),
                         len(novel_signatures & all_old_signatures)))
                output_batch_count = sum(not row["family_code"].endswith("_seed")
                                         for row in old_batches)
                require(len(output_signatures) == output_batch_count,
                        (n, area, "old output internal collision"))
                records.append({
                    "order": n, "source_area": area, "padding_rows": list(padding),
                    "source_key_count": 40, "novel_source_key_count": 34,
                    "old_output_batch_count": output_batch_count,
                    "old_output_distinct_key_count": len(output_signatures),
                    "old_output_and_seed_batch_count": len(old_batches),
                    "old_output_and_seed_distinct_key_count": len(all_old_signatures),
                    "all_40_disjoint_from_old_outputs": True,
                    "all_34_novel_keys_disjoint_from_all_old_outputs_and_seeds": True,
                    "source_padding_recovered_from_low_even_descents": True,
                    "old_symbolic_invariants_replayed": True,
                    "source_key_union_sha256": hashlib.sha256(canonical_bytes(
                        sorted(map(list, source_signatures)))).hexdigest(),
                })
    require(len(records) == EXPECTED_CONFLUENCE_REPLAY_COUNT, len(records))
    return records


def v_bound(n: int, area: int) -> int:
    """The three-sextuple output bound, extended by zero below area ten."""
    if area < 10:
        return 0
    return residual.residual_bound(n, area)


def source_bound(n: int, area: int) -> int:
    """w_a(n)=v_{a+1}(n), the number of core-source padding cells at area a>=9."""
    base.validate_order(n, 1)
    require(type(area) is int and area >= 9, (n, area))
    if n < 2 * area - 5:
        return 0
    return math.comb(n - area - 4, area - 9)


def old_output_bounds(n: int, area: int) -> dict[str, int]:
    base.validate_order(n, 1)
    require(type(area) is int and area >= 9, (n, area))
    def term(base_area: int, minimum_order: int, top: int) -> int:
        if area < base_area or n < minimum_order:
            return 0
        return math.comb(top, area - base_area)
    return {
        "b": term(4, 2 * area - 3, n - area - 1),
        "t": term(6, 2 * area - 3, n - area - 3),
        "q": term(8, 2 * area - 6, n - area - 2),
        "u": term(9, 2 * area - 7, n - area - 2),
        "v": v_bound(n, area),
        "w": source_bound(n, area),
    }


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    old_collision = b + t + q + u + 3 * v
    old_deficit = b + 2 * t + 3 * q + 4 * u + 15 * v
    return {
        "order": n, "area": area, **bounds,
        "old_collision_key_lower_bound": old_collision,
        "new_core_source_collision_key_increment": 29 * w,
        "improved_collision_key_lower_bound": old_collision + 29 * w,
        "old_cardinality_weighted_deficit_lower_bound": old_deficit,
        "new_core_source_deficit_increment": 52 * w,
        "improved_cardinality_weighted_deficit_lower_bound": old_deficit + 52 * w,
        "core_source_constructed_key_count": 40 * w,
        "core_source_constructed_singleton_key_count": 11 * w,
        "core_source_constructed_path_count": 92 * w,
        "novel_34_source_key_count": 34 * w,
        "novel_34_source_collision_key_count": 23 * w,
        "novel_34_source_constructed_path_count": 74 * w,
        "novel_34_source_deficit": 40 * w,
        "padding_deletion_increment": 0,
        "padding_deletion_reason": "exactly the already counted old three sextuple output keys and words",
    }


def lower_bound_replays() -> list[dict]:
    records = []
    for n in CONFLUENCE_REPLAY_ORDERS:
        for added in range(CONFLUENCE_REPLAY_MAX_ADDED_CORNERS + 1):
            choices = residual.confluence_padding_choices(n, added)
            area = 9 + added
            record = improved_lower_bound(n, area)
            require(record["w"] == len(choices) == residual.residual_bound(n, area + 1),
                    (n, area, record, len(choices)))
            record["padding_cells_in_replay_section"] = len(choices)
            records.append(record)
    for n, areas in HIGH_ORDER_CASES:
        for target_area in areas:
            record = improved_lower_bound(n, target_area - 1)
            record["padding_cells_in_replay_section"] = residual.residual_bound(n, target_area)
            require(record["w"] == record["padding_cells_in_replay_section"],
                    (n, target_area, record))
            records.append(record)
    return records


def exact_order_thirteen_source_census() -> dict:
    graph = base_incoming_graph()
    source_keys = graph["source_keys"]
    source_by_signature = {tuple(row["descent_positions"]): row for row in source_keys}
    target_by_signature = {}
    for target in graph["targets"]:
        target_by_signature.setdefault(tuple(target["descent_positions"]), target["family"])
    require(len(target_by_signature) == 3, target_by_signature)
    actual_source_words = collections.defaultdict(list)
    actual_target_words = collections.defaultdict(list)
    area_nine_counts = collections.Counter()
    area_ten_counts = collections.Counter()
    words = research.enumerate_paths(13)
    require(len(words) == EXPECTED_ORDER_THIRTEEN_PATH_COUNT, len(words))
    for word in words:
        area = research.area(word)
        if area not in (9, 10):
            continue
        sig = signature(word)
        if area == 9:
            area_nine_counts[sig] += 1
            if sig in source_by_signature:
                actual_source_words[sig].append(word)
        else:
            area_ten_counts[sig] += 1
            if sig in target_by_signature:
                actual_target_words[sig].append(word)
    histogram_nine = tuple(sorted(collections.Counter(area_nine_counts.values()).items()))
    histogram_ten = tuple(sorted(collections.Counter(area_ten_counts.values()).items()))
    require((sum(area_nine_counts.values()), len(area_nine_counts), histogram_nine) ==
            (EXPECTED_AREA_NINE_PATH_COUNT, EXPECTED_AREA_NINE_KEY_COUNT,
             EXPECTED_AREA_NINE_HISTOGRAM),
            (sum(area_nine_counts.values()), len(area_nine_counts), histogram_nine))
    require((sum(area_ten_counts.values()), len(area_ten_counts), histogram_ten) ==
            (EXPECTED_AREA_TEN_PATH_COUNT, EXPECTED_AREA_TEN_KEY_COUNT,
             EXPECTED_AREA_TEN_HISTOGRAM),
            (sum(area_ten_counts.values()), len(area_ten_counts), histogram_ten))
    for sig, family in target_by_signature.items():
        constructed = sorted(target["word"] for target in graph["targets"]
                             if tuple(target["descent_positions"]) == sig)
        require(sorted(actual_target_words[sig]) == constructed and len(constructed) == 6,
                (sig, family, actual_target_words[sig], constructed))

    source_fibers = []
    source_path_records = []
    forward_edges = []
    for key in source_keys:
        sig = tuple(key["descent_positions"])
        actual_words = sorted(actual_source_words[sig])
        constructed_words = sorted(key["constructed_words"])
        extras = sorted(set(actual_words) - set(constructed_words))
        missing = sorted(set(constructed_words) - set(actual_words))
        require(not missing, (key["source_key_code"], missing))
        outdegrees = []
        for source in actual_words:
            _, losses = strict_losses(13, source)
            blocked_rows = []
            legal_count_before = len(forward_edges)
            for row in range(13):
                target, reason = augmented_loss_word(13, source, row)
                if target is None:
                    blocked_rows.append({"row": row, "reason": reason})
                    continue
                target_signature = signature(target)
                target_family = target_by_signature.get(target_signature)
                forward_edges.append({
                    "source_key_code": key["source_key_code"], "source_word": source,
                    "is_extra_actual_source_word": source in extras,
                    "row": row, "operation": OPERATION_NAMES[losses[row] + 1],
                    "source_loss": losses[row], "target_loss": losses[row] + 1,
                    "target_word": target, "target_signature": list(target_signature),
                    "target_family": target_family,
                    "target_global_fiber_size": area_ten_counts[target_signature],
                })
            legal_count = len(forward_edges) - legal_count_before
            outdegrees.append(legal_count)
            source_path_records.append({
                "source_key_code": key["source_key_code"], "word": source,
                "is_extra_actual_source_word": source in extras,
                "legal_single_row_outdegree": legal_count,
                "blocked_rows": blocked_rows,
            })
        require(len(set(outdegrees)) == 1, (key["source_key_code"], outdegrees))
        incident_reverse = [edge for edge in graph["edges"]
                            if edge["source_key_code"] == key["source_key_code"]]
        source_fibers.append({
            "source_key_code": key["source_key_code"], "family": key["family"],
            "descent_positions": list(sig), "operations": key["operations"],
            "is_previous_output_or_seed_key": key["is_previous_output_or_seed_key"],
            "contains_nonordinary_edge": key["contains_nonordinary_edge"],
            "constructed_words": constructed_words,
            "constructed_word_count": len(constructed_words),
            "actual_global_fiber_size": len(actual_words), "actual_words": actual_words,
            "extra_actual_words": extras, "missing_constructed_words": missing,
            "constructed_family_saturated_here": not extras,
            "fiber_uniform_legal_outdegree": outdegrees[0],
            "all_forward_edge_count": sum(
                edge["source_key_code"] == key["source_key_code"] for edge in forward_edges),
            "exact_for_order_thirteen_only": True,
        })
    reverse_set = {(edge["source_word"], edge["target_word"], edge["row"])
                   for edge in graph["edges"]}
    forward_target_set = {(edge["source_word"], edge["target_word"], edge["row"])
                          for edge in forward_edges if edge["target_family"] is not None}
    require(forward_target_set == reverse_set,
            (len(forward_target_set), len(reverse_set),
             forward_target_set ^ reverse_set))
    require(len(forward_edges) == 837 and len(source_path_records) == 94,
            (len(forward_edges), len(source_path_records)))
    extra_words = [row for row in source_path_records if row["is_extra_actual_source_word"]]
    extra_edges = [edge for edge in forward_edges if edge["is_extra_actual_source_word"]]
    require(len(extra_words) == 2 and len(extra_edges) == 16 and
            all(edge["target_family"] is None for edge in extra_edges),
            (extra_words, len(extra_edges)))
    special = [row for row in source_fibers if row["extra_actual_words"]]
    require(len(special) == 1 and special[0]["constructed_word_count"] == 2 and
            special[0]["actual_global_fiber_size"] == 4 and
            special[0]["descent_positions"] == [1, 3, 6, 9, 12, 15, 19, 23], special)
    require(sum(row["constructed_family_saturated_here"] for row in source_fibers) == 39,
            source_fibers)
    heavy = [row for row in source_fibers if row["contains_nonordinary_edge"]]
    require(len(heavy) == 15 and all(row["constructed_family_saturated_here"] for row in heavy),
            heavy)
    other_edges = [edge for edge in forward_edges if edge["target_family"] is None]
    other_target_sizes = {tuple(edge["target_signature"]): edge["target_global_fiber_size"]
                          for edge in other_edges}
    blocked_histogram = collections.Counter(
        blocked["reason"] for row in source_path_records for blocked in row["blocked_rows"])
    return {
        "order": 13, "complete_path_enumeration_performed": True,
        "all_shifted_ballot_paths_at_order": len(words), "areas_fully_counted": [9, 10],
        "area_nine_path_count": sum(area_nine_counts.values()),
        "area_nine_different_key_count": len(area_nine_counts),
        "area_nine_key_deficit": sum(area_nine_counts.values()) - len(area_nine_counts),
        "area_nine_fiber_size_histogram": [
            {"fiber_size": size, "key_count": count} for size, count in histogram_nine],
        "area_nine_maximum_actual_fiber_size": max(area_nine_counts.values()),
        "area_ten_path_count": sum(area_ten_counts.values()),
        "area_ten_different_key_count": len(area_ten_counts),
        "area_ten_fiber_size_histogram": [
            {"fiber_size": size, "key_count": count} for size, count in histogram_ten],
        "area_ten_maximum_actual_fiber_size": max(area_ten_counts.values()),
        "source_fibers": source_fibers, "source_path_records": source_path_records,
        "forward_edges": forward_edges,
        "reverse_edges_equal_source_side_forward_edges_into_three_targets": True,
        "reverse_target_edge_count": len(reverse_set), "all_forward_edge_count": len(forward_edges),
        "forward_into_three_target_count": len(forward_target_set),
        "forward_into_other_key_count": len(other_edges),
        "actual_source_word_count": len(source_path_records),
        "selected_constructed_source_word_count": 92, "extra_actual_source_word_count": 2,
        "extra_actual_source_forward_edge_count": len(extra_edges),
        "extra_actual_source_edges_into_three_target_count": 0,
        "saturated_source_key_count": 39, "anti_saturated_source_key_count": 1,
        "anti_saturated_source_key": special[0],
        "all_15_nonordinary_source_keys_saturated_here": True,
        "other_target_key_count": len(other_target_sizes),
        "other_target_word_count": len({edge["target_word"] for edge in other_edges}),
        "other_target_key_count_by_global_fiber_size": {
            str(key): value for key, value in sorted(collections.Counter(
                other_target_sizes.values()).items())},
        "other_target_edge_count_by_global_fiber_size": {
            str(key): value for key, value in sorted(collections.Counter(
                edge["target_global_fiber_size"] for edge in other_edges).items())},
        "source_outdegree_histogram": {
            str(key): value for key, value in sorted(collections.Counter(
                row["legal_single_row_outdegree"] for row in source_path_records).items())},
        "blocked_row_reason_histogram": dict(sorted(blocked_histogram.items())),
        "fiber_uniform_outdegree_is_finite_observation_only": True,
        "area_nine_complete_classification_claimed_for_arbitrary_order": False,
        "general_source_fiber_saturation_claimed": False,
        "general_source_outdegree_formula_claimed": False,
    }


def arbitrary_order_theorem() -> dict:
    graph = base_incoming_graph()
    old_families = old_family_invariants()
    old_outputs = [row for row in old_families if not row["family_code"].endswith("_seed")]
    novel = [row for row in graph["source_keys"] if not row["is_previous_output_or_seed_key"]]
    all40_certificate = symbolic_separation_certificate(graph["source_keys"], old_outputs)
    novel34_certificate = symbolic_separation_certificate(novel, old_families)
    return {
        "single_row_strict_loss_decoding": (
            "For a target strict partition p with losses delta_n-p, deleting one unit "
            "of loss means p->p+e_r and is legal exactly when the result is positive, "
            "strict and fitted. Forward augmentation means p->p-e_r. This local rule "
            "covers ordinary 0->1, double 1->2 and triple 2->3 without imposing the "
            "two-heavy decoration formula on loss-three rows"
        ),
        "base_complete_incoming_graph": (
            "At order thirteen the eighteen target members have 92 legal incoming "
            "edges, 92 different source words and 40 source keys. Operation counts "
            "are 50 ordinary, 39 double and 3 triple. Family edge/key counts are "
            "36/18, 24/7 and 32/15; no source word or signature crosses target families"
        ),
        "indegree_lifting": (
            "For n>=13 and a nonconsecutive padding F of size m, every base core edge "
            "lifts by k=n-13 NE-suspensions and the same F. Each padding row adds one "
            "ordinary incoming edge for every one of the eighteen targets. Hence the "
            "two-heavy, three-heavy and terminal members have respective total "
            "indegrees 6+m, 4+m and [6,6,5,4,5,6]+m. These are exact indegrees of the "
            "constructed target words, not claims about unknown actual target fibers"
        ),
        "source_key_lifting": (
            "A lifted cell has 92+18m different source words and 40+3m source keys. "
            "Low even descents {2r+2} at most 2k-2 recover F for core-reduction "
            "sources. Padding deletion instead leaves F minus one row. Consequently "
            "core keys remain 40, while each family and deleted row gives one further "
            "key; no cross-family source key appears"
        ),
        "padding_deletion_is_not_new": (
            "Deleting padding row r from a target gives exactly the six old output "
            "words and the old output signature of the same family with padding "
            "F minus row r. Across different F these sources must be globally deduplicated, "
            "and only extendable smaller paddings occur. They add zero to the global "
            "key and deficit lower bounds"
        ),
        "core_source_separation": (
            "For source area a=9+m put k=n-13. For every signature define O as odd "
            "descent count minus k plus 2m, C as even descent count minus m, H14 as "
            "even positions above 2k+14 shifted down by 2k, and H2 similarly above "
            "2k+2. Old padding cannot alter H14. The saved finite table first compares "
            "(O,C,H14); every surviving old candidate has padding at most 2k+2 and is "
            "then eliminated by H2. Thus all 40 core keys are disjoint from all old "
            "output keys, and the 34 keys not already equal to old seeds are disjoint "
            "from every old output and seed key. The proof is symbolic in n,m,F,G"
        ),
        "core_source_global_counting": (
            "Different F give different core source signatures. The 40 keys contain "
            "11 constructed singleton keys, so only 29 are proved collision keys. "
            "Their 92 constructed words give sum(size-1)=52. The 34 genuinely new "
            "keys contain 23 collision keys, 74 constructed words and deficit 40; "
            "the remaining six are old seed keys now included in the same source packet"
        ),
        "improved_lower_bounds": (
            "For a>=9 write w_a(n)=v_{a+1}(n)=binomial(n-a-4,a-9) when n>=2a-5 "
            "and zero otherwise. Then c_a(n)>=b_a+t_a+q_a+u_a+3v_a+29w_a and "
            "P_a(n)-K_a(n)>=b_a+2t_a+3q_a+4u_a+15v_a+52w_a. There is no additional "
            "padding-deletion term, because those keys were already counted by 3v_a"
        ),
        "finite_actual_source_census": (
            "All 10400600 order-thirteen paths are enumerated. Area nine has 17025 "
            "paths, 14669 keys, deficit 2356 and histogram 1:12621,2:1784,3:226, "
            "4:32,5:6. The 40 source keys have 94 actual words: 39 constructed source "
            "sets saturate, while one ordinary terminal-compression source key has "
            "four actual words rather than the selected two"
        ),
        "complete_actual_forward_shadow_at_base": (
            "The 94 actual source words have 837 legal single-row forward edges. "
            "Exactly 92 are the reverse-computed edges into the three sextuple "
            "targets, and the two sets of triples (source,target,row) coincide. "
            "The other 745 edges reach 421 other keys. The two extra actual source "
            "words contribute sixteen edges, all to other keys"
        ),
        "finite_outdegree_observation": (
            "Within each of the 40 base source fibers the legal outdegree is constant; "
            "the global source-word histogram is 7:2,8:20,9:57,10:15. This is only "
            "an order-thirteen observation and is not promoted to a general theorem"
        ),
        "all_40_symbolic_separation_certificates": all40_certificate,
        "novel_34_symbolic_separation_certificates": novel34_certificate,
        "old_family_symbolic_invariants": old_families,
        "general_actual_source_saturation_claimed": False,
        "general_actual_target_saturation_claimed": False,
        "general_seven_or_larger_actual_fibers_excluded": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 203, "section": 209, "date": "2026-12-08",
        "title": "Complete sextuple incoming graphs and core-source transport",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "strict-loss single-row inverse and forward maps, 92 core-reduction "
            "edges, padding-deletion edges, low-even padding recovery, symbolic "
            "odd/even-tail separation, and a complete area-nine actual source census"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "packaging_deferred_until_after_round_205": True,
    }


def build_analysis() -> dict:
    graph = base_incoming_graph()
    replays = confluence_replays()
    minimal = minimal_area_replays()
    high = high_order_replays()
    separation = old_key_separation_replays()
    bounds = lower_bound_replays()
    census = exact_order_thirteen_source_census()
    return {
        "metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
        "order_thirteen_base_incoming_graph": graph,
        "lifted_incoming_replays": replays,
        "minimal_order_target_area_replays": minimal,
        "high_order_selected_replays": high,
        "old_key_symbolic_and_replay_separation": separation,
        "improved_lower_bound_replays": bounds,
        "order_thirteen_exact_source_census": census,
        "summary": {
            "base_target_member_count": 18, "base_incoming_edge_count": 92,
            "base_source_word_count": 92, "base_source_key_count": 40,
            "base_new_source_key_count": 34, "base_nonordinary_source_key_count": 15,
            "base_core_source_collision_key_count": 29, "base_core_source_deficit": 52,
            "lifted_replay_count": len(replays),
            "minimal_order_replay_count": len(minimal), "high_order_replay_count": len(high),
            "saved_incoming_cells_including_separate_sections":
                len(replays) + len(minimal) + len(high),
            "strict_inverse_exhaustive_replay_count": len(replays) + len(minimal),
            "old_key_separation_replay_count": len(separation),
            "old_output_batches_checked": sum(row["old_output_batch_count"] for row in separation),
            "old_output_and_seed_batches_checked":
                sum(row["old_output_and_seed_batch_count"] for row in separation),
            "lower_bound_replay_count": len(bounds),
            "arbitrary_order_core_source_collision_increment_coefficient": 29,
            "arbitrary_order_core_source_deficit_increment_coefficient": 52,
            "padding_deletion_global_lower_bound_increment": 0,
            "complete_census_path_count": EXPECTED_ORDER_THIRTEEN_PATH_COUNT,
            "area_nine_path_count": EXPECTED_AREA_NINE_PATH_COUNT,
            "area_nine_key_count": EXPECTED_AREA_NINE_KEY_COUNT,
            "area_nine_maximum_actual_fiber_size": 5,
            "actual_source_word_count": census["actual_source_word_count"],
            "extra_actual_source_word_count": 2,
            "all_forward_edge_count": census["all_forward_edge_count"],
            "forward_into_three_target_count": 92,
            "forward_into_other_key_count": 745,
            "saturated_source_key_count": 39, "anti_saturated_source_key_count": 1,
            "all_15_nonordinary_source_keys_saturated_at_order_thirteen": True,
            "general_source_fiber_saturation_claimed": False,
            "general_target_fiber_saturation_claimed": False,
            "general_source_outdegree_formula_claimed": False,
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
