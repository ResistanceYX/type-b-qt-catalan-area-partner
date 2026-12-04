#!/usr/bin/env python3
"""Round 120: deep area-lattice decoding and the oldest-first rank law.

The oldest-first full assignment is consumption of a fixed global rank order.
A base of rank rho belongs to the unique layer k with
C(k-1,2)<rho<=C(k,2).  On every deep area-four target, the four path-area
cells recover the unique nonrecursive base coordinates without reading saved
targets.  Together with the diagonal and shallow-pair readings, this gives a
path-by-path realization of the complete conditional stable three-fan.

A fixed-base deep lift increases h=r+1 by one, but preserves the base, rank,
and layer; the conditional exponent increases by 2n-1.  The main construction
reads no saved targets and uses no solver.  An explicit separate audit compares
the naive extension over all nonrecursive paths with saved targets.  It finds a
fourth-order counterexample in the out-of-range shallow-pair extrapolation, not
in the oldest-first deep assignment.  No actual target statistic is identified.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_deep_birth_barrier as adb
from typeb.rowmotion import area_four_full_assignment_backlog as afab
from typeb.rowmotion import area_four_local_row_geometry as alg
from typeb.rowmotion import area_four_recursive_lift as afl
from typeb.rowmotion import area_four_residual_origin as aro
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import area_three_deficit_capacity as adc
from typeb.rowmotion import global_strict_partition as gsp

Partition = tuple[int, ...]
Cell = tuple[int, int]
Base = afab.Base
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四深层秩解码.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
MAX_LAYER = 60
DIRECT_MAX_ORDER = 12
FORMULA_MAX_ORDER = 100


class VerificationError(ValueError):
    """A rank, area-cell, stable-fan, lift, audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def candidate_exponent(n: int, k: int) -> int:
    validate_order(n)
    require(type(k) is int and k >= 1, (n, k))
    return alg.joint_exponent(n, k)


def layer_from_rank(rho: int) -> int:
    """Exact integer inverse of C(k-1,2)<rho<=C(k,2)."""
    require(type(rho) is int and rho >= 1, rho)
    root = math.isqrt(8 * rho + 1)
    root += root * root < 8 * rho + 1
    k = 1 + root // 2
    require(math.comb(k - 1, 2) < rho <= math.comb(k, 2), (rho, k))
    return k


def pair_offset(order: int, i: int, j: int) -> int:
    """Zero-based position after J_(order+1) inside the newborn pair cohort."""
    afab.pair(order, i, j)
    q = (i - 2) * order + j - i - i * (i - 1) // 2
    direct = sum(order - a for a in range(2, i)) + (j - i - 1)
    require(q == direct and 0 <= q < math.comb(order - 1, 2), (order, i, j, q))
    return q


def base_rank(base: Base) -> int:
    """Position in concat_m [J_(m+1), P_(m;i,j) in lexicographic (i,j)]."""
    kind, order, i, j = base
    if kind == "j1":
        afab.j1(order)
        rho = order - 1 + math.comb(order - 2, 3)
    else:
        require(kind == "pair" and i is not None and j is not None, base)
        afab.pair(order, i, j)
        rho = order + 1 + math.comb(order - 1, 3) + pair_offset(order, i, j)
    require(rho >= 1, (base, rho))
    return rho


def base_from_descriptor(descriptor: dict) -> Base:
    kind = descriptor["kind"]
    if kind == "j1":
        return afab.j1(descriptor["birth_order"])
    require(kind == "pair", descriptor)
    return afab.pair(descriptor["birth_order"], descriptor["pair_i"],
                     descriptor["pair_j"])


def cells_from_coordinates(n: int, descriptor: dict) -> frozenset[Cell]:
    """Closed area ideals for the four nonrecursive coordinate types."""
    validate_order(n)
    kind = descriptor["kind"]
    if kind == "diagonal":
        r = descriptor["r"]
        require(type(r) is int and 3 <= r <= n, (n, descriptor))
        return frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)})
    h = descriptor["height_h"]
    require(type(h) is int and h >= 1 and descriptor["birth_order"] == n - h,
            (n, descriptor))
    if kind == "shallow_pair":
        i, j = descriptor["pair_i"], descriptor["pair_j"]
        require(h == 1 and n >= 4 and type(i) is int and type(j) is int and
                2 <= i < j <= n - 1, (n, descriptor))
        return frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)})
    if kind == "j1":
        require(descriptor["birth_order"] >= 2 and h >= 1, (n, descriptor))
        return frozenset({(0, 1), (h, h + 1), (h, h + 2), (h + 1, h + 2)})
    require(kind == "pair", (n, descriptor))
    b, i, j = descriptor["birth_order"], descriptor["pair_i"], descriptor["pair_j"]
    require(h >= 2 and b >= 3 and type(i) is int and type(j) is int and
            2 <= i < j <= b, (n, descriptor))
    return frozenset({(0, 1), (h, h + 1),
                      (h + i - 1, h + i), (h + j - 1, h + j)})


def descriptor_losses(n: int, descriptor: dict) -> list[int]:
    """Padded staircase losses, including the r full-row recursive prepends."""
    validate_order(n)
    kind = descriptor["kind"]
    if kind == "diagonal":
        return alg.diagonal_losses(n, descriptor["r"])
    h = descriptor["height_h"]
    b = descriptor["birth_order"]
    require(b == n - h, (n, descriptor))
    if kind == "shallow_pair":
        return alg.pair_losses(n, descriptor["pair_i"], descriptor["pair_j"])
    lifts = h - 1
    require(type(lifts) is int and lifts >= 0, (n, descriptor))
    if kind == "j1":
        require(b >= 2, (n, descriptor))
        base_losses = [2, 1] + [0] * (b - 2)
    else:
        require(kind == "pair" and b >= 3 and lifts >= 1, (n, descriptor))
        i, j = descriptor["pair_i"], descriptor["pair_j"]
        afab.pair(b, i, j)
        base_losses = [0] * b
        base_losses[0] = base_losses[i - 1] = base_losses[j - 1] = 1
    losses = [1] + [0] * lifts + base_losses
    require(len(losses) == n and sum(losses) == 4, (n, descriptor, losses))
    return losses


def validate_descriptor(n: int, descriptor: dict) -> tuple[Partition, frozenset[Cell]]:
    """Cross-check the closed cells, losses, target, and older base constructors."""
    losses = descriptor_losses(n, descriptor)
    target = alg.target_from_losses(n, losses)
    cells = alg.area_cells_from_losses(n, losses)
    expected = cells_from_coordinates(n, descriptor)
    require(cells == expected and len(cells) == 4 and sum(target) == n * n - 4,
            (n, descriptor, cells, expected, target))
    kind = descriptor["kind"]
    if kind == "diagonal":
        older = asf.j2_target(n, descriptor["r"])
    elif kind == "shallow_pair":
        older = asf.cross_pair_target(n, descriptor["pair_i"], descriptor["pair_j"])
    else:
        older = afab.base_target(n, base_from_descriptor(descriptor))
    require(target == older, (n, descriptor, target, older))
    return target, cells


def decode_area_cells(n: int, cells: frozenset[Cell]) -> dict:
    """Decode a nonrecursive area-four ideal solely from n and its four cells."""
    validate_order(n)
    require(isinstance(cells, frozenset) and len(cells) == 4 and
            all(0 <= x < y and x + y <= 2 * n - 1 for x, y in cells),
            (n, cells))
    if (0, 2) in cells:
        r = max(y for _, y in cells)
        descriptor = {"kind": "diagonal", "r": r}
    else:
        rows = sorted({y for _, y in cells})
        require(rows and rows[0] == 1 and len(rows) in (3, 4), (n, cells, rows))
        h = rows[1] - 1
        b = n - h
        if len(rows) == 3:
            descriptor = {"kind": "j1", "height_h": h, "birth_order": b}
            rho = base_rank(afab.j1(b))
        else:
            i, j = rows[-2] - h, rows[-1] - h
            if h == 1:
                descriptor = {"kind": "shallow_pair", "height_h": h,
                              "birth_order": b, "pair_i": i, "pair_j": j}
            else:
                descriptor = {"kind": "pair", "height_h": h, "birth_order": b,
                              "pair_i": i, "pair_j": j}
                rho = base_rank(afab.pair(b, i, j))
        if descriptor["kind"] in ("j1", "pair"):
            k = layer_from_rank(rho)
            descriptor.update({"rank": rho, "layer": k})
    if descriptor["kind"] == "diagonal":
        k = descriptor["r"] - 2
        descriptor["layer"] = k
    elif descriptor["kind"] == "shallow_pair":
        k = descriptor["pair_i"] + descriptor["pair_j"]
        descriptor["layer"] = k
    else:
        k = descriptor["layer"]
    validate_descriptor(n, descriptor)
    require(cells == cells_from_coordinates(n, descriptor), (n, cells, descriptor))
    descriptor["candidate_exponent"] = candidate_exponent(n, k)
    descriptor["in_stable_range"] = 1 <= k <= n - 2
    return descriptor


def decode_word(word: str) -> dict:
    n = len(word) // 2
    gsp.validate_word(n, word)
    require(research.area(word) == 4, (n, word))
    return decode_area_cells(n, research.path_cells(word))


def polynomial_terms(poly: Counter[int]) -> list[list[int]]:
    return [[exponent, poly[exponent]] for exponent in sorted(poly, reverse=True)
            if poly[exponent]]


def rank_certificate(oldest: list[list[Base]] | None = None) -> dict:
    """Replay the queue, every eligible rank, and the triangular layer intervals."""
    oldest = afab.oldest_first_assignment(MAX_LAYER) if oldest is None else oldest
    require(len(oldest) == MAX_LAYER, len(oldest))
    global_order = [base for m in range(1, MAX_LAYER + 1)
                    for base in afab.newborn_bases(m)]
    require(len(global_order) == afab.eligible_count(MAX_LAYER), len(global_order))
    require(len(set(global_order)) == len(global_order), "global base collision")
    locations = {base: k for k, layer in enumerate(oldest, 1) for base in layer}
    for rho, base in enumerate(global_order, 1):
        require(base_rank(base) == rho, (rho, base, base_rank(base)))
        k = layer_from_rank(rho)
        require(k >= afab.minimum_layer(base), (rho, base, k))
        if k <= MAX_LAYER:
            require(locations[base] == k, (rho, base, k, locations.get(base)))
        else:
            require(base not in locations, (rho, base, k))
    selected = [(base, k) for k, layer in enumerate(oldest, 1) for base in layer]
    require(len(selected) == afab.cumulative_quota(MAX_LAYER) == 1770, len(selected))
    require([base_rank(base) for base, _ in selected] == list(range(1, 1771)),
            "selected ranks are not the initial global-order segment")
    require(all(layer_from_rank(base_rank(base)) == k for base, k in selected),
            "rank-to-layer queue mismatch")
    layers = [{"k": k, "rank_start": math.comb(k - 1, 2) + 1,
               "rank_end": math.comb(k, 2), "quota": k - 1,
               "selected_count": len(oldest[k - 1]),
               "eligible_count": afab.eligible_count(k),
               "forced_backlog": afab.backlog_count(k)}
              for k in range(1, MAX_LAYER + 1)]
    examples = [afab.j1(b) for b in range(2, 8)] + [
        afab.pair(3, 2, 3), afab.pair(4, 2, 3),
        afab.pair(4, 2, 4), afab.pair(4, 3, 4),
    ]
    worked = []
    for base in examples:
        rho = base_rank(base)
        worked.append({**afab.base_record(base), "rank": rho,
                       "layer": layer_from_rank(rho)})
    expected = [(1, 2), (2, 3), (3, 3), (5, 4), (9, 5), (16, 7),
                (4, 4), (6, 4), (7, 5), (8, 5)]
    require([(row["rank"], row["layer"]) for row in worked] == expected, worked)
    return {
        "max_layer": MAX_LAYER,
        "global_order": "cohorts by minimum layer; J_(m+1) first, then pairs by (i,j)",
        "eligible_bases_replayed": len(global_order),
        "assigned_positions_replayed": len(selected),
        "selected_rank_interval": [1, 1770],
        "rank_formulas_checked_against_every_queue_position": True,
        "rank_order_is_exact_global_cohort_order": True,
        "layer_intervals": layers,
        "worked_examples": worked,
        "arbitrary_order_full_coverage": "every finite rank lies in exactly one finite triangular interval",
        "arbitrary_order_eligibility": "a cohort-m base has rho>E_(m-1)>C(m-1,2), hence k>=m",
        "actual_target_assignment_identified": False,
    }


def direct_order_certificate(n: int, *, include_records: bool = True) -> dict:
    """Enumerate every actual nonrecursive area-four target and inverse path."""
    validate_order(n)
    require(n <= DIRECT_MAX_ORDER, n)
    source = [row for row in afl.area_four_target_records(n)
              if row["tail_deficit"] != 4]
    require(len(source) == afl.nonrecursive_capacity(n), (n, len(source)))
    candidate = Counter()
    stable = Counter()
    classes = Counter()
    records = []
    for row in source:
        target = tuple(row["partition"])
        cells = alg.area_cells_from_losses(n, row["row_losses"])
        word = gsp.path_from_partition(n, target)
        require(research.path_cells(word) == cells and research.area(word) == 4 and
                gsp.root_filter_partition(n, word) == target,
                (n, target, word, cells, research.path_cells(word)))
        decoded = decode_area_cells(n, cells)
        rebuilt, _ = validate_descriptor(n, decoded)
        require(rebuilt == target and decode_word(word) == decoded,
                (n, target, word, decoded))
        expected_kind = ("diagonal" if row["tail_deficit"] == 2 else
                         "shallow_pair" if decoded["kind"] == "shallow_pair" else
                         decoded["kind"])
        require(decoded["kind"] == expected_kind and
                ((decoded["kind"] == "diagonal") == (row["tail_deficit"] == 2)),
                (n, row, decoded))
        candidate[decoded["candidate_exponent"]] += 1
        classes[decoded["kind"]] += 1
        if decoded["in_stable_range"]:
            stable[decoded["layer"]] += 1
        if include_records:
            records.append({"n": n, **decoded, "target": list(target),
                            "path_word": word, "row_losses": row["row_losses"],
                            "area_cells": [list(cell) for cell in sorted(cells)]})
    layers = []
    for k in range(1, n - 1):
        require(stable[k] == asf.fan_value(k), (n, k, stable[k], asf.fan_value(k)))
        layers.append({"k": k, "conditional_exponent": alg.conditional_exponent(n, k),
                       "decoded_coefficient": stable[k],
                       "conditional_fan_coefficient": asf.fan_value(k)})
    require(sum(stable.values()) == sum(asf.fan_value(k) for k in range(1, n - 1)),
            (n, "stable path census"))
    expected_classes = {"diagonal": n - 2, "shallow_pair": math.comb(n - 2, 2),
                        "j1": n - 2,
                        "pair": sum(math.comb(b - 1, 2) for b in range(3, n - 1))}
    normalized_classes = {key: classes[key] for key in
                          ("diagonal", "shallow_pair", "j1", "pair")}
    require(normalized_classes == expected_classes,
            (n, classes, expected_classes, 1 + adc.target_count(n - 2)))
    result = {
        "n": n, "nonrecursive_path_count": len(source),
        "class_counts": normalized_classes,
        "deep_path_count": classes["j1"] + classes["pair"],
        "expected_deep_class_capacity": 1 + adc.target_count(n - 2),
        "candidate_distribution": polynomial_terms(candidate),
        "stable_layers": layers,
        "stable_decoded_path_count": sum(stable.values()),
        "all_actual_paths_and_inverse_partitions_checked": True,
        "all_area_cell_shapes_uniquely_decoded": True,
        "actual_saved_target_exponents_used": False,
    }
    require(result["deep_path_count"] == result["expected_deep_class_capacity"],
            (n, result))
    if include_records:
        result["records"] = records
    return result


def stable_order_certificate(n: int, oldest: list[list[Base]]) -> dict:
    """Formula-level replay of the complete stable fan at an arbitrary fixed n."""
    validate_order(n)
    require(n <= FORMULA_MAX_ORDER and len(oldest) >= n - 2, (n, len(oldest)))
    layers = []
    all_targets = set()
    deep_positions = 0
    for k in range(1, n - 1):
        descriptors = [decode_area_cells(n, frozenset(
            {(0, 1), (0, 2), (1, 2), (k + 1, k + 2)}))]
        pairs = [(i, j) for i, j in asf.stable_pairs(n) if i + j == k]
        descriptors.extend(decode_area_cells(n, frozenset(
            {(0, 1), (1, 2), (i, i + 1), (j, j + 1)})) for i, j in pairs)
        deep = oldest[k - 1]
        descriptors.extend(decode_area_cells(n, alg.area_cells_from_losses(
            n, descriptor_losses(n, {"kind": base[0], "height_h": n - base[1],
                                     "birth_order": base[1],
                                     "pair_i": base[2], "pair_j": base[3]})))
            for base in deep)
        targets = []
        for descriptor in descriptors:
            require(descriptor["layer"] == k and descriptor["in_stable_range"] and
                    descriptor["candidate_exponent"] == alg.conditional_exponent(n, k),
                    (n, k, descriptor))
            target, _ = validate_descriptor(n, descriptor)
            targets.append(target)
        require(len(descriptors) == 1 + len(pairs) + k - 1 == asf.fan_value(k),
                (n, k, len(descriptors), len(pairs)))
        require(len(targets) == len(set(targets)), (n, k, "same-layer target collision"))
        require(not (all_targets & set(targets)), (n, k, "cross-layer target collision"))
        all_targets.update(targets)
        deep_positions += len(deep)
        layers.append({
            "k": k, "conditional_exponent": alg.conditional_exponent(n, k),
            "diagonal_count": 1, "stable_shallow_pair_count": len(pairs),
            "oldest_first_deep_count": len(deep),
            "deep_rank_interval": [math.comb(k - 1, 2) + 1, math.comb(k, 2)],
            "decoded_conditional_coefficient": len(descriptors),
            "conditional_fan_coefficient": asf.fan_value(k),
            "all_component_targets_distinct": True,
        })
    require(deep_positions == math.comb(n - 2, 2), (n, deep_positions))
    return {"n": n, "stable_layers": layers,
            "stable_target_total": len(all_targets),
            "deep_base_orbit_positions": deep_positions,
            "complete_conditional_stable_three_fan_realized": True,
            "actual_target_assignment_proved": False}


def deep_lift_certificate(n: int) -> dict:
    """Actual-path check: h increases, while base coordinates, rank, and k persist."""
    validate_order(n)
    require(n <= DIRECT_MAX_ORDER, n)
    current = {tuple(row["partition"]): row for row in afl.area_four_target_records(n)
               if row["tail_deficit"] != 4}
    following = {tuple(row["partition"]): row
                 for row in afl.area_four_target_records(n + 1)
                 if row["tail_deficit"] != 4}
    bases = [afab.j1(b) for b in range(2, n)]
    bases.extend(afab.pair(b, i, j) for b in range(3, n - 1)
                 for i in range(2, b) for j in range(i + 1, b + 1))
    for base in bases:
        target = afab.base_target(n, base)
        lifted = afab.base_target(n + 1, base)
        require(target in current and lifted in following and
                adb.deep_lift(n, target) == lifted, (n, base, target, lifted))
        cells = alg.area_cells_from_losses(n, current[target]["row_losses"])
        next_cells = alg.area_cells_from_losses(n + 1, following[lifted]["row_losses"])
        before = decode_area_cells(n, cells)
        after = decode_area_cells(n + 1, next_cells)
        require(after["kind"] == before["kind"] and
                after["birth_order"] == before["birth_order"] and
                after["height_h"] == before["height_h"] + 1 and
                after["rank"] == before["rank"] and
                after["layer"] == before["layer"] and
                after["candidate_exponent"] - before["candidate_exponent"] == 2 * n - 1,
                (n, base, before, after))
        require(base_from_descriptor(before) == base_from_descriptor(after) == base,
                (n, base, before, after))
        if base[0] == "pair":
            require((after["pair_i"], after["pair_j"]) ==
                    (before["pair_i"], before["pair_j"]), (n, base, before, after))
        word = gsp.path_from_partition(n, target)
        next_word = gsp.path_from_partition(n + 1, lifted)
        require(research.path_cells(word) == cells and
                research.path_cells(next_word) == next_cells and
                research.area(word) == research.area(next_word) == 4,
                (n, base, word, next_word))
    return {"n": n, "fixed_base_lifts_checked": len(bases),
            "height_h_increment": 1, "base_coordinates_preserved": True,
            "rank_and_layer_preserved": True,
            "candidate_exponent_increment": 2 * n - 1,
            "area_cells_themselves_preserved": False,
            "actual_target_exponent_lift_proved": False}


def build_analysis() -> dict:
    oldest = afab.oldest_first_assignment(MAX_LAYER)
    ranks = rank_certificate(oldest)
    stable_oldest = afab.oldest_first_assignment(FORMULA_MAX_ORDER - 2)
    direct = [direct_order_certificate(n, include_records=True)
              for n in range(3, DIRECT_MAX_ORDER + 1)]
    stable = [stable_order_certificate(n, stable_oldest)
              for n in range(3, FORMULA_MAX_ORDER + 1)]
    lifts = [deep_lift_certificate(n) for n in range(3, DIRECT_MAX_ORDER + 1)]
    for direct_row, stable_row in zip(direct, stable):
        require(direct_row["n"] == stable_row["n"], "direct/formula order mismatch")
        require([row["decoded_coefficient"] for row in direct_row["stable_layers"]] ==
                [row["decoded_conditional_coefficient"]
                 for row in stable_row["stable_layers"]],
                (direct_row["n"], "direct/formula stable-fan mismatch"))
    direct_paths = sum(row["nonrecursive_path_count"] for row in direct)
    direct_stable_paths = sum(row["stable_decoded_path_count"] for row in direct)
    deep_positions = sum(row["deep_base_orbit_positions"] for row in stable)
    lift_positions = sum(row["fixed_base_lifts_checked"] for row in lifts)
    require((direct_paths, direct_stable_paths, deep_positions, lift_positions) ==
            (605, 254, 156849, 385),
            (direct_paths, direct_stable_paths, deep_positions, lift_positions))
    return {
        "metadata": {
            "witness_kind": "area-four-deep-rank-geometry-round120-v1",
            "round": 120, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "oldest_first_rank_and_layer_closed_form_proved": True,
            "deep_area_lattice_unique_base_decode_proved": True,
            "full_coverage_and_eligibility_proved": True,
            "complete_conditional_stable_three_fan_path_realization_proved": True,
            "fixed_base_deep_lift_rank_invariance_proved": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "actual_stable_three_fan_rule_proved": False,
            "complete_nonrecursive_distribution_identified": False,
            "complete_area_four_statistic_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {
            "rank_and_queue_layers": [1, MAX_LAYER],
            "stable_formula_orders": [3, FORMULA_MAX_ORDER],
            "direct_nonrecursive_path_orders": [3, DIRECT_MAX_ORDER],
            "fixed_base_lift_start_orders": [3, DIRECT_MAX_ORDER],
            "main_build_has_no_saved_target_audit": True,
            "finite_replay_is_not_general_proof": True,
        },
        "definitions": {
            "global_rank": "concatenate newborn cohorts; J_(m+1), then P_(m;i,j) by increasing (i,j)",
            "pair_offset_q": "(i-2)b+j-i-i(i-1)/2",
            "J_rank": "b-1+C(b-2,3)",
            "P_rank": "b+1+C(b-1,3)+q",
            "rank_layer": "unique k with C(k-1,2)<rho<=C(k,2)",
            "h": "r+1=n-b",
            "J_cells": "{(0,1),(h,h+1),(h,h+2),(h+1,h+2)}",
            "P_cells": "{(0,1),(h,h+1),(h+i-1,h+i),(h+j-1,h+j)}",
            "shallow_pair_cells": "the P formula with h=1, but layer i+j rather than a deep rank",
            "diagonal_cells": "{(0,1),(0,2),(1,2),(r-1,r)}, layer r-2",
            "candidate_exponent": "n^2-2n-2(k-1)",
            "stable_fan": "1+(k-1)+p2(k-5)=k+p2(k-5), 1<=k<=n-2",
            "deep_lift_reading": "n,r,h increase by one; b,i,j,rho,k stay fixed; cells are not fixed",
        },
        "arbitrary_order_theorems": {
            "oldest_first_selects_global_ranks_Q_previous_plus_1_through_Q_k": True,
            "rank_layer_closed_form_and_full_coverage": True,
            "rank_layer_respects_every_earliest_eligibility_layer": True,
            "deep_J_and_P_area_cell_formulas": True,
            "four_cells_uniquely_decode_diagonal_shallow_pair_and_deep_base_coordinates": True,
            "complete_conditional_stable_three_fan_has_a_target_free_path_reading": True,
            "fixed_base_deep_lift_preserves_rank_and_layer_and_adds_2n_minus_1": True,
            "saved_target_counterexample_is_not_used_by_any_theorem_above": True,
            "actual_target_assignment_follows": False,
        },
        "rank_certificate": ranks,
        "stable_formula_orders": stable,
        "direct_path_orders": direct,
        "fixed_base_lift_orders": lifts,
        "summary": {
            "queue_layers": MAX_LAYER,
            "eligible_base_ranks_replayed": ranks["eligible_bases_replayed"],
            "assigned_rank_positions_replayed": ranks["assigned_positions_replayed"],
            "stable_formula_orders": len(stable),
            "stable_deep_base_orbit_positions": deep_positions,
            "direct_path_orders": len(direct),
            "direct_nonrecursive_paths": direct_paths,
            "direct_stable_paths": direct_stable_paths,
            "fixed_base_path_lifts": lift_positions,
            "conditional_complete_stable_three_fan_realized": True,
            "actual_target_assignment_identified": False,
            "complete_nonrecursive_distribution_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit finite falsification of the naive full nonrecursive extension."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    targets = research.load_targets(str(path))
    rows = []
    for n in range(3, 10):
        candidate = Counter()
        direct = direct_order_certificate(n, include_records=False)
        candidate.update({exponent: coefficient
                          for exponent, coefficient in direct["candidate_distribution"]})
        P, _, _ = aro.saved_polynomials(targets, n, 4)
        previous = aro.saved_polynomials(targets, n - 1, 4)[0]
        shifted = Counter({key + 2 * n - 1: value for key, value in previous.items()})
        U = aro.clean(P - shifted)
        require(all(value >= 0 for value in (P - shifted).values()), (n, "negative U"))
        extra = aro.clean(candidate - U)
        missing = aro.clean(U - candidate)
        require(sum(candidate.values()) == sum(U.values()) ==
                afl.nonrecursive_capacity(n), (n, "nonrecursive census"))
        rows.append({
            "n": n, "candidate_distribution": polynomial_terms(candidate),
            "saved_nonrecursive_U_distribution": polynomial_terms(U),
            "distributions_equal": candidate == U,
            "candidate_extra_terms": polynomial_terms(extra),
            "saved_missing_terms": polynomial_terms(missing),
            "extra_path_count": sum(extra.values()),
            "missing_path_count": sum(missing.values()),
        })
    require([row["distributions_equal"] for row in rows] == [True] + [False] * 6,
            rows)
    require([row["extra_path_count"] for row in rows] == [0, 1, 2, 3, 3, 3, 6] and
            [row["missing_path_count"] for row in rows] == [0, 1, 2, 3, 3, 3, 6],
            rows)
    fourth = rows[1]
    require(fourth["candidate_distribution"] == [[8, 1], [6, 2], [4, 1], [0, 1]] and
            fourth["saved_nonrecursive_U_distribution"] == [[8, 1], [6, 2], [4, 2]],
            fourth)
    direct4 = direct_order_certificate(4, include_records=True)
    matches = [row for row in direct4["records"]
               if row["target"] == [6, 4, 2] and row["candidate_exponent"] == 0]
    require(len(matches) == 1, matches)
    witness = matches[0]
    require(witness["kind"] == "shallow_pair" and
            (witness["pair_i"], witness["pair_j"], witness["layer"]) == (2, 3, 5) and
            witness["path_word"] == "NNENENEN" and
            witness["area_cells"] == [[0, 1], [1, 2], [2, 3], [3, 4]], witness)
    counterexample = {
        "n": 4, "target": [6, 4, 2], "path_word": "NNENENEN",
        "area_cells": [[0, 1], [1, 2], [2, 3], [3, 4]],
        "component": "shallow_pair_outside_stable_range",
        "pair_i": 2, "pair_j": 3, "naive_layer": 5,
        "candidate_exponent": 0, "saved_U4_coefficient_at_exponent_0": 0,
        "candidate_U4": [[8, 1], [6, 2], [4, 1], [0, 1]],
        "saved_U4": [[8, 1], [6, 2], [4, 2]],
        "falsifies_the_combined_full_extension": True,
        "falsifies_out_of_range_shallow_pair_sum_extrapolation": True,
        "falsifies_oldest_first_deep_assignment": False,
        "confirms_oldest_first_deep_assignment": False,
        "is_arbitrary_order_theorem": False,
    }
    return {
        "orders": rows, "first_mismatch_order": 4,
        "first_counterexample": counterexample,
        "target_file_read": True,
        "used_in_main_construction": False,
        "audit_kind": "finite aggregate saved-target falsification with an individual zero-support counterexample",
        "saved_target_provenance_independently_recomputed": False,
        "actual_individual_target_exponents_identified_beyond_this_falsification": False,
        "oldest_first_deep_assignment_actual_status_identified": False,
        "arbitrary_order_theorem": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    parser.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    parser.add_argument("--target-audit", nargs="?", const=str(DEFAULT_TARGETS))
    args = parser.parse_args()
    if args.target_audit is not None:
        print(json.dumps(saved_target_audit(args.target_audit), ensure_ascii=False, indent=2))
        return
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else DEFAULT_WITNESS
    if output.exists():
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    result = build_analysis()
    text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
