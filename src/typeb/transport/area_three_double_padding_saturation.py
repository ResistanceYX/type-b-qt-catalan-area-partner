#!/usr/bin/env python3
"""Round 215: exact singleton saturation of the 155 selected fibers at two paddings.

The double-padding lift of every Round-213 area-three source is an area-five
path. The 147 triple-corner sources become five-corner paths and the eight
adjacent-(2,1) sources become H paths whose two ordinary singles are the low
padding rows. The exhaustive area-five collision list misses all these
parameters. No target coefficients or solver are used; m>=3 and the original
area-partner problem remain open.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
import sys

from . import area_three_single_padding_saturation as previous
from . import area_three_source_reverse_transport as transport
from . import area_five_descent_set_collisions as area_five

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-three-double-padding-saturation.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes
path_record = previous.path_record
root_filter_partition = previous.root_filter_partition
path_from_partition = previous.path_from_partition
generalized_word = previous.generalized_word
generalized_partition = previous.generalized_partition
generalized_signature = previous.generalized_signature
decode_area_five_signature = area_five.decode_area_five_signature


def area_three_record(n: int, family: str, parameters: tuple[int, ...], check: bool) -> dict:
    return transport.record_from_family(n, (family, parameters), check)


def area_five_record(n: int, reading: tuple[str, tuple[int, ...]], check: bool) -> dict:
    return area_five.record_from_family(n, reading, check)


# ROUND215_SHARED_BODY_START
# Fixed immutable input: (source key, area-three family, parameters, signature, word).
BASE_INPUT = previous.BASE_INPUT
FULL_REPLAY_ORDERS = tuple(range(17, 21))
HIGH_ORDER_REPLAY_ORDERS = (50, 100, 1000)
EXPECTED_BASE_FAMILY_COUNTS = {"triple_corner": 147, "adjacent_two_one": 8}
EXPECTED_LIFTED_FAMILY_COUNTS = {"five_corners": 147, "two_one_one_one": 8}
BASE_HEAVY_OFFSETS = (3, 4, 5, 6, 7, 8, 10, 11)


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and n >= 0 and 0 <= r <= n else 0


def double_padding_cells(n: int) -> tuple[tuple[int, int], ...]:
    require(type(n) is int and n >= 1, n)
    if n < 17:
        return ()
    k = n - 13
    result = tuple((r, s) for r in range(k - 1)
                   for s in range(r + 2, k - 1))
    require(len(result) == safe_binomial(n - 15, 2), (n, len(result)))
    return result


def double_padding_cell_count(n: int) -> int:
    return len(double_padding_cells(n))


def low_even_rows(k: int, signature: tuple[int, ...]) -> tuple[int, ...]:
    require(type(k) is int and k >= 0 and type(signature) is tuple, (k, signature))
    return tuple((position - 2) // 2 for position in signature
                 if position % 2 == 0 and 2 <= position <= 2 * k)


def mapped_reading(n: int, F: tuple[int, int], family: str,
                   parameters: tuple[int, ...]) -> tuple[str, tuple[int, ...]]:
    require(type(n) is int and n >= 17 and F in double_padding_cells(n), (n, F))
    r, s = F
    k = n - 13
    require(0 <= r and r + 2 <= s <= n - 15, (n, F))
    if family == "triple_corner":
        require(len(parameters) == 3, parameters)
        i, j, h = parameters
        require(0 <= i < j < h < 13, parameters)
        rows = (r, s, k + i, k + j, k + h)
        require(0 <= rows[0] < rows[1] < rows[2] < rows[3] < rows[4] < n,
                (n, F, rows))
        return "five_corners", rows
    require(family == "adjacent_two_one" and len(parameters) == 1,
            (family, parameters))
    i = parameters[0]
    require(i in BASE_HEAVY_OFFSETS, i)
    h = k + i
    require(n - 10 <= h <= n - 2 and not {h, h + 1} & {r, s},
            (n, F, i, h))
    return "two_one_one_one", (h, r, s)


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
                     "base_word": word, "base_area": 3, "base_fiber_size": 1})
    require(len(rows) == 155 and dict(counts) == EXPECTED_BASE_FAMILY_COUNTS, counts)
    require(len({row["source_key_code"] for row in rows}) == 155 and
            len({row["base_word"] for row in rows}) == 155 and
            len({tuple(row["base_descent_positions"]) for row in rows}) == 155, rows)
    require([row["source_key_code"] for row in rows] ==
            [f"ts{index:03d}" for index in range(1, 156)], rows)
    return {"order": 13, "source_key_count": 155, "source_path_count": 155,
            "source_family_counts": dict(counts), "fixed_input_used": True,
            "complete_area_three_decoder_checked": True, "source_keys": rows}


def symbolic_collision_exclusions() -> list[dict]:
    return [
        {"collision_kind": "Q_internal_or_Q_cross_family",
         "possible_for_selected_Q": False,
         "reason": "five-corner Q is internally injective and its four or five even descents separate it from H, D and T"},
        {"collision_kind": "moving_pair",
         "possible_for_selected_H": False,
         "shared_single_rows": "{a-1,a+4}",
         "reason": "if these rows equal F, then a-1<=n-15, hence both heavy rows a,a+2 are at most n-12; every selected heavy row is at least n-10"},
        {"collision_kind": "terminal_sweep",
         "possible_for_selected_H": False,
         "required_single_row": "n-5",
         "reason": "every selected ordinary single row is at most n-15"},
        {"collision_kind": "terminal_exception",
         "possible_for_selected_H": False,
         "required_single_rows": "{n-6,n-3}",
         "reason": "every selected ordinary single row is at most n-15"},
        {"collision_kind": "mixed_H_T",
         "possible_for_selected_H": False,
         "required_single_rows": "{n-5,n-1}",
         "reason": "the unique mixed collision needs high ordinary singles, whereas both selected singles lie in F"},
    ]


def symbolic_certificates() -> list[dict]:
    rows = []
    for code, family, parameters, _signature, _word in BASE_INPUT:
        if family == "triple_corner":
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "five_corners",
                         "lifted_parameter_formula": "(r,s,k+i,k+j,k+h)",
                         "double_padding_count": 2,
                         "possible_area_five_collision_kinds": [],
                         "collision_exclusion": "Q internal injectivity and even-descent cross-family separation",
                         "exact_singleton_at_every_order": True})
        else:
            rows.append({"source_key_code": code, "base_family": family,
                         "base_parameters": list(parameters),
                         "lifted_family": "two_one_one_one",
                         "lifted_parameter_formula": "(k+i,r,s)",
                         "heavy_row_formula": "n-13+i",
                         "heavy_row_minimum": "n-10",
                         "ordinary_single_rows": "F={r,s}",
                         "double_padding_count": 2,
                         "possible_area_five_collision_kinds": [],
                         "collision_exclusion": "moving pairs force h<=n-12; sweep, exception and mixed collisions require a single row at least n-6",
                         "exact_singleton_at_every_order": True})
    require(len(rows) == 155 and
            sum(row["lifted_family"] == "five_corners" for row in rows) == 147 and
            sum(row["lifted_family"] == "two_one_one_one" for row in rows) == 8,
            rows)
    return rows


def unit_replay(n: int, F: tuple[int, int], check_strict_inverse: bool) -> dict:
    require(type(check_strict_inverse) is bool and F in double_padding_cells(n),
            (n, F, check_strict_inverse))
    k = n - 13
    certificates = []
    family_counts = collections.Counter()
    for code, base_family, parameters, base_signature, base_word in BASE_INPUT:
        reading = mapped_reading(n, F, base_family, parameters)
        mapped = area_five_record(n, reading, check_strict_inverse)
        constructed = generalized_word(n, base_word, F)
        base_record = area_three_record(13, base_family, parameters, False)
        partition = generalized_partition(n, tuple(base_record["strict_partition"]), F)
        signature = generalized_signature(k, base_signature, F)
        actual = path_record(constructed)
        require(mapped["word"] == constructed and
                mapped["area"] == actual["area"] == 5 and
                tuple(mapped["descent_positions"]) ==
                tuple(actual["descent_positions"]) == signature and
                tuple(mapped["strict_partition"]) == partition,
                (n, F, code, reading))
        require(decode_area_five_signature(n, list(signature)) == [reading],
                (n, F, code, reading))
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
                             "complete_area_five_decoder_checked": True,
                             "exact_singleton_at_this_unit": True})
    require(dict(family_counts) == EXPECTED_LIFTED_FAMILY_COUNTS and
            len({tuple(row["descent_positions"]) for row in certificates}) == 155 and
            len({row["actual_words"][0] for row in certificates}) == 155,
            (n, F, family_counts))
    return {"order": n, "k": k, "padding_rows": list(F), "padding_size": 2,
            "source_area": 5, "selected_source_key_count": 155,
            "selected_source_path_count": 155,
            "source_family_counts": dict(family_counts),
            "actual_collision_key_count": 0, "actual_key_deficit": 0,
            "additional_actual_source_word_count": 0,
            "all_155_fibers_exact_singletons": True,
            "all_strict_inverses_checked": check_strict_inverse,
            "low_even_rows": list(F),
            "low_even_descents": [2 * F[0] + 2, 2 * F[1] + 2],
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
            for F in double_padding_cells(n)]
    require(len(rows) == 20 and
            sum(row["selected_source_key_count"] for row in rows) == 3100,
            len(rows))
    check_cross_unit_replays(rows)
    return rows


def high_order_replays() -> list[dict]:
    rows = []
    for n in HIGH_ORDER_REPLAY_ORDERS:
        cells = double_padding_cells(n)
        for F in sorted({cells[0], cells[len(cells) // 2], cells[-1]}):
            rows.append(unit_replay(n, F, False))
    require(len(rows) == 9 and
            sum(row["selected_source_key_count"] for row in rows) == 1395,
            len(rows))
    check_cross_unit_replays(rows)
    return rows


def lower_bound_pair(n: int, area: int) -> tuple[int, int]:
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1,
            (n, area))
    def term(base_area: int, minimum_order: int, top: int) -> int:
        return safe_binomial(top, area - base_area) if area >= base_area and n >= minimum_order else 0
    b = term(4, 2 * area - 3, n - area - 1)
    t = term(6, 2 * area - 3, n - area - 3)
    q = term(8, 2 * area - 6, n - area - 2)
    u = term(9, 2 * area - 7, n - area - 2)
    v = term(10, 2 * area - 7, n - area - 3)
    w = safe_binomial(n - area - 4, area - 9) if area >= 9 and n >= 2 * area - 5 else 0
    if area >= 10 and n >= 13:
        k, m = n - 13, area - 10
        d = k - m
        N = (m * safe_binomial(d - 1, m) +
             (m - 1) * safe_binomial(d - 1, m - 1) +
             (1 if k > 0 else 0) * safe_binomial(d, m))
    else:
        N = 0
    r = safe_binomial(n - area - 5, area - 8) if area >= 8 and n >= 2 * area - 3 else 0
    s = safe_binomial(n - area - 6, area - 7) if area >= 7 and n >= 2 * area - 1 else 0
    z210 = safe_binomial(n - area - 7, area - 6) if area >= 6 and n >= 2 * area + 1 else 0
    z211 = safe_binomial(n - area - 8, area - 5) if area >= 5 and n >= 2 * area + 3 else 0
    collision = (b + t + q + u + 17 * v + 35 * w + 2 * N +
                 15 * r + 28 * s + 19 * z210 + 5 * z211)
    deficit = (b + 2 * t + 3 * q + 4 * u + 39 * v + 60 * w + 4 * N +
               16 * r + 28 * s + 19 * z210 + 5 * z211)
    return collision, deficit


def lower_bound_replays() -> list[dict]:
    rows = []
    for n in range(13, 22):
        for area in range(3, 14):
            collision, deficit = lower_bound_pair(n, area)
            z213 = (safe_binomial(n - area - 10, area - 3)
                    if area >= 3 and n >= 2 * area + 7 else 0)
            if area == 5:
                require(z213 == double_padding_cell_count(n),
                        (n, area, z213, double_padding_cell_count(n)))
            rows.append({"order": n, "area": area,
                         "round214_collision_key_lower_bound": collision,
                         "round214_cardinality_weighted_deficit_lower_bound": deficit,
                         "round215_collision_key_increment": 0,
                         "round215_deficit_increment": 0,
                         "round215_collision_key_lower_bound": collision,
                         "round215_cardinality_weighted_deficit_lower_bound": deficit,
                         "round213_z": z213,
                         "double_padding_cell_count_at_area_five":
                             double_padding_cell_count(n) if area == 5 else 0})
    require(len(rows) == 99, len(rows))
    examples = {(13, 3): (0, 0), (13, 4): (1, 1), (13, 5): (12, 12),
                (15, 6): (53, 54), (16, 6): (66, 67), (17, 7): (181, 188),
                (13, 9): (38, 70), (13, 10): (18, 43), (14, 10): (22, 54)}
    for (n, area), expected in examples.items():
        require(lower_bound_pair(n, area) == expected,
                (n, area, lower_bound_pair(n, area), expected))
    require(lower_bound_pair(13, 5) == (12, 12) and (12, 12) != (18, 18),
            "the exact 18/18 census remains separate from the 12/12 lower bound")
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "range": "n>=17, k=n-13, F={r,s}, 0<=r, r+2<=s<=k-2=n-15; source area is five",
        "legal_unit_count": "binomial(n-15,2), with the empty range giving zero",
        "Q_lift": "each triple-corner (i,j,h) maps to five_corners(r,s,k+i,k+j,k+h)",
        "H_lift": "each selected adjacent-(2,1) parameter i maps to two_one_one_one(k+i,r,s), with k+i>=n-10",
        "word_and_partition_identification": "both sides have the same strict loss partition; the strict root-filter bijection identifies their words",
        "complete_fiber_conclusion": "the complete area-five decoder returns only the mapped reading; all 155 selected fibers are exact singletons in every legal double-padding unit",
        "moving_pair_exclusion": "if {a-1,a+4}=F, then a<=n-14 and both possible heavy rows are at most n-12, below the selected minimum n-10",
        "other_collision_exclusion": "terminal sweep, terminal exception and the unique H-T mixed collision respectively require ordinary single rows n-5, {n-6,n-3}, and {n-5,n-1}, none compatible with max F<=n-15",
        "Q_separation": "Q is internally injective and has four or five even descents; H has one or two, D none and T one",
        "unit_and_cross_unit_separation": "each unit has 147 Q keys and eight H keys; the two low even descents 2r+2,2s+2 recover F and separate distinct units",
        "old_family_separation": "the keys are exactly the Round-213 m=2 core keys, so its ten-family symbolic separation applies unchanged",
        "lower_bound": "extra actual words, collision keys and key deficit are all zero in these selected fibers; the Round-214 lower bounds remain unchanged",
        "scope_boundary": "m>=3, other area-five fibers, target-fiber saturation, multi-row sources and the original area-partner problem are not classified"
    }


def metadata() -> dict:
    return {"round": 215, "section": 221, "date": "2026-12-09",
            "title": "面积三源纤维双填充饱和与零新增下界",
            "fixed_key": "K(D)=(area(D),Des(T(D)))",
            "independent_structure_source": "the arbitrary-order complete area-five Q/H/D/T decoder and its exhaustive moving-pair, terminal-sweep, terminal-exception and mixed collision list",
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round214_witness_sha256": "7559c528d181ce64a5a518f57acba2d577397bacc0bc1307a72d63c996d9a7a8",
            "round213_witness_sha256": "80959e7f0f79c2231ff26681341693ed36621cd5f352903644db5987b41a9d00",
            "round194_witness_sha256": "7f1e660783fe247841c09dc166429549786678d50b871f0d2f950c05ea1519bd",
            "independent_replay_scope": "independent paths, area, descents, strict diagrams, area-three records and the full area-five decoder; old-family separation is inherited symbolically, not re-enumerated"}


def build_analysis() -> dict:
    base = base_census()
    exclusions = symbolic_collision_exclusions()
    certificates = symbolic_certificates()
    full = finite_replays()
    high = high_order_replays()
    bounds = lower_bound_replays()
    all_units = full + high
    return {"metadata": metadata(), "arbitrary_order_theorem": arbitrary_order_theorem(),
            "order_thirteen_fixed_base_census": base,
            "symbolic_area_five_collision_exclusions": exclusions,
            "symbolic_double_padding_certificates": certificates,
            "full_strict_inverse_replays": full, "high_order_formula_replays": high,
            "unchanged_lower_bound_replays": bounds,
            "summary": {"legal_double_padding_unit_count_at_order_n": "binomial(n-15,2)",
                        "exact_keys_per_unit": 155, "exact_paths_per_unit": 155,
                        "Q_keys_per_unit": 147, "H_keys_per_unit": 8,
                        "additional_actual_words_per_unit": 0,
                        "actual_collision_keys_per_unit": 0,
                        "actual_key_deficit_per_unit": 0,
                        "full_strict_inverse_unit_count": len(full),
                        "full_strict_inverse_fiber_count": 3100,
                        "high_order_unit_count": len(high),
                        "high_order_fiber_count": 1395,
                        "total_replayed_unit_count": len(all_units),
                        "total_replayed_fiber_count":
                            sum(row["selected_source_key_count"] for row in all_units),
                        "lower_bound_replay_count": len(bounds),
                        "new_collision_key_increment": 0,
                        "new_deficit_increment": 0,
                        "lower_bound_formula_changed": False,
                        "double_padding_arbitrary_order_saturation_proved": True,
                        "all_positive_padding_saturation_claimed": False,
                        "m_at_least_three_classified": False,
                        "natural_area_partner_constructed": False,
                        "actual_individual_second_exponent_constructed": False,
                        "arbitrary_order_actual_saved_target_constructed": False,
                        "complete_target_decomposition_constructed": False,
                        "original_problem_solved": False}}
# ROUND215_SHARED_BODY_END


def validate_against_round214() -> None:
    require(previous.metadata()["round"] == 214, "Round-214 predecessor mismatch")
    previous.validate_against_round213()
    graph = transport.base_reverse_graph()
    actual_rows = []
    for row in graph["source_keys"]:
        family, parameters = transport.decode_area_three_signature(
            13, row["descent_positions"])
        actual_rows.append((row["source_key_code"], family, tuple(parameters),
                            tuple(row["descent_positions"]),
                            row["constructed_source_words"][0]))
    require(tuple(actual_rows) == tuple(BASE_INPUT),
            "Round-213 fixed source table mismatch")
    for n in range(13, 22):
        for area in range(3, 14):
            require(lower_bound_pair(n, area) == previous.lower_bound_pair(n, area),
                    (n, area))


def write_new(result: dict, path: Path = DEFAULT_WITNESS) -> None:
    require(not path.exists(), f"refusing to overwrite formal witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), path)
    validate_against_round214()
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
    validate_against_round214()
    result = build_analysis()
    if arguments.write_new:
        write_new(result)
    else:
        sys.stdout.buffer.write(canonical_bytes(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
