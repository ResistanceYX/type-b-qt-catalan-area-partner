#!/usr/bin/env python3
"""Round 122: register separability on shallow overflow paths.

For an overflow pair (i,j), write a=n-j-1 and choose one internal register
x=i, x=j, or x=j-i.  An additive register--age rule has the form

    k=i+j-f(x)-g(a).

The main construction is target-free.  It replays the closed actual path words,
proves the gauge normalization and rectangle identities algebraically, and
enumerates finite representatives of those identities.  A separate saved-target
audit gives explicit finite falsifications for all three choices of x.  The
audit uses no solver and does not exclude nonseparable rules.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import Counter, defaultdict
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_deep_rank_geometry as adrg
from typeb.rowmotion import area_four_shallow_overflow_window as asow
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区寄存器可分性.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
FORMULA_MAX_ORDER = 100
DIRECT_MAX_ORDER = 12
REGISTERS = ("i", "j", "gap")


class VerificationError(ValueError):
    """A path, register, rectangle, finite-audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 4, n)


def validate_pair(i: int, j: int) -> None:
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))


def validate_register(register: str) -> None:
    require(register in REGISTERS, register)


def register_value(register: str, i: int, j: int) -> int:
    validate_register(register)
    validate_pair(i, j)
    if register == "i":
        return i
    if register == "j":
        return j
    return j - i


def overflow_coordinates(n: int, i: int, j: int) -> dict:
    validate_order(n)
    row = asow.pair_coordinates(n, i, j)
    require(row["overflow"], (n, i, j, "not an overflow pair"))
    age = row["age"]
    return {
        "n": n, "pair_i": i, "pair_j": j, "age": age,
        "overflow_margin": row["overflow_margin"],
        "register_i": i, "register_j": j, "register_gap": j - i,
        "naive_layer": i + j,
    }


def overflow_records(n: int, *, direct: bool = False) -> list[dict]:
    """All overflow pairs in deterministic coordinate order."""
    validate_order(n)
    records = []
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            row = asow.pair_coordinates(n, i, j)
            if not row["overflow"]:
                continue
            record = overflow_coordinates(n, i, j)
            if direct:
                word = asow.shallow_pair_word(i, j, record["age"])
                partition = asf.cross_pair_target(n, i, j)
                gsp.validate_word(n, word)
                require(research.area(word) == 4 and
                        research.path_cells(word) == asow.pair_cells(i, j) and
                        gsp.root_filter_partition(n, word) == partition and
                        gsp.path_from_partition(n, partition) == word,
                        (n, i, j, word, partition))
                decoded = adrg.decode_word(word)
                require(decoded["kind"] == "shallow_pair" and
                        (decoded["pair_i"], decoded["pair_j"]) == (i, j) and
                        not decoded["in_stable_range"], (n, i, j, decoded))
                record.update({
                    "path_word": word,
                    "root_filter_partition": list(partition),
                    "area_cells": [list(cell) for cell in sorted(asow.pair_cells(i, j))],
                })
            records.append(record)
    require(len(records) == asow.overflow_pair_count(n), (n, len(records)))
    return records


def separable_layer(n: int, i: int, j: int, register: str,
                    f: dict[int, int], g: dict[int, int]) -> int:
    """Evaluate one explicitly supplied additive rule on one overflow path."""
    row = overflow_coordinates(n, i, j)
    x = register_value(register, i, j)
    age = row["age"]
    require(x in f and age in g, (n, i, j, register, x, age))
    require(all(type(value) is int for value in (*f.values(), *g.values())),
            (f, g))
    return i + j - f[x] - g[age]


def formula_order_certificate(n: int) -> dict:
    records = overflow_records(n)
    register_values = {}
    for register in REGISTERS:
        values = Counter(register_value(register, row["pair_i"], row["pair_j"])
                         for row in records)
        register_values[register] = [[key, values[key]] for key in sorted(values)]
    ages = Counter(row["age"] for row in records)
    return {
        "n": n, "overflow_pair_count": len(records),
        "overflow_count_matches_round121_closed_form": True,
        "ages": [[key, ages[key]] for key in sorted(ages)],
        "register_values": register_values,
        "saved_target_read": False,
    }


def direct_order_certificate(n: int) -> dict:
    records = overflow_records(n, direct=True)
    require(all(len(row["path_word"]) == 2 * n for row in records), n)
    return {
        **formula_order_certificate(n),
        "direct_actual_paths_checked": True,
        "path_partition_inverse_checked": True,
        "deep_rank_decoder_checked": True,
        "records": records,
    }


def record_key(row: dict) -> list[int]:
    return [row["n"], row["pair_i"], row["pair_j"]]


def rectangle_certificate(register: str, direct_rows: list[dict]) -> dict:
    """Enumerate rectangles for H(x,a)+H(y,b)=H(x,b)+H(y,a).

    Here H=f(x)+g(a) is only the symbolic correction in the stated rule class;
    no target exponent or numerical assignment is used by this enumeration.
    """
    validate_register(register)
    groups: dict[tuple[int, int], list[dict]] = defaultdict(list)
    for order in direct_rows:
        for row in order["records"]:
            x = register_value(register, row["pair_i"], row["pair_j"])
            groups[(x, row["age"])].append(row)
    xs = sorted({key[0] for key in groups})
    ages = sorted({key[1] for key in groups})
    rectangle_count = 0
    examples = []
    for x, y in itertools.combinations(xs, 2):
        for a, b in itertools.combinations(ages, 2):
            keys = ((x, a), (x, b), (y, a), (y, b))
            if not all(key in groups for key in keys):
                continue
            sizes = [len(groups[key]) for key in keys]
            rectangle_count += sizes[0] * sizes[1] * sizes[2] * sizes[3]
            if len(examples) < 3:
                chosen = [groups[key][0] for key in keys]
                examples.append({
                    "register_values_xy": [x, y], "ages_ab": [a, b],
                    "records_xa_xb_ya_yb": [record_key(row) for row in chosen],
                    "symbolic_identity": "H(x,a)+H(y,b)=H(x,b)+H(y,a)",
                })
    require(rectangle_count > 0, (register, "no rectangle representative"))
    return {
        "register": register,
        "correction_form": "H(x,a)=f(x)+g(a)",
        "rectangle_identity_proved_by_expansion": True,
        "rectangle_count_in_direct_records": rectangle_count,
        "examples": examples,
        "identity_assigns_no_target_layer": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build the target-free path/register witness; never enter the target audit."""
    formula = [formula_order_certificate(n) for n in range(4, FORMULA_MAX_ORDER + 1)]
    direct = [direct_order_certificate(n) for n in range(4, DIRECT_MAX_ORDER + 1)]
    for formula_row, direct_row in zip(formula, direct):
        require({key: formula_row[key] for key in
                 ("n", "overflow_pair_count", "ages", "register_values")} ==
                {key: direct_row[key] for key in
                 ("n", "overflow_pair_count", "ages", "register_values")},
                (direct_row["n"], "formula/direct register census"))
    rectangles = {register: rectangle_certificate(register, direct)
                  for register in REGISTERS}
    formula_positions = sum(row["overflow_pair_count"] for row in formula)
    direct_positions = sum(row["overflow_pair_count"] for row in direct)
    require(formula_positions == 84281, formula_positions)
    require(direct_positions == 131, direct_positions)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-register-separability-round122-v1",
            "round": 122, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "closed_overflow_register_paths_replayed": True,
            "gauge_normalization_proved": True,
            "rectangle_identities_proved": True,
            "finite_saved_target_falsifications_in_main_witness": False,
            "additive_separable_rule_constructed": False,
            "nonseparable_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "formula_orders": [4, FORMULA_MAX_ORDER],
            "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
            "main_build_has_no_saved_target_audit": True,
            "finite_rectangle_replay_is_not_the_algebraic_proof": True,
        },
        "definitions": {
            "age": "a=n-j-1",
            "overflow_range": "0<=a<=i",
            "internal_registers": {"i": "i", "j": "j", "gap": "j-i"},
            "additive_rule": "k=i+j-f(x)-g(a), x in {i,j,j-i}",
            "correction": "H(x,a)=f(x)+g(a)",
            "gauge_normalization": "(f,g)->(f+C,g-C) leaves every k unchanged; set g(0)=0",
            "rectangle_identity": "H(x,a)+H(y,b)=H(x,b)+H(y,a)",
        },
        "arbitrary_order_theorems": {
            "each_overflow_path_has_three_explicit_internal_registers_and_age": True,
            "additive_register_age_rules_have_one_dimensional_gauge_freedom": True,
            "every_additive_register_age_rule_satisfies_all_rectangles": True,
            "rectangle_identity_follows_by_adding_and_subtracting_the_same_terms": True,
            "actual_target_assignment_follows": False,
        },
        "formula_orders": formula,
        "direct_orders": direct,
        "rectangle_certificates": rectangles,
        "summary": {
            "formula_orders": len(formula),
            "formula_overflow_positions": formula_positions,
            "direct_orders": len(direct),
            "direct_overflow_paths": direct_positions,
            "rectangle_counts": {key: value["rectangle_count_in_direct_records"]
                                 for key, value in rectangles.items()},
            "gauge_normalization_proved": True,
            "rectangle_identities_proved": True,
            "saved_target_falsifications_in_main_witness": False,
            "nonseparable_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def normalized_values(register: str, branch: str = "") -> tuple[dict[int, int], dict[int, int]]:
    """Normalized values forced by the explicit low-order capacity proof."""
    validate_register(register)
    if register == "i":
        require(branch in ("age_one_to_four", "age_one_to_five"), branch)
        if branch == "age_one_to_four":
            return {2: 2, 3: 2}, {0: 0, 1: -1}
        return {2: 2, 3: 3}, {0: 0, 1: -2}
    require(not branch, branch)
    if register == "j":
        return {3: 2, 4: 2, 5: 2}, {0: 0, 1: -1, 2: -2}
    return {1: 2, 2: 2, 3: 2}, {0: 0, 1: -1, 2: -2}


def assignment_rows(n: int, register: str, f: dict[int, int],
                    g: dict[int, int]) -> list[dict]:
    rows = []
    for row in overflow_records(n, direct=True):
        i, j = row["pair_i"], row["pair_j"]
        layer = separable_layer(n, i, j, register, f, g)
        rows.append({
            "n": n, "pair_i": i, "pair_j": j, "age": row["age"],
            "register": register,
            "register_value": register_value(register, i, j),
            "forced_layer": layer, "path_word": row["path_word"],
        })
    return rows


def layer_distribution(rows: list[dict]) -> Counter[int]:
    return Counter(row["forced_layer"] for row in rows)


def collision_rows(register: str, branch: str, pairs: list[tuple[int, int]],
                   f: dict[int, int], g: dict[int, int]) -> list[dict]:
    rows = []
    for i, j in pairs:
        layer = separable_layer(7, i, j, register, f, g)
        row = overflow_coordinates(7, i, j)
        rows.append({
            **row, "register": register,
            "register_value": register_value(register, i, j),
            "forced_layer": layer,
            "path_word": asow.shallow_pair_word(i, j, row["age"]),
        })
    require([row["forced_layer"] for row in rows] == [6, 6],
            (register, branch, rows))
    return rows


def class_certificate(register: str, branch: str,
                      residual: dict[int, Counter[int]]) -> dict:
    """Explicit finite proof; this function is called only by the target audit."""
    f, g = normalized_values(register, branch)
    low_orders = (4, 5) if register == "i" else (4, 5, 6)
    assignments = {n: assignment_rows(n, register, f, g) for n in low_orders}
    for n, rows in assignments.items():
        require(layer_distribution(rows) == residual[n],
                (register, branch, n, layer_distribution(rows), residual[n]))
    if register == "i":
        pairs = [(2, 5), (2, 6)] if branch == "age_one_to_four" else [(3, 6), (2, 6)]
    else:
        pairs = [(2, 4), (2, 5)]
    collision = collision_rows(register, branch, pairs, f, g)
    require(residual[7][6] == 1, residual[7])
    return {
        "register": register,
        "rule_class": f"k=i+j-f({register if register != 'gap' else 'j-i'})-g(a)",
        "branch": branch or "unique_low_order_branch",
        "gauge_normalization": "g(0)=0 without loss of generality",
        "normalized_f": [[key, f[key]] for key in sorted(f)],
        "normalized_g": [[key, g[key]] for key in sorted(g)],
        "low_order_exact_matches": list(low_orders),
        "low_order_assignments": [row for n in low_orders for row in assignments[n]],
        "order_7_collision": collision,
        "order_7_forced_layers": [6, 6],
        "order_7_residual_capacity_at_layer_6": residual[7][6],
        "class_falsified_by_this_finite_certificate": True,
        "solver_used": False,
        "nonseparable_rules_excluded": False,
        "arbitrary_order_actual_target_theorem": False,
    }


def saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit orders 4--7 finite audit; no result enters build_analysis()."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    previous = asow.saved_target_audit(path)
    residual = {
        row["n"]: Counter({key: value for key, value in row["residual_layers"]})
        for row in previous["orders"] if 4 <= row["n"] <= 7
    }
    require(set(residual) == {4, 5, 6, 7}, residual.keys())
    require(residual[4] == Counter({3: 1}) and
            residual[5] == Counter({4: 2, 5: 1}) and
            residual[6] == Counter({5: 3, 6: 2, 7: 1}) and
            residual[7] == Counter({6: 1, 7: 4, 8: 3, 9: 1}), residual)
    certificates = [
        class_certificate("i", "age_one_to_four", residual),
        class_certificate("i", "age_one_to_five", residual),
        class_certificate("j", "", residual),
        class_certificate("gap", "", residual),
    ]
    return {
        "certificate_orders": [4, 7],
        "residual_layers": {str(n): [[key, residual[n][key]] for key in sorted(residual[n])]
                            for n in sorted(residual)},
        "i_register_requires_two_order_5_branches": True,
        "j_and_gap_registers_have_unique_low_order_certificate": True,
        "certificates": certificates,
        "all_three_additive_register_age_classes_falsified": True,
        "common_order_7_layer_6_capacity": residual[7][6],
        "target_file_read": True,
        "used_in_main_construction": False,
        "solver_used": False,
        "saved_target_provenance_independently_recomputed": False,
        "general_nonseparable_pair_age_rule_excluded": False,
        "general_shallow_only_repair_excluded": False,
        "actual_individual_target_exponents_identified": False,
        "oldest_first_deep_assignment_actual_status_identified": False,
        "arbitrary_order_actual_target_theorem": False,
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
