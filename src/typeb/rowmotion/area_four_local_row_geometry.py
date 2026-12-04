#!/usr/bin/env python3
"""Round 119: path-local row coordinates on the shallow area-four fan.

For a path ideal I(D), let H be its deepest nonempty row, eta its number of
cells in row two, and y1>y2 its two deepest distinct nonempty rows.  On the
j=2 diagonal targets, H=r and K=y1+y2-2*eta=r-2.  On every cross-area pair
target, the four area cells are (0,1),(1,2),(i,i+1),(j,j+1), so K=i+j.
Consequently the target-free joint reading realizes the diagonal plus stable
pair-sum shallow fan.  Fixed-r diagonal lifts preserve K and add 2n-1 to the
conditional exponent.

The same reading does not extend to the deep remainder.  An explicit family
with row losses (1,0,...,0,2,1) has K=2n-1>n-2 for every n>=4.  The main build
reads no saved target and no solver.  A separate finite audit compares full
area-four distributions with saved targets and is only a falsification audit.
No actual individual target exponent or natural global area partner is claimed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_diagonal_identifiability as adi
from typeb.rowmotion import area_four_diagonal_lift as adl
from typeb.rowmotion import area_four_recursive_lift as afl
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
Cell = tuple[int, int]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四局部行几何.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
DETAILED_MAX_ORDER = 14
FORMULA_MAX_ORDER = 100


class VerificationError(ValueError):
    """A row-loss, path-coordinate, fan, obstruction, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def validate_row(n: int, r: int) -> None:
    validate_order(n)
    require(type(r) is int and 3 <= r <= n, (n, r))


def validate_pair(n: int, i: int, j: int) -> None:
    validate_order(n)
    require(n >= 4 and type(i) is int and type(j) is int and
            2 <= i < j <= n - 1, (n, i, j))


def target_from_losses(n: int, losses: list[int] | tuple[int, ...]) -> Partition:
    """Delete padded zero parts after subtracting losses from delta_n."""
    require(type(n) is int and n >= 1, n)
    require(isinstance(losses, (list, tuple)) and len(losses) == n, (n, losses))
    full = gsp.staircase(n)
    require(all(type(loss) is int and 0 <= loss <= part
                for part, loss in zip(full, losses)), (n, losses))
    padded = tuple(part - loss for part, loss in zip(full, losses))
    target = tuple(part for part in padded if part)
    haa.validate_partition(target, strict=True)
    require(sum(target) == n * n - sum(losses), (n, losses, target))
    return target


def area_cells_from_losses(n: int, losses: list[int] | tuple[int, ...]) -> frozenset[Cell]:
    """The complement formula I={(a,a+b):1<=b<=loss_a}, proved for all n."""
    target_from_losses(n, losses)
    cells = frozenset((a, a + b) for a, loss in enumerate(losses)
                      for b in range(1, loss + 1))
    require(len(cells) == sum(losses) and
            all(0 <= a < b and a + b <= 2 * n - 1 for a, b in cells),
            (n, losses, cells))
    return cells


def joint_exponent(n: int, k: int) -> int:
    require(type(n) is int and n >= 1 and type(k) is int, (n, k))
    return n * n - 2 * n - 2 * (k - 1)


def conditional_exponent(n: int, k: int) -> int:
    validate_order(n)
    require(type(k) is int and 1 <= k <= n - 2, (n, k))
    value = joint_exponent(n, k)
    require(value == adi.layer_exponent(n, k), (n, k, value))
    return value


def coordinates_from_cells(n: int, cells: frozenset[Cell]) -> dict:
    """Read both candidate exponents using only path-area geometry."""
    require(type(n) is int and n >= 1 and isinstance(cells, frozenset), (n, type(cells)))
    require(cells and all(0 <= x < y and x + y <= 2 * n - 1 for x, y in cells),
            (n, cells))
    rows = sorted({y for _, y in cells}, reverse=True)
    eta = sum(y == 2 for _, y in cells)
    deepest = rows[0]
    deepest_exponent = joint_exponent(n, deepest - 2)
    result = {
        "nonempty_rows_descending": rows,
        "second_row_cell_count": eta,
        "deepest_row": deepest,
        "deepest_exponent": deepest_exponent,
        "second_deepest_row": None,
        "joint_layer": None,
        "joint_exponent": None,
    }
    if len(rows) >= 2:
        k = rows[0] + rows[1] - 2 * eta
        result.update({"second_deepest_row": rows[1], "joint_layer": k,
                       "joint_exponent": joint_exponent(n, k)})
    return result


def coordinates(word: str) -> dict:
    n = len(word) // 2
    gsp.validate_word(n, word)
    return coordinates_from_cells(n, research.path_cells(word))


def all_pairs(n: int) -> list[tuple[int, int]]:
    validate_order(n)
    if n == 3:
        return []
    return [(i, j) for i in range(2, n - 1) for j in range(i + 1, n)]


def diagonal_losses(n: int, r: int) -> list[int]:
    validate_row(n, r)
    losses = [0] * n
    losses[0], losses[1] = 2, 1
    losses[r - 1] += 1
    return losses


def diagonal_record(n: int, r: int, *, detailed: bool = False) -> dict:
    validate_row(n, r)
    target = asf.j2_target(n, r)
    losses = diagonal_losses(n, r)
    require(target_from_losses(n, losses) == target, (n, r, target))
    cells = area_cells_from_losses(n, losses)
    require(cells == frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)}),
            (n, r, cells))
    read = coordinates_from_cells(n, cells)
    expected = joint_exponent(n, r - 2)
    require(read["deepest_row"] == r and read["joint_layer"] == r - 2,
            (n, r, read))
    require(read["deepest_exponent"] == read["joint_exponent"] == expected,
            (n, r, read, expected))
    next_read = coordinates_from_cells(n + 1, cells)
    require(next_read["joint_layer"] == read["joint_layer"] and
            next_read["joint_exponent"] - expected == 2 * n - 1,
            (n, r, read, next_read))
    record = {
        "n": n, "r": r, "target": list(target), "row_losses": losses,
        "area_cells": [list(cell) for cell in sorted(cells)],
        "deepest_row": r, "second_deepest_row": read["second_deepest_row"],
        "second_row_cell_count": read["second_row_cell_count"],
        "joint_layer": r - 2, "joint_exponent": expected,
        "deepest_exponent": read["deepest_exponent"],
        "fixed_r_next_layer": next_read["joint_layer"],
        "fixed_r_exponent_increment": 2 * n - 1,
        "path_lift_suffix": adl.path_lift_suffix(n, r),
    }
    if detailed:
        require(cells == adl.area_cells(n, r) and expected == adl.conditional_exponent(n, r),
                (n, r, cells, expected))
        word = adl.closed_word(n, r)
        require(gsp.path_from_partition(n, target) == word and
                gsp.root_filter_partition(n, word) == target, (n, r, word, target))
        require(coordinates(word) == read and research.area(word) == 4,
                (n, r, word, read, coordinates(word)))
        require(word + adl.path_lift_suffix(n, r) == adl.closed_word(n + 1, r),
                (n, r, word, "path lift"))
        record["path_word"] = word
    return record


def pair_losses(n: int, i: int, j: int) -> list[int]:
    validate_pair(n, i, j)
    losses = [0] * n
    losses[0] = losses[1] = losses[i] = losses[j] = 1
    return losses


def pair_area_cells(n: int, i: int, j: int) -> frozenset[Cell]:
    cells = area_cells_from_losses(n, pair_losses(n, i, j))
    require(cells == frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)}),
            (n, i, j, cells))
    return cells


def pair_record(n: int, i: int, j: int, *, detailed: bool = False) -> dict:
    validate_pair(n, i, j)
    target = asf.cross_pair_target(n, i, j)
    losses = pair_losses(n, i, j)
    require(target_from_losses(n, losses) == target, (n, i, j, target))
    cells = pair_area_cells(n, i, j)
    read = coordinates_from_cells(n, cells)
    expected = asf.pair_exponent(n, i, j)
    require(read["deepest_row"] == j + 1 and
            read["second_deepest_row"] == i + 1 and
            read["second_row_cell_count"] == 1 and
            read["joint_layer"] == i + j and read["joint_exponent"] == expected,
            (n, i, j, read, expected))
    discrepancy = read["deepest_exponent"] - expected
    require(discrepancy == 2 * (i + 1), (n, i, j, discrepancy))
    record = {
        "n": n, "i": i, "j": j, "target": list(target), "row_losses": losses,
        "area_cells": [list(cell) for cell in sorted(cells)],
        "deepest_row": j + 1, "second_deepest_row": i + 1,
        "second_row_cell_count": 1, "joint_layer": i + j,
        "joint_exponent": expected, "deepest_exponent": read["deepest_exponent"],
        "deepest_only_discrepancy": discrepancy,
        "stable_for_shallow_fan": i + j <= n - 2,
    }
    if detailed:
        word = gsp.path_from_partition(n, target)
        require(research.path_cells(word) == cells and
                gsp.root_filter_partition(n, word) == target and research.area(word) == 4,
                (n, i, j, word, target))
        require(coordinates(word) == read, (n, i, j, word, read, coordinates(word)))
        record["path_word"] = word
    return record


def deep_losses(n: int) -> list[int]:
    validate_order(n)
    require(n >= 4, n)
    return [1] + [0] * (n - 3) + [2, 1]


def deep_target(n: int) -> Partition:
    """Cross-lift the maximally recursive area-three descendant of (1)."""
    target = target_from_losses(n, deep_losses(n))
    expected = (2 * n - 2,) + tuple(range(2 * n - 3, 4, -2)) + (1,)
    require(target == expected and sum(target) == n * n - 4, (n, target, expected))
    return target


def deep_area_cells(n: int) -> frozenset[Cell]:
    cells = area_cells_from_losses(n, deep_losses(n))
    expected = frozenset({(0, 1), (n - 2, n - 1), (n - 2, n), (n - 1, n)})
    require(cells == expected, (n, cells, expected))
    return cells


def deep_word_formula(n: int) -> str:
    validate_order(n)
    require(n >= 4, n)
    return "NN" + "EE" + "NE" * (n - 4) + "NNN" + "E"


def deep_record(n: int, *, detailed: bool = False) -> dict:
    require(type(n) is int and n >= 4, n)
    target = deep_target(n)
    cells = deep_area_cells(n)
    read = coordinates_from_cells(n, cells)
    k = 2 * n - 1
    require(read["deepest_row"] == n and read["second_deepest_row"] == n - 1 and
            read["second_row_cell_count"] == 0 and read["joint_layer"] == k and
            read["joint_exponent"] == n * n - 6 * n + 4 and k > n - 2,
            (n, read))
    word = deep_word_formula(n)
    require(len(word) == 2 * n, (n, word))
    record = {
        "n": n, "target": list(target), "row_losses": deep_losses(n),
        "path_word": word, "area_cells": [list(cell) for cell in sorted(cells)],
        "deepest_row": n, "second_deepest_row": n - 1,
        "second_row_cell_count": 0, "joint_layer": k,
        "joint_exponent": read["joint_exponent"], "stable_layer_maximum": n - 2,
        "out_of_stable_range": True, "tail_deficit": 3,
        "loss_class": "nonrecursive_unit_first_loss",
        "construction": "cross-lift of the order-(n-1) maximally recursive area-three descendant of the order-two j=1 target",
    }
    if detailed:
        require(gsp.path_from_partition(n, target) == word and
                gsp.root_filter_partition(n, word) == target and
                research.path_cells(word) == cells and research.area(word) == 4,
                (n, target, word))
        require(coordinates(word) == read, (n, word, read, coordinates(word)))
        matches = [row for row in afl.area_four_target_records(n)
                   if tuple(row["partition"]) == target]
        require(len(matches) == 1 and matches[0]["row_losses"] == deep_losses(n) and
                matches[0]["tail_deficit"] == 3 and
                matches[0]["loss_class"] == "nonrecursive_unit_first_loss",
                (n, matches))
        record["direct_nonrecursive_target_membership_checked"] = True
    return record


def polynomial_terms(poly: Counter[int]) -> list[list[int]]:
    return [[exponent, poly[exponent]] for exponent in sorted(poly, reverse=True)]


def alternative_assignments(n: int) -> dict[str, tuple[int, ...]]:
    validate_order(n)
    return {
        "canonical": adi.canonical_assignment(n),
        "reversal": adi.reversed_assignment(n),
        "persistent_unanchored_swap": adi.persistent_assignment(n, anchored=False),
        "persistent_anchored_swap": adi.persistent_assignment(n, anchored=True),
    }


def order_certificate(n: int, *, detailed: bool = False) -> dict:
    validate_order(n)
    diagonals = [diagonal_record(n, r, detailed=detailed)
                 for r in range(3, n + 1)]
    if detailed:
        pairs = [pair_record(n, i, j, detailed=True) for i, j in all_pairs(n)]
    else:
        pairs = []
        for i, j in all_pairs(n):
            validate_pair(n, i, j)
            read = coordinates_from_cells(n, frozenset(
                {(0, 1), (1, 2), (i, i + 1), (j, j + 1)}))
            require(read["deepest_row"] == j + 1 and
                    read["second_deepest_row"] == i + 1 and
                    read["second_row_cell_count"] == 1 and
                    read["joint_layer"] == i + j and
                    read["deepest_exponent"] - joint_exponent(n, i + j) == 2 * (i + 1),
                    (n, i, j, read))
            pairs.append({"joint_layer": i + j,
                          "stable_for_shallow_fan": i + j <= n - 2})
    deep = deep_record(n, detailed=detailed) if n >= 4 else None
    stable = [row for row in pairs if row["stable_for_shallow_fan"]]
    require(len(stable) == len(asf.stable_pairs(n)), (n, len(stable)))
    shallow = Counter(row["joint_layer"] for row in diagonals)
    shallow.update(row["joint_layer"] for row in stable)
    layers = []
    for k in range(1, n - 1):
        pair_count = asf.pair_fan_value(k)
        expected = asf.shallow_fan_value(k)
        require(shallow[k] == expected == 1 + pair_count and
                set(shallow) == set(range(1, n - 1)), (n, k, shallow))
        layers.append({"k": k, "exponent": conditional_exponent(n, k),
                       "j2_diagonal": 1, "stable_cross_pairs": pair_count,
                       "joint_reading_coefficient": shallow[k]})
    mismatches = {}
    for name, assignment in alternative_assignments(n).items():
        count = 0
        for r in range(3, n + 1):
            actual = diagonals[r - 3]["joint_exponent"]
            formal = adi.layer_exponent(n, assignment[r - 3])
            require(actual - formal == 2 * (assignment[r - 3] - (r - 2)),
                    (n, r, name, actual, formal))
            count += actual != formal
        mismatches[name] = count
    require(mismatches["canonical"] == 0 and
            mismatches["reversal"] == n - 2 - int(n % 2 == 1) and
            mismatches["persistent_unanchored_swap"] >= 0 and
            mismatches["persistent_anchored_swap"] >= 0, (n, mismatches))
    result = {
        "n": n, "diagonal_path_count": n - 2,
        "all_cross_pair_count": len(pairs), "stable_cross_pair_count": len(stable),
        "shallow_path_count": n - 2 + len(stable),
        "shallow_layers": layers,
        "shallow_polynomial": polynomial_terms(Counter({
            row["exponent"]: row["joint_reading_coefficient"] for row in layers})),
        "alternative_assignment_mismatch_counts": mismatches,
        "fixed_r_lifts_checked": n - 2,
        "deepest_row_distinguishes_every_diagonal_r": True,
        "joint_reading_realizes_shallow_fan": True,
        "deep_family_layer": None if deep is None else deep["joint_layer"],
        "deep_family_out_of_stable_range": deep is not None,
    }
    if detailed:
        result.update({"diagonal_records": diagonals, "cross_pair_records": pairs,
                       "deep_family_record": deep})
    return result


def build_analysis() -> dict:
    orders = [order_certificate(n, detailed=n <= DETAILED_MAX_ORDER)
              for n in range(3, FORMULA_MAX_ORDER + 1)]
    diagonal_positions = sum(n - 2 for n in range(3, FORMULA_MAX_ORDER + 1))
    pair_positions = sum(len(all_pairs(n)) for n in range(3, FORMULA_MAX_ORDER + 1))
    stable_positions = sum(len(asf.stable_pairs(n)) for n in range(3, FORMULA_MAX_ORDER + 1))
    detailed_diagonals = sum(n - 2 for n in range(3, DETAILED_MAX_ORDER + 1))
    detailed_pairs = sum(len(all_pairs(n)) for n in range(3, DETAILED_MAX_ORDER + 1))
    require((len(orders), diagonal_positions, detailed_diagonals) == (98, 4851, 78),
            (len(orders), diagonal_positions, detailed_diagonals))
    require(pair_positions == 156849 and detailed_pairs == 286,
            (pair_positions, detailed_pairs))
    return {
        "metadata": {
            "witness_kind": "area-four-local-row-geometry-round119-v1",
            "round": 119, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "row_loss_area_ideal_formula_proved": True,
            "diagonal_deepest_row_and_joint_layer_proved": True,
            "fixed_r_lift_readability_proved": True,
            "cross_pair_area_ideal_and_joint_layer_proved": True,
            "shallow_fan_distribution_proved_conditionally_on_layer_framework": True,
            "deep_infinite_obstruction_family_proved": True,
            "complete_nonrecursive_three_fan_realized": False,
            "complete_area_four_statistic_constructed": False,
            "actual_layer_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "stable_three_fan_rule_proved": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "generation": {
            "formula_orders": [3, FORMULA_MAX_ORDER],
            "detailed_path_orders": [3, DETAILED_MAX_ORDER],
            "all_cross_pairs_replayed_in_detailed_orders": True,
            "deep_obstruction_orders": [4, FORMULA_MAX_ORDER],
            "finite_replay_is_not_general_proof": True,
            "main_build_has_no_saved_target_audit": True,
        },
        "definitions": {
            "row_loss": "ell_a=delta_(n,a)-mu_a in padded staircase coordinates",
            "area_ideal_from_losses": "I={(a,a+b):1<=b<=ell_a}",
            "H": "deepest nonempty area row",
            "eta": "number of area cells in row y=2",
            "y1_y2": "two deepest distinct nonempty rows, y1>y2",
            "K": "y1+y2-2*eta",
            "S": "n^2-2n-2*(K-1)",
            "deepest_only_exponent": "n^2-2n-2*(H-3)",
            "diagonal": "H=r, K=r-2, S=n^2-2n-2*(r-3)",
            "cross_pair": "I={(0,1),(1,2),(i,i+1),(j,j+1)}, K=i+j",
            "deepest_only_pair_loss": "S_H-s_pair=2*(i+1)",
            "shallow_fan": "coefficient at layer k is 1+p2(k-5), 1<=k<=n-2",
            "deep_losses": "(1,0,...,0,2,1), with n-3 internal zero entries",
            "deep_path": "N^2E^2(NE)^(n-4)N^3E",
            "deep_area_ideal": "{(0,1),(n-2,n-1),(n-2,n),(n-1,n)}",
            "deep_obstruction": "K=2n-1>n-2 for every n>=4",
            "alternative_assignment_difference": "S-s_ell=2*(ell_n(r)-(r-2))",
        },
        "arbitrary_order_theorems": {
            "row_loss_complement_gives_initial_cells_in_each_area_row": True,
            "diagonal_H_is_r_and_K_is_r_minus_2_without_exception": True,
            "fixed_r_path_lift_preserves_K_and_adds_2n_minus_1_to_S": True,
            "cross_pair_formula_holds_for_every_2_le_i_lt_j_le_n_minus_1": True,
            "joint_reading_unifies_diagonal_and_cross_pair_coordinates": True,
            "stable_shallow_coefficients_are_one_plus_p2": True,
            "deepest_row_alone_loses_the_pair_coordinate_i": True,
            "deep_family_has_K_2n_minus_1_and_is_always_out_of_range": True,
            "geometry_does_not_prove_actual_target_assignment": True,
        },
        "orders": orders,
        "summary": {
            "formula_orders": len(orders),
            "formula_diagonal_positions": diagonal_positions,
            "formula_cross_pair_positions": pair_positions,
            "formula_stable_cross_pair_positions": stable_positions,
            "detailed_orders": DETAILED_MAX_ORDER - 2,
            "detailed_diagonal_records": detailed_diagonals,
            "detailed_cross_pair_records": detailed_pairs,
            "deep_family_records": FORMULA_MAX_ORDER - 3,
            "fixed_r_lift_checks": diagonal_positions,
            "shallow_coefficient_formula": "1+p2(k-5)",
            "deep_obstruction_formula": "K=2n-1>n-2",
            "actual_target_assignment_identified": False,
            "complete_nonrecursive_three_fan_realized": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Finite saved-target falsification only; never called by build_analysis."""
    path = Path(target_path)
    require(path.exists(), f"saved target audit requires an explicit target file: {path}")
    targets = research.load_targets(str(path))
    rows = []
    for n in range(3, 10):
        actual = Counter({s: coefficient for (area, s), coefficient in targets[n].items()
                          if area == 4 and coefficient})
        deepest = Counter()
        joint = Counter()
        for word in research.enumerate_paths(n):
            if research.area(word) != 4:
                continue
            read = coordinates(word)
            deepest[read["deepest_exponent"]] += 1
            require(read["joint_exponent"] is not None, (n, word, read))
            joint[read["joint_exponent"]] += 1
        require(sum(actual.values()) == sum(deepest.values()) == sum(joint.values()),
                (n, "area-four census"))
        deepest_extra = sum((deepest - actual).values())
        deepest_missing = sum((actual - deepest).values())
        joint_extra = sum((joint - actual).values())
        joint_missing = sum((actual - joint).values())
        require(deepest_extra == deepest_missing > 0 and joint_extra == joint_missing > 0,
                (n, deepest_extra, deepest_missing, joint_extra, joint_missing))
        rows.append({
            "n": n, "area_four_path_count": sum(actual.values()),
            "saved_area_four_distribution": polynomial_terms(actual),
            "deepest_candidate_distribution": polynomial_terms(deepest),
            "deepest_extra_terms": deepest_extra, "deepest_missing_terms": deepest_missing,
            "joint_candidate_distribution": polynomial_terms(joint),
            "joint_extra_terms": joint_extra, "joint_missing_terms": joint_missing,
            "individual_path_target_exponents_identified": False,
        })
    return {
        "orders": rows, "target_file_read": True,
        "audit_kind": "finite aggregate saved-target falsification",
        "used_in_main_construction": False,
        "arbitrary_order_theorem": False,
        "actual_individual_path_assignment_identified": False,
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
    text = json.dumps(result, ensure_ascii=False, separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
