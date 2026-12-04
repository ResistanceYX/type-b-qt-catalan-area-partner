#!/usr/bin/env python3
"""Standard-library, target-free independent replay of the round-118 witness."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四对角修正坍缩.json"
DETAILED_MAX_ORDER = 20
FORMULA_MAX_ORDER = 100
RULES = ("part_prefix", "simple")


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def validate_row(n: int, r: int) -> None:
    validate_order(n)
    require(type(r) is int and 3 <= r <= n, (n, r))


def target(n: int, r: int) -> tuple[int, ...]:
    validate_row(n, r)
    staircase = tuple(range(2 * n - 1, 0, -2))
    losses = [0] * n
    losses[0], losses[1] = 2, 1
    losses[r - 1] += 1
    result = tuple(a - b for a, b in zip(staircase, losses) if a - b > 0)
    require(sum(result) == n * n - 4, (n, r, result))
    require(all(a > b for a, b in zip(result, result[1:])), (n, r, result))
    return result


def layer_exponent(n: int, k: int) -> int:
    validate_order(n)
    require(type(k) is int and 1 <= k <= n - 2, (n, k))
    return n * n - 2 * n - 2 * (k - 1)


def layer_defect(n: int, k: int) -> int:
    value = (n * n - 4 - layer_exponent(n, k)) // 2
    require(value == n + k - 3, (n, k, value))
    return value


def canonical_assignment(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(1, n - 1))


def reversed_assignment(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(n - 2, 0, -1))


def persistent_assignment(n: int, *, anchored: bool) -> tuple[int, ...]:
    result = list(canonical_assignment(n))
    if not anchored and n >= 4:
        result[0], result[1] = result[1], result[0]
    if anchored and n >= 5:
        result[1], result[2] = result[2], result[1]
    return tuple(result)


def assignment_polynomial(n: int, layers: tuple[int, ...]) -> Counter[int]:
    validate_order(n)
    require(len(layers) == n - 2 and sorted(layers) == list(range(1, n - 1)),
            (n, layers))
    return Counter(layer_exponent(n, layers[r - 3]) for r in range(3, n + 1))


def required_polynomial(n: int) -> Counter[int]:
    validate_order(n)
    result = Counter(layer_exponent(n, k) for k in range(1, n - 1))
    require(len(result) == n - 2 and set(result.values()) == {1}, (n, result))
    return result


def collapsed_polynomial(n: int) -> Counter[int]:
    validate_order(n)
    return Counter({n * n - 8: n - 2})


def polynomial_terms(poly: Counter[int]) -> list[list[int]]:
    return [[exponent, poly[exponent]] for exponent in sorted(poly, reverse=True)]


def alternating_sum(partition: tuple[int, ...]) -> int:
    return sum(part if i % 2 == 0 else -part for i, part in enumerate(partition))


def prefix_rows(n: int, partition: tuple[int, ...]) -> list[dict]:
    """Independent literal evaluation of every capped even-prefix excess."""
    prefix = 0
    result = []
    threshold = 2 * n - 1
    for i, part in enumerate(partition, 1):
        prefix += part
        if i % 2:
            continue
        signed = prefix - threshold
        capped = max(0, signed)
        contribution = min(part, capped)
        row = {"index": i, "part": part, "prefix": prefix,
               "signed_excess": signed, "capped_excess": capped,
               "contribution": contribution}
        if i == 2:
            require((prefix, part, signed) == (4 * n - 7, 2 * n - 4, 2 * n - 6),
                    (n, partition, row))
            require(contribution == part - 2, (n, partition, row))
            row["minimum_selects"] = "part_minus_two"
        else:
            require(i >= 4, (n, partition, i))
            # Independently use the four-unit total loss and delta_i bound.
            require(prefix >= i * (2 * n - i) - 4, (n, partition, row))
            require(part <= 2 * n - 2 * i + 1, (n, partition, row))
            gap = signed - part
            lower = (i - 2) * (2 * n - i) - 4
            require(gap >= lower >= 4, (n, partition, row, gap, lower))
            require(contribution == part, (n, partition, row))
            row["excess_minus_part"] = gap
            row["algebraic_lower_bound_for_gap"] = lower
            row["minimum_selects"] = "whole_part"
        result.append(row)
    require([row["index"] for row in result] == list(range(2, len(partition) + 1, 2)),
            (n, partition))
    return result


def calculate_row(n: int, r: int) -> dict:
    """Recompute R, alpha, both corrections, statistic and defect from scratch."""
    validate_row(n, r)
    mu = target(n, r)
    size = sum(mu)
    R = sum(mu[1::2])
    alpha = alternating_sum(mu)
    eps = int(r % 2 == 0)
    expected_R = n * (n - 1) // 2 - 1 - eps
    expected_alpha = n - 2 + 2 * eps
    require(size == n * n - 4 and mu[0] == 2 * n - 3, (n, r, mu))
    require(R == expected_R, (n, r, R, expected_R))
    require(alpha == expected_alpha == size - 2 * R, (n, r, alpha))
    rows = prefix_rows(n, mu)
    c_prefix = sum(row["contribution"] for row in rows)
    c_simple = max(0, mu[0] + R - (2 * n - 1))
    require(R >= 2 and c_prefix == c_simple == R - 2, (n, r, R, c_prefix, c_simple))
    statistic = alpha + 2 * (R - 2)
    require(statistic == n * n - 8, (n, r, statistic))
    require(size - statistic == 4, (n, r, size, statistic))
    return {"n": n, "r": r, "target": mu, "size": size,
            "even_sum": R, "expected_even_sum": expected_R,
            "alpha": alpha, "expected_alpha": expected_alpha, "epsilon": eps,
            "prefix_rows": rows, "prefix_correction": c_prefix,
            "simple_correction": c_simple, "correction": R - 2,
            "statistic": statistic, "defect": 2}


def word_formula(n: int, r: int) -> str:
    validate_row(n, r)
    if (n, r) == (3, 3):
        return "NNNEEN"
    if r == 3:
        return "NNN" + "EE" + "N" + "EE" + "NE" * (n - 4)
    if r == n:
        return "NNN" + "EEE" + "NE" * (n - 4) + "NN"
    return "NNN" + "EEE" + "NE" * (r - 4) + "NN" + "EE" + "NE" * (n - r - 1)


def path_cells(word: str) -> frozenset[tuple[int, int]]:
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            for i in range(x, capacity):
                cells.add((i, y))
            y += 1
        else:
            require(step == "E" and x < y, (word, step, x, y))
            x += 1
    return frozenset(cells)


def expected_cells(n: int, r: int) -> frozenset[tuple[int, int]]:
    result = frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)})
    require(len(result) == 4, (n, r, result))
    return result


def partition_from_word(n: int, word: str) -> tuple[int, ...]:
    require(len(word) == 2 * n, (n, word))
    ideal = path_cells(word)
    triangle = frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                         if i < j and i + j <= 2 * n - 1)
    require(ideal <= triangle, (n, word, "ideal outside triangle"))
    transformed = frozenset((i, 2 * n - 1 - j) for i, j in triangle - ideal)
    lengths = []
    row_index = 0
    while any(i == row_index for i, _ in transformed):
        row = sorted(j for i, j in transformed if i == row_index)
        require(row == list(range(row_index, row_index + len(row))), (n, word, row))
        lengths.append(len(row))
        row_index += 1
    result = tuple(lengths)
    shifted = frozenset((a, a + c) for a, length in enumerate(result) for c in range(length))
    require(shifted == transformed, (n, word, result))
    return result


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    shifted = frozenset((a, a + c) for a, length in enumerate(partition)
                        for c in range(length))
    triangle = frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                         if i < j and i + j <= 2 * n - 1)
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    require(root_filter <= triangle, (n, partition))
    ideal = triangle - root_filter
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                word.append("E")
                x += 1
            break
        while previous < new_x:
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal, (n, partition, result))
    return result


def existing_correction(n: int, partition: tuple[int, ...], rule: str) -> int:
    require(rule in RULES, rule)
    R = sum(partition[1::2])
    if rule == "simple":
        return max(0, partition[0] + R - (2 * n - 1))
    prefix = 0
    result = 0
    for i, part in enumerate(partition, 1):
        prefix += part
        if i % 2 == 0:
            result += min(part, max(0, prefix - (2 * n - 1)))
    return result


def existing_statistic(n: int, partition: tuple[int, ...], rule: str) -> int:
    return alternating_sum(partition) + 2 * existing_correction(n, partition, rule)


def detailed_record(calculation: dict) -> dict:
    n, r, mu = calculation["n"], calculation["r"], calculation["target"]
    word = word_formula(n, r)
    cells = expected_cells(n, r)
    require(len(path_cells(word)) == 4 and path_cells(word) == cells, (n, r, word))
    require(partition_from_word(n, word) == mu, (n, r, word, mu))
    require(path_from_partition(n, mu) == word, (n, r, mu, word))
    statistics = {}
    for rule in RULES:
        correction = existing_correction(n, mu, rule)
        value = existing_statistic(n, mu, rule)
        require(correction == calculation["correction"], (n, r, rule, correction))
        require(value == calculation["statistic"], (n, r, rule, value))
        statistics[rule] = {"correction": correction, "statistic": value,
                            "size_defect": (calculation["size"] - value) // 2}
    k = r - 2
    return {
        "n": n, "r": r, "target": list(mu), "path_word": word,
        "area": 4, "area_cells": [list(cell) for cell in sorted(cells)],
        "partition_size": calculation["size"],
        "r_parity_loss": calculation["epsilon"],
        "even_position_part_sum": calculation["even_sum"],
        "even_position_part_sum_formula": calculation["expected_even_sum"],
        "alternating_sum": calculation["alpha"],
        "alternating_sum_formula": calculation["expected_alpha"],
        "even_prefix_rows": calculation["prefix_rows"],
        "direct_prefix_correction": calculation["prefix_correction"],
        "direct_simple_correction": calculation["simple_correction"],
        "common_correction_R_minus_2": calculation["correction"],
        "existing_candidate_implementations": statistics,
        "collapsed_statistic": calculation["statistic"],
        "collapsed_size_defect": calculation["defect"],
        "canonical_conditional_layer": k,
        "canonical_conditional_exponent": layer_exponent(n, k),
        "canonical_conditional_defect": layer_defect(n, k),
        "conditional_exponent_is_not_an_actual_target_theorem": True,
    }


def mismatch_reason(n: int) -> str:
    validate_order(n)
    if n == 3:
        return "order_3_support: collapsed exponent 1, required exponent 3"
    if n == 4:
        return "order_4_multiplicity_and_support: 2t^8 versus t^8+t^6"
    require(n >= 5, n)
    return "n>=5_support_above_maximum: n^2-8>n^2-2n"


def order_certificate(n: int, *, detailed: bool = False) -> dict:
    validate_order(n)
    required = required_polynomial(n)
    collapsed = collapsed_polynomial(n)
    displayed_assignments = {
        "canonical": canonical_assignment(n),
        "reversal": reversed_assignment(n),
        "persistent_unanchored_swap": persistent_assignment(n, anchored=False),
        "persistent_anchored_swap": persistent_assignment(n, anchored=True),
    }
    for name, layers in displayed_assignments.items():
        require(assignment_polynomial(n, layers) == required, (n, name, layers))
    records = []
    for r in range(3, n + 1):
        calculation = calculate_row(n, r)
        require(collapsed[calculation["statistic"]] >= 1, (n, r))
        if detailed:
            records.append(detailed_record(calculation))
    required_defects = [layer_defect(n, k) for k in range(1, n - 1)]
    require(required_defects == list(range(n - 2, 2 * n - 4)),
            (n, required_defects))
    require(required != collapsed, (n, required, collapsed))
    if n == 3:
        require(polynomial_terms(required) == [[3, 1]] and
                polynomial_terms(collapsed) == [[1, 1]], n)
    elif n == 4:
        require(polynomial_terms(required) == [[8, 1], [6, 1]] and
                polynomial_terms(collapsed) == [[8, 2]], n)
    else:
        require(n * n - 8 > max(required) == n * n - 2 * n, n)
        require(2 < min(required_defects), n)
    result = {
        "n": n, "diagonal_path_count": n - 2,
        "collapsed_statistic_for_every_r": n * n - 8,
        "collapsed_size_defect_for_every_r": 2,
        "restricted_candidate_polynomial_for_each_rule": polynomial_terms(collapsed),
        "required_diagonal_polynomial_for_every_layer_bijection": polynomial_terms(required),
        "required_size_defects_in_layer_order": required_defects,
        "required_size_defect_range": [n - 2, 2 * n - 5],
        "candidate_polynomials_equal": True,
        "candidate_has_no_r_dependence_on_this_family": True,
        "restricted_candidate_equals_required_polynomial": False,
        "mismatch_reason": mismatch_reason(n),
        "displayed_assignment_polynomials_checked": list(displayed_assignments),
        "all_layer_bijections_follow_from_theorem_123_1_not_from_finite_enumeration": True,
    }
    if detailed:
        require(len(records) == n - 2, n)
        require(len({row["collapsed_statistic"] for row in records}) == 1, n)
        result["records"] = records
    return result


def separation_certificate(n: int) -> dict:
    """Small explicit polynomial comparison, separate from path-level records."""
    order = order_certificate(n)
    return {
        "n": n,
        "collapsed": order["restricted_candidate_polynomial_for_each_rule"],
        "required": order["required_diagonal_polynomial_for_every_layer_bijection"],
        "candidate_defects": [2] * (n - 2),
        "required_defects": order["required_size_defects_in_layer_order"],
        "reason": order["mismatch_reason"],
    }


def build_analysis() -> dict:
    orders = [order_certificate(n, detailed=n <= DETAILED_MAX_ORDER)
              for n in range(3, FORMULA_MAX_ORDER + 1)]
    formula_positions = sum(n - 2 for n in range(3, FORMULA_MAX_ORDER + 1))
    detailed_records = sum(n - 2 for n in range(3, DETAILED_MAX_ORDER + 1))
    require((len(orders), formula_positions, detailed_records) == (98, 4851, 171),
            (len(orders), formula_positions, detailed_records))
    return {
        "metadata": {
            "witness_kind": "area-four-diagonal-correction-collapse-round118-v1",
            "round": 118, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "arbitrary_order_even_sum_and_alternating_sum_proved": True,
            "arbitrary_order_prefix_minimum_selection_proved": True,
            "both_named_candidates_collapse_on_every_diagonal_path": True,
            "constant_candidate_size_defect_proved": True,
            "restricted_polynomial_mismatch_for_every_layer_bijection_proved": True,
            "part_prefix_globally_rehabilitated": False,
            "simple_globally_rehabilitated": False,
            "all_natural_statistics_excluded": False,
            "actual_layer_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "generation": {
            "formula_orders": [3, FORMULA_MAX_ORDER],
            "detailed_path_orders": [3, DETAILED_MAX_ORDER],
            "finite_replay_is_not_general_proof": True,
            "main_build_has_no_saved_target_audit": True,
            "old_candidates_cross_checked_against_their_existing_implementations_only_in_detailed_records": True,
        },
        "definitions": {
            "target": "nu_(n,r)=delta_n-2e1-e2-er, delete a zero part, 3<=r<=n",
            "epsilon": "1 if r is even and 0 if r is odd",
            "R": "sum of parts in even positions after zero deletion",
            "alpha": "sum of odd-positioned parts minus R",
            "R_formula": "R=binom(n,2)-1-epsilon",
            "alpha_formula": "alpha=n-2+2epsilon",
            "part_prefix": "sum over even i of min(mu_i,max(0,prefix_i-(2n-1)))",
            "simple": "max(0,mu_1+R-(2n-1))",
            "common_correction": "R-2",
            "candidate_statistic": "alpha+2(R-2)=n^2-8",
            "candidate_size_defect": "(|nu|-s)/2=2",
            "required_exponent": "s_ell(n,r)=n^2-2n-2(ell_n(r)-1)",
            "required_defect_multiset": "{n-2,...,2n-5}",
            "required_polynomial": "D_n=sum_(k=1)^(n-2)t^(n^2-2n-2(k-1))",
            "restricted_candidate_polynomial": "C_n=(n-2)t^(n^2-8), for each named rule",
        },
        "arbitrary_order_theorems": {
            "even_sum_and_alternating_sum_closed_forms_include_zero_deletion": True,
            "second_even_row_contributes_mu_2_minus_2": True,
            "every_later_retained_even_row_contributes_its_whole_part": True,
            "later_even_row_gap_lower_bound": "(i-2)(2n-i)-4>=4",
            "part_prefix_and_simple_both_equal_R_minus_2": True,
            "both_candidate_statistics_are_independent_of_r_and_equal_n_squared_minus_8": True,
            "candidate_size_defect_is_constantly_two": True,
            "order_3_mismatch_is_support": True,
            "order_4_mismatch_is_multiplicity_and_support": True,
            "orders_at_least_5_mismatch_is_above_required_support": True,
            "mismatch_covers_every_layer_bijection_by_theorem_123_1": True,
        },
        "orders": orders,
        "low_order_separation": [separation_certificate(n) for n in (3, 4, 5)],
        "summary": {
            "formula_orders": len(orders), "formula_target_positions": formula_positions,
            "detailed_orders": DETAILED_MAX_ORDER - 2,
            "detailed_path_records": detailed_records,
            "existing_candidate_rule_checks": 2 * detailed_records,
            "named_rules": list(RULES),
            "collapsed_exponent_formula": "n^2-8",
            "collapsed_size_defect": 2,
            "required_defect_formula": "n-2,...,2n-5",
            "all_three_order_ranges_mismatch": True,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
    }



def replay(path: Path, expected_hash: str | None = None) -> dict:
    raw_text = path.read_text(encoding="utf-8")
    actual_hash = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()
    if expected_hash is not None:
        require(actual_hash == expected_hash, (actual_hash, expected_hash))
    raw = json.loads(raw_text)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field-level independent replay mismatch")
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, separators=(",", ":")) + "\n"
    require(raw_text == rebuilt_text, "byte-level independent replay mismatch")
    return {
        "witness": str(path), "sha256": actual_hash,
        "field_identical": True, "byte_identical": True,
        "formula_target_positions": rebuilt["summary"]["formula_target_positions"],
        "detailed_path_records": rebuilt["summary"]["detailed_path_records"],
        "existing_candidate_rule_checks": rebuilt["summary"]["existing_candidate_rule_checks"],
        "project_module_imported": False, "target_file_read": False,
        "solver_used": False, "writes_files": False,
        "actual_target_assignment_identified": False,
        "original_problem_solved": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    try:
        result = replay(Path(args.witness), args.sha256)
    except (OSError, ValueError) as exc:
        print(f"replay failed: {exc}", file=sys.stderr)
        raise SystemExit(1) from exc
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
