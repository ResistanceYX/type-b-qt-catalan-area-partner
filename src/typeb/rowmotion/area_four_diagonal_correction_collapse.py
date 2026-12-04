#!/usr/bin/env python3
"""Round 118: exact collapse of two old corrections on diagonal targets.

On nu_(n,r)=delta_n-2e_1-e_2-e_r, let R be the sum of even-positioned
parts and alpha the alternating sum.  Then R=binom(n,2)-1-eps and
alpha=n-2+2eps, where eps=1 exactly for even r.  Both the part_prefix and
simple corrections equal R-2, so both corrected statistics equal n^2-8
and have size defect 2, independently of r.

Their diagonal restriction is therefore (n-2)t^(n^2-8).  It never equals
D_n=sum_(k=1)^(n-2)t^(n^2-2n-2(k-1)), whose required defects are
n-2,...,2n-5.  The mismatch covers every layer bijection by theorem 123.1.
This is a diagonal-subfamily obstruction for two already globally excluded
candidates, not a general impossibility theorem and not an identification
of actual target exponents.  The build reads no saved target and no solver.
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
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四对角修正坍缩.json"
DETAILED_MAX_ORDER = 20
FORMULA_MAX_ORDER = 100
RULES = ("part_prefix", "simple")


class VerificationError(ValueError):
    """A diagonal closed form, candidate, path, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def validate_row(n: int, r: int) -> None:
    validate_order(n)
    require(type(r) is int and 3 <= r <= n, (n, r))


def required_polynomial(n: int) -> Counter[int]:
    """The assignment-independent diagonal polynomial from theorem 123.1."""
    validate_order(n)
    result = Counter(adi.layer_exponent(n, k) for k in range(1, n - 1))
    require(len(result) == n - 2 and set(result.values()) == {1}, (n, result))
    return result


def collapsed_polynomial(n: int) -> Counter[int]:
    validate_order(n)
    return Counter({n * n - 8: n - 2})


def polynomial_terms(poly: Counter[int]) -> list[list[int]]:
    return [[exponent, poly[exponent]] for exponent in sorted(poly, reverse=True)]


def prefix_rows(n: int, target: Partition) -> list[dict]:
    """Replay every even-row minimum in the part_prefix correction."""
    threshold = 2 * n - 1
    prefix = 0
    rows = []
    for i, part in enumerate(target, 1):
        prefix += part
        if i % 2:
            continue
        signed_excess = prefix - threshold
        capped_excess = max(0, signed_excess)
        contribution = min(part, capped_excess)
        row = {
            "index": i, "part": part, "prefix": prefix,
            "signed_excess": signed_excess, "capped_excess": capped_excess,
            "contribution": contribution,
        }
        if i == 2:
            require(prefix == 4 * n - 7 and part == 2 * n - 4,
                    (n, target, "second-row closed form"))
            require(signed_excess == 2 * n - 6 >= 0, (n, target))
            require(contribution == part - 2 == 2 * n - 6,
                    (n, target, "second-row minimum"))
            row["minimum_selects"] = "part_minus_two"
        else:
            require(i >= 4, (n, target, i))
            # The last zero part, when present, has already been deleted.
            # Prefix losses are at most four and part<=delta_i.
            require(prefix >= i * (2 * n - i) - 4, (n, target, i, prefix))
            require(part <= 2 * n - 2 * i + 1, (n, target, i, part))
            gap = signed_excess - part
            lower_bound = (i - 2) * (2 * n - i) - 4
            require(gap >= lower_bound >= 4, (n, target, i, gap, lower_bound))
            require(contribution == part, (n, target, i, contribution, part))
            row["excess_minus_part"] = gap
            row["algebraic_lower_bound_for_gap"] = lower_bound
            row["minimum_selects"] = "whole_part"
        rows.append(row)
    require([row["index"] for row in rows] == list(range(2, len(target) + 1, 2)),
            (n, target, "even-row replay"))
    return rows


def calculate_row(n: int, r: int) -> dict:
    """Target-free direct calculation used at every finite formula position."""
    validate_row(n, r)
    target = asf.j2_target(n, r)
    size = sum(target)
    require(size == n * n - 4 and target[0] == 2 * n - 3, (n, r, target))
    even_sum = sum(target[1::2])
    alpha = haa.alternating_sum(target)
    epsilon = int(r % 2 == 0)
    expected_even_sum = n * (n - 1) // 2 - 1 - epsilon
    expected_alpha = n - 2 + 2 * epsilon
    require(even_sum == expected_even_sum, (n, r, even_sum, expected_even_sum))
    require(alpha == expected_alpha == size - 2 * even_sum,
            (n, r, alpha, expected_alpha, size, even_sum))
    rows = prefix_rows(n, target)
    prefix = sum(row["contribution"] for row in rows)
    simple = max(0, target[0] + even_sum - (2 * n - 1))
    require(even_sum >= 2 and simple == even_sum - 2, (n, r, even_sum, simple))
    require(prefix == simple == even_sum - 2, (n, r, prefix, simple, even_sum))
    statistic = alpha + 2 * (even_sum - 2)
    require(statistic == n * n - 8, (n, r, statistic))
    require((size - statistic) // 2 == 2 and (size - statistic) % 2 == 0,
            (n, r, "candidate defect"))
    return {
        "n": n, "r": r, "target": target, "size": size,
        "even_sum": even_sum, "expected_even_sum": expected_even_sum,
        "alpha": alpha, "expected_alpha": expected_alpha,
        "epsilon": epsilon, "prefix_rows": rows,
        "prefix_correction": prefix, "simple_correction": simple,
        "correction": even_sum - 2, "statistic": statistic, "defect": 2,
    }


def detailed_record(calculation: dict) -> dict:
    """Add the actual path and cross-check the two pre-existing implementations."""
    n, r, target = calculation["n"], calculation["r"], calculation["target"]
    word = adl.closed_word(n, r)
    cells = adl.area_cells(n, r)
    require(research.area(word) == 4 and research.path_cells(word) == cells,
            (n, r, word, "path area"))
    require(gsp.root_filter_partition(n, word) == target,
            (n, r, word, target, "path-to-partition"))
    require(gsp.path_from_partition(n, target) == word,
            (n, r, target, word, "partition-to-path"))
    statistics = {}
    for rule in RULES:
        correction = bco.correction(n, target, rule)
        value = bco.corrected_statistic(n, target, rule)
        require(correction == calculation["correction"], (n, r, rule, correction))
        require(value == calculation["statistic"], (n, r, rule, value))
        statistics[rule] = {"correction": correction, "statistic": value,
                            "size_defect": (calculation["size"] - value) // 2}
    k = r - 2
    return {
        "n": n, "r": r, "target": list(target), "path_word": word,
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
        "canonical_conditional_exponent": adi.layer_exponent(n, k),
        "canonical_conditional_defect": adi.layer_defect(n, k),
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
        "canonical": adi.canonical_assignment(n),
        "reversal": adi.reversed_assignment(n),
        "persistent_unanchored_swap": adi.persistent_assignment(n, anchored=False),
        "persistent_anchored_swap": adi.persistent_assignment(n, anchored=True),
    }
    for name, layers in displayed_assignments.items():
        require(adi.diagonal_polynomial(n, layers) == required, (n, name, layers))
    records = []
    for r in range(3, n + 1):
        calculation = calculate_row(n, r)
        require(collapsed[calculation["statistic"]] >= 1, (n, r))
        if detailed:
            records.append(detailed_record(calculation))
    required_defects = [adi.layer_defect(n, k) for k in range(1, n - 1)]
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
    args = parser.parse_args()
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
