#!/usr/bin/env python3
"""Round 127: rectangular integration on the actual triangular age domains.

At fixed age a, the overflow coordinates form D_a={(i,j): i>=r, j>i},
where r=max(2,a).  Every integer-valued H on D_a has a unique normalized
first-row/diagonal decomposition H=A+B+M.  The interaction M is an anchored
mixed rectangle, so zero rectangular defects on the actual domain imply
additive separation.  Unit-square defects integrate to the same interaction.

The explicit target-free rule M_0=(i-r)(j-i-1) has unit defect one and is
therefore genuinely nonseparable.  It is an algebraic example only: it neither
fits nor identifies a saved target and is not a natural area partner.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
from collections import defaultdict
from collections.abc import Callable
from pathlib import Path

from typeb.rowmotion import area_four_overflow_register_separability as aors

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区三角域积分.json"
FORMULA_MAX_ORDER = 100
DIRECT_MAX_ORDER = 12
MOTIONS = ("i", "j", "gap")
HFunction = Callable[[int, int, int], int]


class VerificationError(ValueError):
    """A domain, normal-form, rectangle, path, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 4, n)


def anchor(age: int) -> int:
    require(type(age) is int and age >= 0, age)
    return max(2, age)


def validate_domain(i: int, j: int, age: int) -> None:
    require(type(i) is int and type(j) is int and type(age) is int,
            (i, j, age))
    require(age >= 0 and i >= anchor(age) and j > i, (i, j, age))


def evaluate(H: HFunction, i: int, j: int, age: int) -> int:
    validate_domain(i, j, age)
    value = H(i, j, age)
    require(type(value) is int, (i, j, age, value))
    return value


def rectangle_defect(H: HFunction, i: int, j: int,
                     other_i: int, other_j: int, age: int) -> int:
    """Evaluate R_{i,i';j,j'}H(a), with all corners on the actual domain."""
    require(i < other_i and j < other_j, (i, j, other_i, other_j))
    values = [evaluate(H, x, y, age) for x, y in
              ((i, j), (other_i, j), (i, other_j), (other_i, other_j))]
    return values[0] - values[1] - values[2] + values[3]


def unit_defect(H: HFunction, i: int, j: int, age: int) -> int:
    """One unit square; j>=i+2 is implied by validity of (i+1,j)."""
    return rectangle_defect(H, i, j, i + 1, j + 1, age)


def canonical_decomposition(H: HFunction, i: int, j: int, age: int) -> dict:
    """Unique first-row/diagonal normal form H=A+B+M on D_age."""
    r = anchor(age)
    value = evaluate(H, i, j, age)
    diagonal = evaluate(H, i, i + 1, age)
    anchor_at_diagonal = evaluate(H, r, i + 1, age)
    first_row = evaluate(H, r, j, age)
    A = diagonal - anchor_at_diagonal
    B = first_row
    M = value - A - B
    require(A + B + M == value, (i, j, age, A, B, M, value))
    if i == r:
        require(A == 0 and M == 0, (i, j, age, A, M))
    if j == i + 1:
        require(M == 0, (i, j, age, M))
    if i > r and j > i + 1:
        anchored = rectangle_defect(H, r, i + 1, i, j, age)
        require(M == anchored, (i, j, age, M, anchored))
    return {"anchor": r, "A": A, "B": B, "M": M, "H": value}


def demo_separable(i: int, j: int, age: int) -> int:
    """A target-free zero-defect demonstration, written without normalization."""
    validate_domain(i, j, age)
    return i + 2 * j - 2 * age


def demo_interaction(i: int, j: int, age: int) -> int:
    """Normalized interaction with every legal unit-square defect equal to one."""
    validate_domain(i, j, age)
    return (i - anchor(age)) * (j - i - 1)


def demo_mixed(i: int, j: int, age: int) -> int:
    """A generic normal-form demonstration with separable and mixed parts."""
    return demo_separable(i, j, age) + demo_interaction(i, j, age)


def candidate_layer(n: int, i: int, j: int, H: HFunction) -> int:
    row = aors.overflow_coordinates(n, i, j)
    require(n == j + row["age"] + 1, (n, i, j, row))
    return i + j - evaluate(H, i, j, row["age"])


def direct_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "overflow_pair_count", "ages", "register_values")}


def normal_form_certificate() -> dict:
    """Finite replay of the arbitrary-order normal form on 84281 positions."""
    formula_positions = 0
    separable_positions = 0
    mixed_positions = 0
    nonzero_interactions = 0
    interaction_unit_cell_sum = 0
    examples = []
    wanted = {(4, 2, 3), (7, 3, 6), (9, 4, 5), (12, 7, 10)}
    for n in range(4, FORMULA_MAX_ORDER + 1):
        for row in aors.overflow_records(n):
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            require(i >= anchor(age) and j > i and n == j + age + 1,
                    (n, i, j, age))
            separable = canonical_decomposition(demo_separable, i, j, age)
            mixed = canonical_decomposition(demo_mixed, i, j, age)
            interaction = demo_interaction(i, j, age)
            require(separable["M"] == 0 and
                    separable["A"] + separable["B"] == demo_separable(i, j, age),
                    (n, i, j, age, separable))
            require(mixed["M"] == interaction and
                    mixed["A"] + mixed["B"] + mixed["M"] == demo_mixed(i, j, age),
                    (n, i, j, age, mixed))
            formula_positions += 1
            separable_positions += 1
            mixed_positions += 1
            nonzero_interactions += interaction != 0
            interaction_unit_cell_sum += interaction
            if (n, i, j) in wanted:
                examples.append({"n": n, "pair_i": i, "pair_j": j, "age": age,
                                 "separable_normal_form": separable,
                                 "mixed_normal_form": mixed,
                                 "interaction_value": interaction})
    require((formula_positions, separable_positions, mixed_positions) ==
            (84281, 84281, 84281),
            (formula_positions, separable_positions, mixed_positions))
    require(nonzero_interactions == 79337 and
            interaction_unit_cell_sum == 40148200,
            (nonzero_interactions, interaction_unit_cell_sum))
    require(len(examples) == len(wanted), examples)
    return {
        "actual_domain": "D(a)={(i,j): i>=max(2,a), j>i}; n=j+a+1",
        "normal_form": (
            "A(i,a)=H(i,i+1,a)-H(r,i+1,a); B(j,a)=H(r,j,a); "
            "M(i,j,a)=H(i,j,a)-A(i,a)-B(j,a), r=max(2,a)"
        ),
        "normalization": "A(r,a)=0; M(r,j,a)=0; M(i,i+1,a)=0",
        "anchored_rectangle": (
            "M(i,j,a)=R_{r,i;i+1,j}H(a) for i>r and j>i+1"
        ),
        "normal_form_is_unique_under_the_stated_normalization": True,
        "zero_defect_converse_on_actual_domain_proved": True,
        "formula_positions_checked": formula_positions,
        "zero_defect_separable_reconstructions": separable_positions,
        "mixed_reconstructions": mixed_positions,
        "positions_with_nonzero_demo_interaction": nonzero_interactions,
        "interaction_unit_cell_sum": interaction_unit_cell_sum,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "examples": examples,
        "saved_target_read": False,
    }


def unit_square_certificate(direct_orders: list[dict]) -> dict:
    """Check unit defects through order 100 and explicit direct telescoping."""
    point_orders: dict[tuple[int, int, int], int] = {}
    for n in range(4, FORMULA_MAX_ORDER + 1):
        for row in aors.overflow_records(n):
            key = (row["pair_i"], row["pair_j"], row["age"])
            require(key not in point_orders, (key, "duplicate fixed-age point"))
            point_orders[key] = n
    unit_squares = []
    for i, j, age in sorted(point_orders):
        corners = ((i, j, age), (i + 1, j, age),
                   (i, j + 1, age), (i + 1, j + 1, age))
        if all(corner in point_orders for corner in corners):
            unit_squares.append((i, j, age))
    examples = []
    for i, j, age in unit_squares:
        separable = unit_defect(demo_separable, i, j, age)
        mixed = unit_defect(demo_mixed, i, j, age)
        require(separable == 0 and mixed == 1,
                (i, j, age, separable, mixed))
        if len(examples) < 3:
            corners = ((i, j), (i + 1, j), (i, j + 1), (i + 1, j + 1))
            examples.append({"age": age,
                             "corners_n_i_j": [[point_orders[x, y, age], x, y]
                                               for x, y in corners],
                             "separable_defect": separable,
                             "mixed_defect": mixed})
    require(len(unit_squares) == 79337, len(unit_squares))

    direct_positions = 0
    direct_unit_evaluations = 0
    for order in direct_orders:
        n = order["n"]
        for row in order["records"]:
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            normal = canonical_decomposition(demo_mixed, i, j, age)
            total = 0
            r = anchor(age)
            if i > r and j > i + 1:
                for u in range(r, i):
                    for v in range(i + 1, j):
                        defect = unit_defect(demo_mixed, u, v, age)
                        require(defect == 1, (n, i, j, age, u, v, defect))
                        total += defect
                        direct_unit_evaluations += 1
            require(total == normal["M"] == demo_interaction(i, j, age),
                    (n, i, j, age, total, normal))
            direct_positions += 1
    require((direct_positions, direct_unit_evaluations) == (131, 422),
            (direct_positions, direct_unit_evaluations))
    return {
        "unit_defect": (
            "delta(u,v,a)=H(u,v,a)-H(u+1,v,a)-H(u,v+1,a)+H(u+1,v+1,a)"
        ),
        "telescoping": (
            "M(i,j,a)=sum_{u=r}^{i-1} sum_{v=i+1}^{j-1} delta(u,v,a), "
            "r=max(2,a), i>r, j>i+1"
        ),
        "demo_separable_unit_defects_are_zero": True,
        "demo_mixed_unit_defects_are_one": True,
        "formula_unit_squares_checked": len(unit_squares),
        "direct_telescoping_positions_checked": direct_positions,
        "direct_unit_defect_evaluations": direct_unit_evaluations,
        "examples": examples,
        "finite_replay_is_not_the_arbitrary_order_proof": True,
        "saved_target_read": False,
    }


def rectangle_certificate(direct_orders: list[dict]) -> dict:
    """Enumerate every direct actual fixed-age rectangle for both demos."""
    points: dict[int, dict[tuple[int, int], dict]] = defaultdict(dict)
    for order in direct_orders:
        for row in order["records"]:
            i, j, age = row["pair_i"], row["pair_j"], row["age"]
            require((i, j) not in points[age], (i, j, age, "duplicate point"))
            points[age][i, j] = row
    rectangle_count = 0
    positive_defects = 0
    defect_sum = 0
    examples = []
    for age in sorted(points):
        points_at_age = points[age]
        xs = sorted({i for i, _ in points_at_age})
        ys = sorted({j for _, j in points_at_age})
        for i, other_i in itertools.combinations(xs, 2):
            for j, other_j in itertools.combinations(ys, 2):
                corners = ((i, j), (other_i, j), (i, other_j), (other_i, other_j))
                if not all(corner in points_at_age for corner in corners):
                    continue
                separable = rectangle_defect(demo_separable, i, j,
                                             other_i, other_j, age)
                mixed = rectangle_defect(demo_mixed, i, j,
                                         other_i, other_j, age)
                expected = (other_i - i) * (other_j - j)
                require(separable == 0 and mixed == expected > 0,
                        (age, corners, separable, mixed, expected))
                rectangle_count += 1
                positive_defects += mixed > 0
                defect_sum += mixed
                if len(examples) < 3:
                    examples.append({
                        "age": age,
                        "corners_n_i_j": [[points_at_age[corner]["n"], *corner]
                                          for corner in corners],
                        "separable_defect": separable,
                        "mixed_defect": mixed,
                        "product_formula": expected,
                    })
    require((rectangle_count, positive_defects, defect_sum) == (422, 422, 1625),
            (rectangle_count, positive_defects, defect_sum))
    return {
        "actual_fixed_age_rectangles_checked": rectangle_count,
        "zero_defects_for_separable_demo": rectangle_count,
        "positive_defects_for_mixed_demo": positive_defects,
        "mixed_defect_sum": defect_sum,
        "mixed_rectangle_formula": (
            "R_{i,i';j,j'}(A+B+M_0)(a)=(i'-i)(j'-j)"
        ),
        "nonseparability_is_explicit_and_target_free": True,
        "nonzero_defect_assigns_no_target_layer": True,
        "examples": examples,
        "saved_target_read": False,
    }


def actual_record(n: int, i: int, j: int) -> dict:
    rows = aors.overflow_records(n, direct=True)
    matches = [row for row in rows if (row["pair_i"], row["pair_j"]) == (i, j)]
    require(len(matches) == 1, (n, i, j, len(matches)))
    return matches[0]


def translation_numeric_certificate() -> dict:
    """Instantiate the nonseparable rule and its three actual translations."""
    n, i, j = 7, 3, 6
    start = aors.overflow_coordinates(n, i, j)
    age = start["age"]
    r = anchor(age)
    require((age, r) == (0, 2), (age, r))
    start_H = evaluate(demo_interaction, i, j, age)
    start_layer = candidate_layer(n, i, j, demo_interaction)
    start_word = actual_record(n, i, j)["path_word"]
    rows = []
    for motion in MOTIONS:
        if motion == "i":
            end_n, end_i, end_j = n + 1, i, j + 1
            expected = 1 - (i - r)
            formula = "1-(i-r)"
        elif motion == "j":
            require(i + 1 < j, (n, i, j))
            end_n, end_i, end_j = n, i + 1, j
            expected = 2 * i - j - r + 3
            formula = "2*i-j-r+3"
        else:
            end_n, end_i, end_j = n + 1, i + 1, j + 1
            expected = 3 - j + i
            formula = "3-j+i"
        end = aors.overflow_coordinates(end_n, end_i, end_j)
        require(end["age"] == age, (motion, start, end))
        end_H = evaluate(demo_interaction, end_i, end_j, age)
        end_layer = candidate_layer(end_n, end_i, end_j, demo_interaction)
        shift = end_layer - start_layer
        require(shift == expected, (motion, start_layer, end_layer, expected))
        end_word = actual_record(end_n, end_i, end_j)["path_word"]
        rows.append({
            "motion": motion, "start_n_i_j": [n, i, j],
            "end_n_i_j": [end_n, end_i, end_j], "age": age, "anchor": r,
            "start_H": start_H, "end_H": end_H,
            "start_layer": start_layer, "end_layer": end_layer,
            "candidate_layer_shift": shift, "symbolic_shift": formula,
            "start_word": start_word, "end_word": end_word,
            "actual_start_and_end_paths_checked": True,
        })
    require(start_H == 2 and start_layer == 7 and
            [row["candidate_layer_shift"] for row in rows] == [0, 1, 0], rows)
    return {
        "rule": "H=M_0(i,j,a)=(i-r)(j-i-1), r=max(2,a); k=i+j-H",
        "start_n_i_j": [n, i, j], "age": age,
        "records": rows,
        "numeric_candidate_layer_shifts": [0, 1, 0],
        "rule_is_not_a_natural_area_partner": True,
        "rule_does_not_fit_or_identify_a_saved_target": True,
        "saved_target_read": False,
    }


def build_analysis() -> dict:
    """Build only target-free algebra and actual-path replay data."""
    formula = [aors.formula_order_certificate(n)
               for n in range(4, FORMULA_MAX_ORDER + 1)]
    direct = [aors.direct_order_certificate(n)
              for n in range(4, DIRECT_MAX_ORDER + 1)]
    for formula_row, direct_row in zip(formula, direct):
        require(direct_signature(formula_row) == direct_signature(direct_row),
                (direct_row["n"], "formula/direct domain census"))
    formula_positions = sum(row["overflow_pair_count"] for row in formula)
    direct_positions = sum(row["overflow_pair_count"] for row in direct)
    require((formula_positions, direct_positions) == (84281, 131),
            (formula_positions, direct_positions))
    normal = normal_form_certificate()
    units = unit_square_certificate(direct)
    rectangles = rectangle_certificate(direct)
    numeric = translation_numeric_certificate()
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-triangular-integrability-round127-v1",
            "round": 127, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "actual_fixed_age_triangular_domain_proved": True,
            "first_row_diagonal_normal_form_proved": True,
            "normal_form_uniqueness_proved": True,
            "zero_defect_converse_on_actual_domain_proved": True,
            "unit_square_telescoping_proved": True,
            "nonzero_mixed_rectangle_rule_constructed": True,
            "arbitrary_order_nonseparable_algebraic_rule_constructed": True,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "formula_position_orders": [4, FORMULA_MAX_ORDER],
            "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
            "main_build_has_no_saved_target_audit": True,
            "finite_replay_is_not_the_arbitrary_order_proof": True,
        },
        "definitions": {
            "age": "a=n-j-1",
            "anchor": "r(a)=max(2,a)",
            "actual_fixed_age_domain": "D(a)={(i,j): i>=r(a), j>i}; n=j+a+1",
            "general_rule": "k=i+j-H(i,j,a), H arbitrary integer-valued on D(a)",
            "normal_form_A": "A_H(i,a)=H(i,i+1,a)-H(r,i+1,a)",
            "normal_form_B": "B_H(j,a)=H(r,j,a)",
            "normal_form_M": "M_H(i,j,a)=H(i,j,a)-A_H(i,a)-B_H(j,a)",
            "normalization": "A_H(r,a)=0; M_H(r,j,a)=0; M_H(i,i+1,a)=0",
            "anchored_interaction": "M_H(i,j,a)=R_{r,i;i+1,j}H(a)",
            "unit_square_defect": (
                "delta_H(u,v,a)=H(u,v,a)-H(u+1,v,a)-H(u,v+1,a)+H(u+1,v+1,a)"
            ),
            "unit_square_telescoping": (
                "M_H(i,j,a)=sum_{u=r}^{i-1} sum_{v=i+1}^{j-1} delta_H(u,v,a)"
            ),
            "zero_defect_consequence": "M_H=0 and H=A_H+B_H on the actual domain",
            "separable_demo": "S(i,j,a)=i+2j-2a",
            "interaction_demo": "M_0(i,j,a)=(i-r)(j-i-1)",
            "mixed_demo": "H_0=S+M_0",
            "mixed_demo_rectangle_defect": "R(H_0)=(i'-i)(j'-j)",
            "interaction_i_translation": "Delta k=1-(i-r)",
            "interaction_j_translation": "Delta k=2i-j-r+3",
            "interaction_gap_translation": "Delta k=3-j+i",
        },
        "arbitrary_order_theorems": {
            "actual_fixed_age_domain_is_the_stated_shifted_triangle": True,
            "every_H_has_the_normalized_first_row_diagonal_decomposition": True,
            "the_normalized_decomposition_is_unique": True,
            "zero_mixed_rectangles_on_the_actual_domain_imply_additive_separation": True,
            "the_interaction_is_the_sum_of_unit_square_defects": True,
            "an_explicit_nonzero_mixed_rule_exists_at_every_age": True,
            "joint_reading_is_not_equated_with_nonseparability": True,
            "nonzero_mixed_rectangles_do_not_imply_a_natural_or_target_fitting_rule": True,
            "actual_target_assignment_follows": False,
        },
        "formula_orders": formula,
        "direct_orders": direct,
        "normal_form_certificate": normal,
        "unit_square_certificate": units,
        "rectangle_certificate": rectangles,
        "translation_numeric_certificate": numeric,
        "summary": {
            "formula_orders": len(formula),
            "formula_overflow_positions": formula_positions,
            "direct_orders": len(direct),
            "direct_overflow_paths": direct_positions,
            "zero_defect_separable_reconstructions": normal[
                "zero_defect_separable_reconstructions"],
            "mixed_reconstructions": normal["mixed_reconstructions"],
            "formula_positions_with_nonzero_demo_interaction": normal[
                "positions_with_nonzero_demo_interaction"],
            "interaction_unit_cell_sum": normal["interaction_unit_cell_sum"],
            "formula_unit_squares_checked": units["formula_unit_squares_checked"],
            "direct_telescoping_positions_checked": units[
                "direct_telescoping_positions_checked"],
            "direct_unit_defect_evaluations": units["direct_unit_defect_evaluations"],
            "actual_fixed_age_rectangles": rectangles[
                "actual_fixed_age_rectangles_checked"],
            "positive_mixed_rectangle_defects": rectangles[
                "positive_defects_for_mixed_demo"],
            "mixed_rectangle_defect_sum": rectangles["mixed_defect_sum"],
            "numeric_candidate_layer_shifts": numeric[
                "numeric_candidate_layer_shifts"],
            "zero_defect_converse_on_actual_domain_proved": True,
            "nonzero_mixed_rectangle_rule_constructed": True,
            "arbitrary_order_saved_target_completion_constructed": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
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
    text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
                      "summary": result["summary"]}, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
