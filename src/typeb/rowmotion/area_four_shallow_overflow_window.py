#!/usr/bin/env python3
"""Round 121: closed shallow-pair words and their finite overflow windows.

A shallow pair (i,j) first occurs at order j+1.  If W is its birth word, then
its word at age a=n-j-1 is W for a=0 and W EE (NE)^(a-1) for a>=1.  These are
actual paths with the same four area cells.  The pair is outside the stable
range exactly for 0<=a<=i, equivalently for j+1<=n<=i+j+1; its overflow margin
is m=i+j-n+2=i+1-a.  Consequently any n-independent fixed-cell reading which
returns i+j throughout the stable range is forced to return i+j everywhere.

The main construction reads no saved targets and uses no solver.  A separate
audit computes residual capacities and gives finite falsifications of uniform
fixed-coordinate, margin-only, and age-only repair classes.  Nonnegative
residual capacities are not an individual assignment or a natural statistic.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_deep_rank_geometry as adrg
from typeb.rowmotion import area_four_local_row_geometry as alg
from typeb.rowmotion import area_four_recursive_lift as afl
from typeb.rowmotion import area_four_residual_origin as aro
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import global_strict_partition as gsp

Partition = tuple[int, ...]
Cell = tuple[int, int]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四浅层越区窗口.json"
DEFAULT_TARGETS = ROOT / "data" / "polynomials.json"
DIRECT_MAX_ORDER = 12
FORMULA_MAX_ORDER = 100
SUFFIX_MAX_ORDER = 7


class VerificationError(ValueError):
    """A closed-word, overflow-window, census, audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def validate_pair(i: int, j: int) -> None:
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))


def pair_cells(i: int, j: int) -> frozenset[Cell]:
    validate_pair(i, j)
    return frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)})


def birth_prefix(i: int) -> str:
    require(type(i) is int and i >= 2, i)
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"


def birth_word(i: int, j: int) -> str:
    """Closed birth word at n=j+1, obtained directly from the four area cells."""
    validate_pair(i, j)
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        return prefix + "EN"
    return prefix + "EEN" + "EN" * (gap - 1) + "N"


def shallow_pair_word(i: int, j: int, age: int) -> str:
    """Actual word at n=j+1+age; every nonnegative age is allowed."""
    validate_pair(i, j)
    require(type(age) is int and age >= 0, (i, j, age))
    birth = birth_word(i, j)
    if age == 0:
        return birth
    return birth + "EE" + "NE" * (age - 1)


def pair_coordinates(n: int, i: int, j: int) -> dict:
    validate_order(n)
    validate_pair(i, j)
    require(j <= n - 1, (n, i, j))
    age = n - j - 1
    margin = i + j - n + 2
    stable = i + j <= n - 2
    overflow = not stable
    require(age >= 0 and overflow == (0 <= age <= i) and
            overflow == (margin >= 1) and margin == i + 1 - age,
            (n, i, j, age, margin, stable))
    require(stable == (age >= i + 1), (n, i, j))
    return {"n": n, "pair_i": i, "pair_j": j, "age": age,
            "overflow_margin": margin, "stable": stable, "overflow": overflow,
            "birth_order": j + 1, "last_overflow_order": i + j + 1,
            "first_stable_order": i + j + 2,
            "overflow_window_length": i + 1,
            "naive_layer": i + j,
            "naive_exponent": alg.joint_exponent(n, i + j)}


def stable_pair_count(n: int) -> int:
    validate_order(n)
    return max(n - 5, 0) ** 2 // 4


def overflow_pair_count(n: int) -> int:
    validate_order(n)
    return math.comb(n - 2, 2) - stable_pair_count(n)


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def polynomial_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values, reverse=True) if values[key]]


def suffix_certificate(max_order: int = SUFFIX_MAX_ORDER) -> dict:
    """Finite replay of the arbitrary-order height-two EE and height-zero NE lemma."""
    require(type(max_order) is int and 1 <= max_order <= SUFFIX_MAX_ORDER, max_order)
    height_two = height_zero = 0
    for n in range(1, max_order + 1):
        for word in research.enumerate_paths(n):
            height = word.count("N") - word.count("E")
            if height == 2:
                lifted = word + "EE"
                gsp.validate_word(n + 1, lifted)
                require(research.path_cells(lifted) == research.path_cells(word),
                        (n, word, "EE cells"))
                height_two += 1
            if height == 0:
                lifted = word + "NE"
                gsp.validate_word(n + 1, lifted)
                require(research.path_cells(lifted) == research.path_cells(word),
                        (n, word, "NE cells"))
                height_zero += 1
    return {"path_orders": [1, max_order],
            "height_two_EE_lifts_checked": height_two,
            "height_zero_NE_lifts_checked": height_zero,
            "area_cells_preserved_in_every_check": True,
            "finite_replay_is_not_the_arbitrary_order_proof": True}


def pair_census(n: int, *, direct: bool = False, include_records: bool = False) -> dict:
    """Replay every shallow-pair coordinate; direct mode also checks actual paths."""
    validate_order(n)
    require(n <= FORMULA_MAX_ORDER and not include_records or direct, (n, direct))
    require(not direct or n <= DIRECT_MAX_ORDER, n)
    stable_layers: Counter[int] = Counter()
    overflow_margins: Counter[int] = Counter()
    overflow_ages: Counter[int] = Counter()
    records = []
    total = stable = overflow = 0
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            coordinates = pair_coordinates(n, i, j)
            total += 1
            if coordinates["stable"]:
                stable += 1
                stable_layers[i + j] += 1
            else:
                overflow += 1
                overflow_margins[coordinates["overflow_margin"]] += 1
                overflow_ages[coordinates["age"]] += 1
            if direct or include_records:
                age = coordinates["age"]
                word = shallow_pair_word(i, j, age)
                target = asf.cross_pair_target(n, i, j)
                cells = pair_cells(i, j)
                require(len(word) == 2 * n and research.area(word) == 4 and
                        research.path_cells(word) == cells and
                        gsp.path_from_partition(n, target) == word and
                        gsp.root_filter_partition(n, word) == target,
                        (n, i, j, word, target, cells))
                decoded = adrg.decode_word(word)
                require(decoded["kind"] == "shallow_pair" and
                        (decoded["pair_i"], decoded["pair_j"]) == (i, j) and
                        decoded["layer"] == i + j and
                        decoded["in_stable_range"] == coordinates["stable"],
                        (n, i, j, decoded))
                if age == 0:
                    require(word == birth_word(i, j) and
                            word.count("N") - word.count("E") == 2,
                            (n, i, j, "birth height"))
                else:
                    previous = shallow_pair_word(i, j, age - 1)
                    suffix = "EE" if age == 1 else "NE"
                    require(word == previous + suffix and
                            research.path_cells(previous) == cells,
                            (n, i, j, age, "suffix"))
                if include_records:
                    records.append({**coordinates, "path_word": word,
                                    "target": list(target),
                                    "area_cells": [list(cell) for cell in sorted(cells)]})
    require((total, stable, overflow) ==
            (math.comb(n - 2, 2), stable_pair_count(n), overflow_pair_count(n)),
            (n, total, stable, overflow))
    require(stable == len(asf.stable_pairs(n)), (n, stable))
    for k in range(1, n - 1):
        require(stable_layers[k] == asf.pair_fan_value(k),
                (n, k, stable_layers[k], asf.pair_fan_value(k)))
    result = {
        "n": n, "total_shallow_pairs": total,
        "stable_pair_count": stable, "overflow_pair_count": overflow,
        "stable_count_closed_form": "floor(max(n-5,0)^2/4)",
        "overflow_count_closed_form": "C(n-2,2)-floor(max(n-5,0)^2/4)",
        "stable_layers": integer_items(stable_layers),
        "overflow_margins": integer_items(overflow_margins),
        "overflow_ages": integer_items(overflow_ages),
        "all_age_margin_window_identities_checked": True,
        "direct_actual_paths_checked": direct,
    }
    if include_records:
        result["records"] = records
    return result


def rigidity_certificate() -> dict:
    """Check representatives of the arbitrary-order fixed-cell rigidity argument."""
    representatives = []
    for i, j in ((2, 3), (2, 4), (3, 5), (4, 7)):
        birth = j + 1
        last_overflow = i + j + 1
        first_stable = i + j + 2
        cells = pair_cells(i, j)
        words = []
        for n in (birth, last_overflow, first_stable):
            word = shallow_pair_word(i, j, n - j - 1)
            gsp.validate_word(n, word)
            require(research.path_cells(word) == cells and research.area(word) == 4,
                    (n, i, j, word))
            coordinates = pair_coordinates(n, i, j)
            words.append({"n": n, "age": coordinates["age"],
                          "overflow_margin": coordinates["overflow_margin"],
                          "stable": coordinates["stable"], "path_word": word})
        require(words[0]["overflow"] if "overflow" in words[0] else
                not words[0]["stable"], (i, j, words))
        require(not words[0]["stable"] and not words[1]["stable"] and
                words[2]["stable"], (i, j, words))
        representatives.append({"i": i, "j": j, "birth_order": birth,
                                "last_overflow_order": last_overflow,
                                "first_stable_order": first_stable,
                                "overflow_window_length": i + 1,
                                "area_cells": [list(cell) for cell in sorted(cells)],
                                "words": words})
    return {
        "representatives": representatives,
        "stable_reading_forces_every_fixed_cell_reading": True,
        "reason": "every fixed pair becomes stable at n=i+j+2 while its four cells remain fixed",
        "uniform_pair_only_rule_must_equal_i_plus_j": True,
        "n_dependent_or_nonlocal_rules_excluded_by_rigidity_alone": False,
        "actual_target_statistic_identified": False,
    }


def census_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "total_shallow_pairs", "stable_pair_count", "overflow_pair_count",
             "stable_layers", "overflow_margins", "overflow_ages")}


def build_analysis() -> dict:
    suffix = suffix_certificate()
    formula = [pair_census(n) for n in range(3, FORMULA_MAX_ORDER + 1)]
    direct = [pair_census(n, direct=True, include_records=True)
              for n in range(3, DIRECT_MAX_ORDER + 1)]
    for formula_row, direct_row in zip(formula, direct):
        require(census_signature(formula_row) == census_signature(direct_row),
                (direct_row["n"], "formula/direct shallow-pair census"))
    formula_positions = sum(row["total_shallow_pairs"] for row in formula)
    direct_positions = sum(row["total_shallow_pairs"] for row in direct)
    direct_stable = sum(row["stable_pair_count"] for row in direct)
    direct_overflow = sum(row["overflow_pair_count"] for row in direct)
    require(formula_positions == math.comb(FORMULA_MAX_ORDER - 1, 3) == 156849,
            formula_positions)
    require((direct_positions, direct_stable, direct_overflow) == (165, 34, 131),
            (direct_positions, direct_stable, direct_overflow))
    birth_paths = sum(1 for row in direct for record in row["records"]
                      if record["age"] == 0)
    suffix_paths = direct_positions - birth_paths
    require((birth_paths, suffix_paths) == (45, 120), (birth_paths, suffix_paths))
    return {
        "metadata": {
            "witness_kind": "area-four-shallow-overflow-window-round121-v1",
            "round": 121, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "closed_shallow_pair_words_proved": True,
            "suffix_area_cell_preservation_proved": True,
            "finite_overflow_window_and_census_proved": True,
            "uniform_fixed_cell_reading_rigidity_proved": True,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "complete_nonrecursive_distribution_identified": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "formula_orders": [3, FORMULA_MAX_ORDER],
            "direct_actual_path_orders": [3, DIRECT_MAX_ORDER],
            "suffix_lemma_path_orders": [1, SUFFIX_MAX_ORDER],
            "main_build_has_no_saved_target_audit": True,
            "finite_replay_is_not_general_proof": True,
        },
        "definitions": {
            "birth_prefix_i2": "NNENEN",
            "birth_prefix_i_ge_3": "NNENEEN(EN)^(i-3)N",
            "birth_word_adjacent": "A_i EN for j=i+1",
            "birth_word_nonadjacent": "A_i EEN(EN)^(j-i-2)N for j>i+1",
            "word_at_age": "W for age 0; W EE(NE)^(age-1) for age>=1",
            "age": "n-j-1",
            "overflow_window": "0<=age<=i, equivalently j+1<=n<=i+j+1",
            "overflow_margin": "i+j-n+2=i+1-age",
            "stable_range": "age>=i+1, equivalently i+j<=n-2",
            "stable_pair_count": "floor(max(n-5,0)^2/4)",
            "overflow_pair_count": "C(n-2,2)-stable_pair_count",
            "fixed_cell_rigidity": "an n-independent reading equal to i+j on all stable pairs is i+j everywhere",
        },
        "arbitrary_order_theorems": {
            "height_two_EE_and_height_zero_NE_preserve_actual_area_cells": True,
            "closed_birth_and_age_words_are_the_unique_shallow_pair_paths": True,
            "every_pair_has_exactly_i_plus_1_overflow_orders": True,
            "stable_and_overflow_census_closed_forms": True,
            "uniform_fixed_cell_pair_reading_is_forced_to_i_plus_j": True,
            "saved_target_counterexamples_are_not_used_by_theorems_above": True,
            "actual_target_assignment_follows": False,
        },
        "suffix_certificate": suffix,
        "rigidity_certificate": rigidity_certificate(),
        "formula_orders": formula,
        "direct_path_orders": direct,
        "summary": {
            "formula_orders": len(formula),
            "formula_shallow_pair_positions": formula_positions,
            "direct_path_orders": len(direct),
            "direct_shallow_pair_paths": direct_positions,
            "direct_stable_pair_paths": direct_stable,
            "direct_overflow_pair_paths": direct_overflow,
            "direct_birth_paths": birth_paths,
            "direct_suffix_extension_paths": suffix_paths,
            "height_two_EE_lifts_checked": suffix["height_two_EE_lifts_checked"],
            "height_zero_NE_lifts_checked": suffix["height_zero_NE_lifts_checked"],
            "uniform_fixed_cell_reading_rigidity_proved": True,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def baseline_and_overflow(n: int) -> tuple[Counter[int], list[dict]]:
    """Fixed diagonal/deep/stable-pair baseline; only overflow pairs are removed."""
    validate_order(n)
    require(n <= DIRECT_MAX_ORDER, n)
    baseline: Counter[int] = Counter()
    overflow = []
    direct = adrg.direct_order_certificate(n, include_records=True)
    for record in direct["records"]:
        if record["kind"] == "shallow_pair" and not record["in_stable_range"]:
            coordinates = pair_coordinates(n, record["pair_i"], record["pair_j"])
            overflow.append({**record, **coordinates})
        else:
            baseline[record["candidate_exponent"]] += 1
    require(len(overflow) == overflow_pair_count(n) and
            sum(baseline.values()) + len(overflow) == afl.nonrecursive_capacity(n),
            (n, len(overflow), sum(baseline.values())))
    return baseline, overflow


def layers_from_polynomial(n: int, polynomial: Counter[int]) -> Counter[int]:
    validate_order(n)
    layers: Counter[int] = Counter()
    for exponent, coefficient in polynomial.items():
        if not coefficient:
            continue
        difference = n * n - 2 * n - exponent
        require(difference % 2 == 0, (n, exponent, "layer parity"))
        layer = difference // 2 + 1
        require(layer >= 1 and alg.joint_exponent(n, layer) == exponent,
                (n, exponent, layer))
        layers[layer] += coefficient
    return layers


def age_contribution(overflow: list[dict], corrections: dict[int, int]) -> tuple[Counter[int], list[dict]]:
    contribution: Counter[int] = Counter()
    unknown = []
    for record in overflow:
        age = record["age"]
        if age not in corrections:
            unknown.append(record)
            continue
        layer = record["naive_layer"] - corrections[age]
        require(layer >= 1, (record, corrections))
        contribution[layer] += 1
    return contribution, unknown


def saved_target_audit(target_path: str | Path = DEFAULT_TARGETS) -> dict:
    """Explicit finite audit; no residual capacity enters the main construction."""
    path = Path(target_path)
    require(path.is_file(), f"saved target audit requires an explicit target file: {path}")
    targets = research.load_targets(str(path))
    rows = []
    by_order = {}
    for n in range(3, 10):
        baseline, overflow = baseline_and_overflow(n)
        P, _, _ = aro.saved_polynomials(targets, n, 4)
        previous = aro.saved_polynomials(targets, n - 1, 4)[0]
        shifted = Counter({key + 2 * n - 1: value for key, value in previous.items()})
        U = aro.clean(P - shifted)
        residual = aro.clean(U - baseline)
        require(all(value >= 0 for value in residual.values()),
                (n, "negative shallow-only residual capacity", residual))
        require(sum(residual.values()) == len(overflow) == overflow_pair_count(n),
                (n, "residual/overflow census"))
        residual_layers = layers_from_polynomial(n, residual)
        row = {
            "n": n, "overflow_pair_count": len(overflow),
            "baseline_distribution": polynomial_items(baseline),
            "saved_nonrecursive_U_distribution": polynomial_items(U),
            "residual_distribution": polynomial_items(residual),
            "residual_layers": integer_items(residual_layers),
            "residual_capacity_nonnegative": True,
            "residual_total_equals_overflow_total": True,
            "individual_overflow_assignment_identified": False,
        }
        rows.append(row)
        by_order[n] = {"baseline": baseline, "overflow": overflow, "U": U,
                       "residual": residual, "layers": residual_layers, "row": row}

    fourth = by_order[4]
    require(fourth["layers"] == Counter({3: 1}), fourth["layers"])
    fourth_pair = fourth["overflow"]
    require(len(fourth_pair) == 1 and
            (fourth_pair[0]["pair_i"], fourth_pair[0]["pair_j"]) == (2, 3) and
            fourth_pair[0]["overflow_margin"] == 3 and
            fourth_pair[0]["age"] == 0 and fourth_pair[0]["naive_layer"] == 5 and
            fourth_pair[0]["candidate_exponent"] == 0 and
            fourth["baseline"][0] == fourth["U"][0] == 0, fourth_pair)
    uniform_certificate = {
        "stable_order_for_pair_23": 7,
        "stable_reading_at_order_7": 5,
        "fixed_cells_force_the_same_reading_at_order_4": True,
        "forced_order_4_exponent": 0,
        "baseline_and_saved_U4_coefficients_at_0": [0, 0],
        "uniform_fixed_cell_or_pair_coordinate_repair_class_falsified": True,
        "finite_saved_target_fact_combined_with_arbitrary_order_rigidity": True,
    }

    # Margin-only repair: k=i+j-g(m), m=i+j-n+2.  Order four forces g(3)=2.
    margin_g3 = fourth_pair[0]["naive_layer"] - 3
    require(margin_g3 == 2, margin_g3)
    seventh_margin3 = [record for record in by_order[7]["overflow"]
                       if record["overflow_margin"] == 3]
    require(sorted((record["pair_i"], record["pair_j"])
                   for record in seventh_margin3) ==
            [(2, 6), (3, 5)], seventh_margin3)
    forced_margin_layers = [record["naive_layer"] - margin_g3
                            for record in seventh_margin3]
    require(forced_margin_layers == [6, 6] and by_order[7]["layers"][6] == 1,
            (forced_margin_layers, by_order[7]["layers"]))
    margin_certificate = {
        "rule_class": "k=i+j-g(m) with one correction g(m) for each overflow margin m",
        "order_4_forced_g3": margin_g3,
        "order_7_margin_3_pairs": [[2, 6], [3, 5]],
        "order_7_forced_layers": forced_margin_layers,
        "order_7_residual_capacity_at_layer_6": 1,
        "minimum_falsification_orders": [4, 7],
        "margin_only_repair_class_falsified": True,
        "general_pair_and_order_dependent_repair_falsified": False,
    }

    # Age-only repair: k=i+j-g(a), a=n-j-1.  Orders 4,5,6 force g0,g1,g2.
    age_g0 = fourth_pair[0]["naive_layer"] - 3
    require(age_g0 == 2, age_g0)
    known5, unknown5 = age_contribution(by_order[5]["overflow"], {0: age_g0})
    remainder5 = aro.clean(by_order[5]["layers"] - known5)
    require(known5 == Counter({4: 1, 5: 1}) and remainder5 == Counter({4: 1}) and
            len(unknown5) == 1 and unknown5[0]["age"] == 1 and
            (unknown5[0]["pair_i"], unknown5[0]["pair_j"]) == (2, 3),
            (known5, remainder5, unknown5))
    age_g1 = unknown5[0]["naive_layer"] - 4
    require(age_g1 == 1, age_g1)
    known6, unknown6 = age_contribution(by_order[6]["overflow"],
                                        {0: age_g0, 1: age_g1})
    remainder6 = aro.clean(by_order[6]["layers"] - known6)
    require(known6 == Counter({5: 2, 6: 2, 7: 1}) and
            remainder6 == Counter({5: 1}) and len(unknown6) == 1 and
            unknown6[0]["age"] == 2 and
            (unknown6[0]["pair_i"], unknown6[0]["pair_j"]) == (2, 3),
            (known6, remainder6, unknown6))
    age_g2 = unknown6[0]["naive_layer"] - 5
    require(age_g2 == 0, age_g2)
    corrections = {0: age_g0, 1: age_g1, 2: age_g2}
    predicted7, unknown7 = age_contribution(by_order[7]["overflow"], corrections)
    require(not unknown7 and predicted7 == Counter({6: 3, 7: 3, 8: 2, 9: 1}) and
            by_order[7]["layers"] == Counter({6: 1, 7: 4, 8: 3, 9: 1}),
            (predicted7, by_order[7]["layers"], unknown7))
    age_certificate = {
        "rule_class": "k=i+j-g(a) with one correction g(a) for each age a",
        "forcing_orders": [4, 5, 6],
        "forced_g0_g1_g2": [age_g0, age_g1, age_g2],
        "order_5_remainder_after_age_0": integer_items(remainder5),
        "order_6_remainder_after_ages_0_1": integer_items(remainder6),
        "order_7_predicted_layers": integer_items(predicted7),
        "order_7_residual_layers": integer_items(by_order[7]["layers"]),
        "order_7_layer_6_predicted_and_capacity": [predicted7[6], by_order[7]["layers"][6]],
        "minimum_falsification_order": 7,
        "age_only_repair_class_falsified": True,
        "general_pair_and_order_dependent_repair_falsified": False,
    }
    return {
        "orders": rows,
        "uniform_fixed_coordinate_certificate": uniform_certificate,
        "margin_only_certificate": margin_certificate,
        "age_only_certificate": age_certificate,
        "nonnegative_residual_capacity_orders": [3, 9],
        "general_shallow_only_repair_excluded": False,
        "general_n_dependent_pair_rule_constructed": False,
        "actual_individual_target_exponents_identified": False,
        "oldest_first_deep_assignment_actual_status_identified": False,
        "target_file_read": True,
        "used_in_main_construction": False,
        "saved_target_provenance_independently_recomputed": False,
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
