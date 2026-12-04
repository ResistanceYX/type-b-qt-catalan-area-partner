#!/usr/bin/env python3
"""Standard-library, target-free independent replay of the round-117 witness."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四对角识别障碍.json"
DETAILED_MAX_ORDER = 20
FORMULA_MAX_ORDER = 100
EXHAUSTIVE_MAX_ORDER = 9
DESCENDANT_BIRTH_MAX_ORDER = 12
DESCENDANT_MAX_ORDER = 16


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def minimum_exponent(n: int) -> int:
    validate_order(n)
    return n * n - 2 * n


def layer_exponent(n: int, k: int) -> int:
    validate_order(n)
    require(type(k) is int and 1 <= k <= n - 2, (n, k))
    return n * n - 2 * n - 2 * k + 2


def layer_defect(n: int, k: int) -> int:
    value = (n * n - 4 - layer_exponent(n, k)) // 2
    require(value == n + k - 3, (n, k, value))
    return value


def symmetric_source_size(n: int, k: int) -> int:
    value = n * n - layer_exponent(n, k)
    require(value == 2 * n + 2 * k - 2, (n, k, value))
    return value


def validate_assignment(n: int, layers: tuple[int, ...], *, anchored: bool = False) -> None:
    validate_order(n)
    require(type(layers) is tuple and len(layers) == n - 2, (n, layers))
    require(all(type(k) is int for k in layers), (n, layers))
    require(sorted(layers) == list(range(1, n - 1)), (n, layers))
    if anchored:
        require(layers[0] == 1, (n, layers))


def canonical_assignment(n: int) -> tuple[int, ...]:
    validate_order(n)
    result = tuple(range(1, n - 1))
    validate_assignment(n, result)
    return result


def reversed_assignment(n: int) -> tuple[int, ...]:
    result = tuple(range(n - 2, 0, -1))
    validate_assignment(n, result)
    return result


def persistent_assignment(n: int, *, anchored: bool) -> tuple[int, ...]:
    result = list(canonical_assignment(n))
    if not anchored and n >= 4:
        result[0], result[1] = result[1], result[0]
    if anchored and n >= 5:
        result[1], result[2] = result[2], result[1]
    output = tuple(result)
    validate_assignment(n, output, anchored=anchored)
    return output


def row_layer(n: int, layers: tuple[int, ...], r: int) -> int:
    validate_assignment(n, layers)
    require(type(r) is int and 3 <= r <= n, (n, r))
    return layers[r - 3]


def diagonal_polynomial(n: int, layers: tuple[int, ...]) -> Counter[int]:
    validate_assignment(n, layers)
    result = Counter(layer_exponent(n, row_layer(n, layers, r))
                     for r in range(3, n + 1))
    require(sorted(result.values()) == [1] * (n - 2), (n, layers, result))
    require(sum(result.values()) == n - 2, (n, result))
    return result


def p2(size: int) -> int:
    require(type(size) is int, size)
    return 0 if size < 0 else size // 2 + 1


def p4(size: int) -> int:
    """Independent bounded-partition dynamic program for parts at most four."""
    require(type(size) is int, size)
    if size < 0:
        return 0
    dp = [0] * (size + 1)
    dp[0] = 1
    for part in (1, 2, 3, 4):
        for value in range(part, size + 1):
            dp[value] += dp[value - part]
    return dp[size]


def source_count(n: int) -> int:
    return sum(p4(size) for size in range(n - 2))


def high_source_polynomial(n: int) -> Counter[int]:
    validate_order(n)
    result = Counter()
    for size in range(n - 2):
        result[n * n - 4 - 2 * size] += p4(size)
    require(sum(result.values()) == source_count(n), (n, result))
    return result


def structural_rows(n: int) -> list[dict]:
    validate_order(n)
    return [{"k": k, "exponent": layer_exponent(n, k),
             "total_conditional_coefficient": k + p2(k - 5)}
            for k in range(1, n - 1)]


def fan_remainder_polynomial(n: int) -> Counter[int]:
    result = Counter()
    for row in structural_rows(n):
        value = row["total_conditional_coefficient"] - 1
        if value:
            result[row["exponent"]] += value
    return result


def clean(poly: Counter[int]) -> Counter[int]:
    return Counter({key: value for key, value in poly.items() if value})


def polynomial_terms(poly: Counter[int]) -> list[list[int]]:
    return [[key, poly[key]] for key in sorted(poly, reverse=True)]


def fan_polynomial(n: int, layers: tuple[int, ...]) -> Counter[int]:
    result = clean(diagonal_polynomial(n, layers) + fan_remainder_polynomial(n))
    expected = Counter({row["exponent"]: row["total_conditional_coefficient"]
                        for row in structural_rows(n)})
    require(result == expected, (n, layers, result, expected))
    return result


def target(n: int, r: int) -> tuple[int, ...]:
    validate_order(n)
    require(type(r) is int and 3 <= r <= n, (n, r))
    staircase = tuple(range(2 * n - 1, 0, -2))
    losses = [0] * n
    losses[0], losses[1] = 2, 1
    losses[r - 1] += 1
    result = tuple(a - b for a, b in zip(staircase, losses) if a - b > 0)
    require(sum(result) == n * n - 4, (n, r, result))
    require(all(result[i] > result[i + 1] for i in range(len(result) - 1)), result)
    return result


def word_formula(n: int, r: int) -> str:
    validate_order(n)
    require(type(r) is int and 3 <= r <= n, (n, r))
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
            x += 1
    return frozenset(cells)


def triangle(n: int) -> frozenset[tuple[int, int]]:
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def expected_cells(n: int, r: int) -> frozenset[tuple[int, int]]:
    result = frozenset({(0, 1), (0, 2), (1, 2), (r - 1, r)})
    require(len(result) == 4 and result <= triangle(n), (n, r, result))
    return result


def validate_word(n: int, word: str) -> None:
    require(isinstance(word, str) and len(word) == 2 * n, (n, word))
    x = y = 0
    for step in word:
        require(step in ("N", "E"), (n, word))
        if step == "N":
            require(y < 2 * n, (n, word))
            y += 1
        else:
            require(x < y, (n, word))
            x += 1
    require(path_cells(word) <= triangle(n), (n, word))


def partition_from_word(n: int, word: str) -> tuple[int, ...]:
    validate_word(n, word)
    ideal = path_cells(word)
    root_filter = triangle(n) - ideal
    transformed = frozenset((i, 2 * n - 1 - j) for i, j in root_filter)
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
    require(sum(result) == n * n - len(ideal), (n, word, result))
    return result


def inverse_word(n: int, partition: tuple[int, ...]) -> str:
    shifted = frozenset((a, a + c) for a, length in enumerate(partition)
                        for c in range(length))
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    triangular = triangle(n)
    require(root_filter <= triangular, (n, partition))
    ideal = triangular - root_filter
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in row), (n, y, row))
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "terminal E run"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y, (n, "E step"))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(path_cells(result) == ideal and partition_from_word(n, result) == partition,
            (n, partition, result))
    return result


def closed_word(n: int, r: int) -> str:
    word = word_formula(n, r)
    require(path_cells(word) == expected_cells(n, r), (n, r, word))
    require(partition_from_word(n, word) == target(n, r), (n, r, word))
    require(inverse_word(n, target(n, r)) == word, (n, r, word))
    return word


def path_lift_suffix(n: int, r: int) -> str:
    validate_order(n)
    require(type(r) is int and 3 <= r <= n, (n, r))
    return "EE" if r == n else "NE"


def order_certificate(n: int, *, detailed: bool = False) -> dict:
    canonical = canonical_assignment(n)
    alternatives = {
        "reversal": reversed_assignment(n),
        "persistent_unanchored_swap": persistent_assignment(n, anchored=False),
        "persistent_anchored_swap": persistent_assignment(n, anchored=True),
    }
    reference = diagonal_polynomial(n, canonical)
    for name, layers in alternatives.items():
        require(diagonal_polynomial(n, layers) == reference, (n, name))
        require(fan_polynomial(n, layers) == fan_polynomial(n, canonical), (n, name))
    high = high_source_polynomial(n)
    require(max(reference) == minimum_exponent(n), n)
    require(min(high) == minimum_exponent(n) + 2, (n, high))
    require(set(reference).isdisjoint(high), (n, reference, high))
    result = {
        "n": n,
        "row_range": [3, n],
        "layer_range": [1, n - 2],
        "canonical_layers_in_row_order": list(canonical),
        "alternative_layers": {name: list(layers) for name, layers in alternatives.items()},
        "diagonal_terms_invariant_under_every_bijection": polynomial_terms(reference),
        "three_fan_terms_after_fixed_pair_and_deep_remainder": polynomial_terms(
            fan_polynomial(n, canonical)),
        "conditional_high_source_terms": polynomial_terms(high),
        "maximum_diagonal_exponent": max(reference),
        "minimum_high_source_exponent": min(high),
        "diagonal_and_C002_high_supports_are_disjoint": True,
        "fixed_order_orbit_size": math.factorial(n - 2),
        "anchor_fixed_orbit_size": math.factorial(n - 3),
        "noncanonical_assignment_first_exists": n >= 4,
        "anchor_fixed_noncanonical_assignment_first_exists": n >= 5,
        "pair_and_deep_contributions_held_fixed": True,
        "all_displayed_alternatives_preserve_all_aggregate_polynomials": True,
    }
    if detailed:
        records = []
        for r in range(3, n + 1):
            partition = target(n, r)
            word = closed_word(n, r)
            cells = expected_cells(n, r)
            labels = {}
            for name, layers in (("canonical", canonical), *alternatives.items()):
                k = row_layer(n, layers, r)
                labels[name] = {
                    "layer": k, "second_exponent": layer_exponent(n, k),
                    "size_defect": layer_defect(n, k),
                    "symmetric_source_size": symmetric_source_size(n, k),
                }
            records.append({
                "r": r, "target": list(partition), "path_word": word,
                "area_cells": [list(cell) for cell in sorted(cells)],
                "area": len(path_cells(word)), "labels": labels,
                "path_and_partition_do_not_depend_on_layer_assignment": True,
            })
        require(len({tuple(row["target"]) for row in records}) == n - 2, n)
        require(len({row["path_word"] for row in records}) == n - 2, n)
        require(all(row["area"] == 4 for row in records), n)
        result["records"] = records
    return result


def exhaustive_group_replay() -> dict:
    orders = []
    total = anchored_total = 0
    for n in range(3, EXHAUSTIVE_MAX_ORDER + 1):
        reference = diagonal_polynomial(n, canonical_assignment(n))
        fan = fan_polynomial(n, canonical_assignment(n))
        count = anchored_count = noncanonical = anchored_noncanonical = 0
        seen = set()
        for layers in itertools.permutations(range(1, n - 1)):
            validate_assignment(n, layers)
            require(layers not in seen, (n, layers))
            seen.add(layers)
            require(diagonal_polynomial(n, layers) == reference, (n, layers))
            require(fan_polynomial(n, layers) == fan, (n, layers))
            count += 1
            noncanonical += layers != canonical_assignment(n)
            if layers[0] == 1:
                anchored_count += 1
                anchored_noncanonical += layers != canonical_assignment(n)
        require(count == math.factorial(n - 2), (n, count))
        require(anchored_count == math.factorial(n - 3), (n, anchored_count))
        require(noncanonical == count - 1 and anchored_noncanonical == anchored_count - 1, n)
        total += count
        anchored_total += anchored_count
        orders.append({
            "n": n, "permutations_exhaustively_checked": count,
            "noncanonical_permutations": noncanonical,
            "anchor_fixed_permutations_exhaustively_checked": anchored_count,
            "anchor_fixed_noncanonical_permutations": anchored_noncanonical,
            "free_transitive_symmetric_group_action_replayed": True,
            "path_and_partition_sets_do_not_depend_on_permutation": True,
        })
    require(total == 5913 and anchored_total == 874, (total, anchored_total))
    return {
        "orders": orders, "orders_range": [3, EXHAUSTIVE_MAX_ORDER],
        "all_permutations_checked": total,
        "anchor_fixed_permutations_checked": anchored_total,
        "finite_exhaustion_supports_but_does_not_replace_arbitrary_order_proof": True,
    }


def persistent_certificate(*, anchored: bool) -> dict:
    failures = []
    transitions = stable_transitions = 0
    for n in range(3, FORMULA_MAX_ORDER):
        current = persistent_assignment(n, anchored=anchored)
        following = persistent_assignment(n + 1, anchored=anchored)
        require(fan_polynomial(n, current) == fan_polynomial(n, canonical_assignment(n)),
                (n, "current aggregate invariance"))
        require(fan_polynomial(n + 1, following) ==
                fan_polynomial(n + 1, canonical_assignment(n + 1)),
                (n + 1, "following aggregate invariance"))
        for r in range(3, n + 1):
            transitions += 1
            before_k = row_layer(n, current, r)
            after_k = row_layer(n + 1, following, r)
            before_s = layer_exponent(n, before_k)
            after_s = layer_exponent(n + 1, after_k)
            delta_k = after_k - before_k
            delta_s = after_s - before_s
            require(delta_s == 2 * n - 1 - 2 * delta_k, (n, r, delta_s, delta_k))
            require(layer_defect(n + 1, after_k) - layer_defect(n, before_k) == 1 + delta_k,
                    (n, r))
            suffix = path_lift_suffix(n, r)
            require(word_formula(n, r) + suffix == word_formula(n + 1, r), (n, r))
            if delta_k:
                failures.append((n, r, delta_k, delta_s))
            else:
                stable_transitions += 1
                require(delta_s == 2 * n - 1, (n, r, delta_s))
    expected = (4, 4) if anchored else (3, 3)
    require([(n, r) for n, r, _, _ in failures] == [expected], failures)
    n, r, delta_k, delta_s = failures[0]
    require(delta_k == 1 and delta_s == 2 * n - 3, failures)
    before_word = closed_word(n, r)
    after_word = closed_word(n + 1, r)
    require(before_word + "EE" == after_word, (n, r, before_word, after_word))
    before_s = layer_exponent(n, row_layer(n, persistent_assignment(n, anchored=anchored), r))
    after_s = layer_exponent(n + 1,
                             row_layer(n + 1, persistent_assignment(n + 1, anchored=anchored), r))
    return {
        "model": "persistent_anchored_swap" if anchored else "persistent_unanchored_swap",
        "adjacent_anchor_fixed_at_layer_one": anchored,
        "orders_checked": [3, FORMULA_MAX_ORDER],
        "fixed_row_transitions_checked": transitions,
        "vertically_stable_transitions": stable_transitions,
        "failed_vertical_transitions": len(failures),
        "unique_failure": {
            "from_order": n, "to_order": n + 1, "fixed_row": r,
            "layer_increment": delta_k, "actual_exponent_increment": delta_s,
            "canonical_exponent_increment": 2 * n - 1,
            "before_exponent": before_s, "after_exponent": after_s,
            "before_path_word": before_word, "after_path_word": after_word,
            "path_suffix": "EE", "path_lift_still_holds": True,
            "area_before_and_after": 4,
        },
        "all_other_fixed_row_exponent_increments": "2n-1",
        "one_per_layer_and_all_aggregate_polynomials_preserved": True,
        "actual_target_assignment_identified": False,
    }


def minimal_counterexample(*, anchored: bool) -> dict:
    n = 5 if anchored else 4
    canonical = canonical_assignment(n)
    alternative = persistent_assignment(n, anchored=anchored)
    require(canonical != alternative, n)
    if anchored:
        require(canonical_assignment(4) == persistent_assignment(4, anchored=True), 4)
    else:
        require(canonical_assignment(3) == persistent_assignment(3, anchored=False), 3)
    rows = []
    for r in range(3, n + 1):
        k0 = row_layer(n, canonical, r)
        k1 = row_layer(n, alternative, r)
        rows.append({
            "r": r, "target": list(target(n, r)), "path_word": closed_word(n, r),
            "canonical": {"layer": k0, "exponent": layer_exponent(n, k0),
                          "defect": layer_defect(n, k0)},
            "alternative": {"layer": k1, "exponent": layer_exponent(n, k1),
                            "defect": layer_defect(n, k1)},
        })
    return {
        "anchored": anchored, "first_nontrivial_order": n,
        "all_smaller_orders_have_a_unique_allowed_assignment": True,
        "rows": rows,
        "canonical_diagonal_terms": polynomial_terms(diagonal_polynomial(n, canonical)),
        "alternative_diagonal_terms": polynomial_terms(diagonal_polynomial(n, alternative)),
        "full_three_fan_unchanged": True,
        "saved_aggregate_coefficients_can_distinguish_these_rows": False,
        "alternative_is_not_a_claim_about_actual_exponents": True,
    }


def validate_recursive_target(n: int, partition: tuple[int, ...]) -> None:
    require(all(type(x) is int and x > 0 for x in partition), (n, partition))
    require(all(partition[i] > partition[i + 1] for i in range(len(partition) - 1)),
            (n, partition))
    require(all(part <= 2 * n - 1 - 2 * row for row, part in enumerate(partition)),
            (n, partition, "does not fit staircase"))
    deficit = (n - 1) ** 2 - sum(partition[1:])
    alpha = n * n - sum(partition)
    first = partition[0] if partition else 0
    require(deficit == 4 and alpha == 4, (n, partition, deficit, alpha))
    require(first == 2 * n - 1 - alpha + deficit, (n, partition, first))
    require(deficit <= alpha, (n, partition))


def recursive_descendant_certificate() -> dict:
    count = 0
    examples = []
    for birth in range(3, DESCENDANT_BIRTH_MAX_ORDER + 1):
        for r in range(3, birth + 1):
            for anchored in (False, True):
                partition = target(birth, r)
                k = row_layer(birth, persistent_assignment(birth, anchored=anchored), r)
                exponent = layer_exponent(birth, k)
                initial = (birth, list(partition), exponent)
                for n in range(birth, DESCENDANT_MAX_ORDER):
                    lifted = (2 * (n + 1) - 1,) + partition
                    lifted_exponent = exponent + 2 * (n + 1) - 1
                    validate_recursive_target(n + 1, lifted)
                    require(sum(lifted) == (n + 1) ** 2 - 4, (n, r, lifted))
                    require(lifted_exponent - exponent == 2 * (n + 1) - 1, (n, r))
                    partition, exponent = lifted, lifted_exponent
                    count += 1
                if (birth, r) in ((3, 3), (4, 4), (5, 4)):
                    examples.append({"birth_order": birth, "r": r, "anchored": anchored,
                                     "initial": list(initial), "final_order": DESCENDANT_MAX_ORDER,
                                     "final_target": list(partition), "final_exponent": exponent})
    return {
        "birth_orders": [3, DESCENDANT_BIRTH_MAX_ORDER],
        "descendant_orders_through": DESCENDANT_MAX_ORDER,
        "diagonal_origin_recursive_lifts_checked": count,
        "rule": "sigma'_(n+1)((2n+1)+tau)=sigma'_n(tau)+2n+1",
        "all_diagonal_origin_recursive_j4_descendants_preserve_individual_lift": True,
        "other_recursive_and_nonrecursive_targets_are_held_fixed_or_recursively_propagated": True,
        "examples": examples,
    }


def build_analysis() -> dict:
    orders = [order_certificate(n, detailed=n <= DETAILED_MAX_ORDER)
              for n in range(3, FORMULA_MAX_ORDER + 1)]
    exhaustive = exhaustive_group_replay()
    persistent = [persistent_certificate(anchored=False),
                  persistent_certificate(anchored=True)]
    minimal = [minimal_counterexample(anchored=False),
               minimal_counterexample(anchored=True)]
    descendants = recursive_descendant_certificate()
    detailed_records = sum(n - 2 for n in range(3, DETAILED_MAX_ORDER + 1))
    target_positions = sum(n - 2 for n in range(3, FORMULA_MAX_ORDER + 1))
    require(detailed_records == 171 and target_positions == 4851,
            (detailed_records, target_positions))
    cumulative_all = math.prod(math.factorial(n - 2) for n in range(3, 10))
    cumulative_anchor = math.prod(math.factorial(n - 3) for n in range(3, 10))
    require((cumulative_all, cumulative_anchor) == (125411328000, 24883200),
            (cumulative_all, cumulative_anchor))
    return {
        "metadata": {
            "witness_kind": "area-four-diagonal-identifiability-round117-v1",
            "round": 117, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "symmetric_group_nonidentifiability_proved": True,
            "exact_fixed_order_orbit_counts_proved": True,
            "anchor_fixed_orbit_counts_proved": True,
            "individual_recursive_j4_lift_preserved_by_modified_assignment": True,
            "persistent_one_transition_alternatives_proved": True,
            "C002_high_source_data_left_unchanged": True,
            "C002_applied_to_diagonal_residual_exponents": False,
            "actual_layer_assignment_identified": False,
            "actual_vertical_layer_stability_proved": False,
            "actual_individual_target_exponents_proved": False,
            "stable_three_fan_rule_proved_for_actual_targets": False,
            "Z_n_equals_one_proved": False, "C002_proved": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "generation": {
            "formula_orders": [3, FORMULA_MAX_ORDER],
            "detailed_path_orders": [3, DETAILED_MAX_ORDER],
            "exhaustive_permutation_orders": [3, EXHAUSTIVE_MAX_ORDER],
            "persistent_sequence_orders": [3, FORMULA_MAX_ORDER],
            "finite_replay_is_not_general_proof": True,
            "saved_target_audit_is_separate_from_formal_witness": True,
        },
        "definitions": {
            "target": "nu_(n,r)=delta_n-2e1-e2-er, 3<=r<=n",
            "assignment": "ell_n is a bijection from rows 3,...,n to layers 1,...,n-2",
            "exponent": "s_ell(n,r)=n^2-2n-2(ell_n(r)-1)",
            "defect": "d_ell(n,r)=n+ell_n(r)-3",
            "symmetric_size": "n^2-s_ell(n,r)=2n+2ell_n(r)-2>=2n",
            "vertical_increment": "s_ell(n+1,r)-s_ell(n,r)=2n-1-2(ell_(n+1)(r)-ell_n(r))",
            "persistent_unanchored": "canonical at n=3; for n>=4 swap rows 3 and 4 only",
            "persistent_anchored": "canonical at n=3,4; for n>=5 fix row 3 and swap rows 4 and 5 only",
            "recursive_modification": "propagate every changed label through recursive j4 first-row prepends",
        },
        "arbitrary_order_theorems": {
            "every_layer_bijection_preserves_the_diagonal_exponent_multiset": True,
            "full_three_fan_P_H_E_U_and_all_aggregate_specializations_are_invariant": True,
            "fixed_order_symmetric_group_action_is_free_and_transitive": True,
            "fixed_order_orbit_size_is_factorial_n_minus_2": True,
            "anchor_fixed_orbit_size_is_factorial_n_minus_3": True,
            "recursive_j4_individual_lift_can_be_preserved_by_propagation": True,
            "persistent_unanchored_model_has_exactly_one_vertical_failure": True,
            "persistent_anchored_model_has_exactly_one_vertical_failure": True,
            "aggregate_data_alone_do_not_force_k_equals_r_minus_2": True,
            "path_suffix_lift_does_not_imply_exponent_lift": True,
        },
        "orders": orders,
        "exhaustive_group_replay": exhaustive,
        "persistent_alternatives": persistent,
        "minimal_counterexamples": minimal,
        "recursive_descendant_certificate": descendants,
        "through_order_nine_assignment_sequences": {
            "without_anchor_constraint": cumulative_all,
            "with_adjacent_anchor_fixed": cumulative_anchor,
            "orders_lacking_saved_target_do_not_enter_these_products": True,
        },
        "summary": {
            "formula_orders": len(orders), "formula_target_positions": target_positions,
            "detailed_orders": DETAILED_MAX_ORDER - 2,
            "detailed_target_records": detailed_records,
            "exhaustive_permutations_checked": exhaustive["all_permutations_checked"],
            "anchor_fixed_permutations_checked": exhaustive["anchor_fixed_permutations_checked"],
            "persistent_models": 2, "vertical_failures_in_each_persistent_model": 1,
            "first_noncanonical_order": 4, "first_anchor_fixed_noncanonical_order": 5,
            "recursive_descendant_lifts_checked": descendants["diagonal_origin_recursive_lifts_checked"],
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    path = Path(args.witness)
    raw_bytes = path.read_bytes()
    raw_text = raw_bytes.decode("utf-8")
    raw = json.loads(raw_text)
    rebuilt = build_analysis()
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, separators=(",", ":")) + "\n"
    require(raw == rebuilt, "parsed witness mismatch")
    require(raw_text == rebuilt_text, "witness is not byte-identical to independent replay")
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if args.sha256 is not None:
        require(digest == args.sha256, (digest, args.sha256))
    imported = any(name == "typeb" or name.startswith("typeb.") for name in sys.modules)
    require(not imported, "project module was imported")
    print(json.dumps({
        "status": "ok", "sha256": digest, "bytes": len(raw_bytes),
        "full_witness_reconstructed": True, "byte_identical": True,
        "project_module_imported": False, "target_file_read": False,
        "solver_used": False, "writes_files": False,
        "formula_target_positions": rebuilt["summary"]["formula_target_positions"],
        "exhaustive_permutations_checked": rebuilt["summary"]["exhaustive_permutations_checked"],
        "anchor_fixed_permutations_checked": rebuilt["summary"]["anchor_fixed_permutations_checked"],
        "original_problem_solved": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
