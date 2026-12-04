#!/usr/bin/env python3
"""Round 117: exact non-identifiability of the area-four diagonal layers.

A layer assignment is a bijection ell_n from rows 3,...,n to layers
1,...,n-2.  Its diagonal target nu_(n,r) receives the conditional exponent
m_n-2(ell_n(r)-1).  Every permutation leaves the diagonal exponent multiset,
the full three-fan, all aggregate area-four polynomials and every path word
unchanged.  Recursive j=4 descendants retain their individual t^(2n-1) lift
when the modified labels are propagated recursively.

There are (n-2)! assignments, or (n-3)! after fixing the adjacent anchor.
Persistent swaps give noncanonical global models with exactly one failed
fixed-row vertical-stability transition.  Thus aggregate data do not prove
k=r-2.  This is a non-identifiability theorem, not an identification of the
actual second exponent.  The main build reads no saved target and no solver;
only --target-audit performs a separate finite saved-polynomial comparison.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import area_four_diagonal_lift as adl
from typeb.rowmotion import area_four_recursive_lift as afl
from typeb.rowmotion import area_four_residual_origin as aro
from typeb.rowmotion import area_four_structural_fan as asf
from typeb.rowmotion import high_area_alternating as haa
from typeb.rowmotion import target_tail_deficit_fibers as tdf

Partition = tuple[int, ...]
Assignment = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四对角识别障碍.json"
TARGET_DATA = ROOT / "data" / "polynomials.json"
DETAILED_MAX_ORDER = 20
FORMULA_MAX_ORDER = 100
EXHAUSTIVE_MAX_ORDER = 9
DESCENDANT_BIRTH_MAX_ORDER = 12
DESCENDANT_MAX_ORDER = 16


class VerificationError(ValueError):
    """An assignment, invariance, path, recursion, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def minimum_exponent(n: int) -> int:
    validate_order(n)
    return n * n - 2 * n


def layer_exponent(n: int, k: int) -> int:
    validate_order(n)
    require(type(k) is int and 1 <= k <= n - 2, (n, k))
    return minimum_exponent(n) - 2 * (k - 1)


def layer_defect(n: int, k: int) -> int:
    value = (n * n - 4 - layer_exponent(n, k)) // 2
    require(value == n + k - 3, (n, k, value))
    return value


def symmetric_source_size(n: int, k: int) -> int:
    value = n * n - layer_exponent(n, k)
    require(value == 2 * n + 2 * k - 2, (n, k, value))
    return value


def validate_assignment(n: int, layers: Assignment, *, anchored: bool = False) -> None:
    validate_order(n)
    require(type(layers) is tuple and len(layers) == n - 2, (n, layers))
    require(all(type(k) is int for k in layers), (n, layers))
    require(sorted(layers) == list(range(1, n - 1)), (n, layers, "not a bijection"))
    if anchored:
        require(layers[0] == 1, (n, layers, "adjacent anchor is not fixed"))


def canonical_assignment(n: int) -> Assignment:
    validate_order(n)
    result = tuple(range(1, n - 1))
    validate_assignment(n, result)
    return result


def reversed_assignment(n: int) -> Assignment:
    result = tuple(range(n - 2, 0, -1))
    validate_assignment(n, result)
    return result


def persistent_assignment(n: int, *, anchored: bool) -> Assignment:
    """A permanent two-row swap, canonical before its first nontrivial order."""
    result = list(canonical_assignment(n))
    if not anchored and n >= 4:
        result[0], result[1] = result[1], result[0]
    if anchored and n >= 5:
        result[1], result[2] = result[2], result[1]
    output = tuple(result)
    validate_assignment(n, output, anchored=anchored)
    return output


def row_layer(n: int, layers: Assignment, r: int) -> int:
    validate_assignment(n, layers)
    require(type(r) is int and 3 <= r <= n, (n, r))
    return layers[r - 3]


def diagonal_polynomial(n: int, layers: Assignment) -> Counter[int]:
    validate_assignment(n, layers)
    result = Counter(layer_exponent(n, row_layer(n, layers, r))
                     for r in range(3, n + 1))
    require(sorted(result.values()) == [1] * (n - 2), (n, layers, result))
    require(sum(result.values()) == n - 2, (n, result))
    return result


def high_source_polynomial(n: int) -> Counter[int]:
    validate_order(n)
    result = Counter()
    for size in range(n - 2):
        result[n * n - 4 - 2 * size] += afl.p4(size)
    require(sum(result.values()) == afl.source_count(n), (n, result))
    return result


def fan_remainder_polynomial(n: int) -> Counter[int]:
    """The fixed pair-plus-deep part after one diagonal term per layer."""
    validate_order(n)
    result = Counter()
    for row in asf.structural_rows(n):
        value = row["total_conditional_coefficient"] - 1
        if value:
            result[row["exponent"]] += value
    return result


def clean(poly: Counter[int]) -> Counter[int]:
    return Counter({key: value for key, value in poly.items() if value})


def shift(poly: Counter[int], amount: int) -> Counter[int]:
    return Counter({key + amount: value for key, value in poly.items()})


def polynomial_terms(poly: Counter[int]) -> list[list[int]]:
    return [[key, poly[key]] for key in sorted(poly, reverse=True)]


def fan_polynomial(n: int, layers: Assignment) -> Counter[int]:
    result = clean(diagonal_polynomial(n, layers) + fan_remainder_polynomial(n))
    expected = Counter({row["exponent"]: row["total_conditional_coefficient"]
                        for row in asf.structural_rows(n)})
    require(result == expected, (n, layers, result, expected))
    return result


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
            target = asf.j2_target(n, r)
            word = adl.closed_word(n, r)
            cells = adl.area_cells(n, r)
            labels = {}
            for name, layers in (("canonical", canonical), *alternatives.items()):
                k = row_layer(n, layers, r)
                labels[name] = {
                    "layer": k, "second_exponent": layer_exponent(n, k),
                    "size_defect": layer_defect(n, k),
                    "symmetric_source_size": symmetric_source_size(n, k),
                }
            records.append({
                "r": r, "target": list(target), "path_word": word,
                "area_cells": [list(cell) for cell in sorted(cells)],
                "area": research.area(word), "labels": labels,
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
            require(layers not in seen, (n, layers, "duplicate permutation"))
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
                    (n, r, "defect increment"))
            suffix = adl.path_lift_suffix(n, r)
            require(adl.word_formula(n, r) + suffix == adl.word_formula(n + 1, r),
                    (n, r, "path suffix"))
            if delta_k:
                failures.append((n, r, delta_k, delta_s))
            else:
                stable_transitions += 1
                require(delta_s == 2 * n - 1, (n, r, delta_s))
    expected = (4, 4) if anchored else (3, 3)
    require([(n, r) for n, r, _, _ in failures] == [expected], failures)
    n, r, delta_k, delta_s = failures[0]
    require(delta_k == 1 and delta_s == 2 * n - 3, failures)
    before_word = adl.closed_word(n, r)
    after_word = adl.closed_word(n + 1, r)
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
            "r": r, "target": list(asf.j2_target(n, r)), "path_word": adl.closed_word(n, r),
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


def recursive_descendant_certificate() -> dict:
    count = 0
    examples = []
    for birth in range(3, DESCENDANT_BIRTH_MAX_ORDER + 1):
        for r in range(3, birth + 1):
            for anchored in (False, True):
                target = asf.j2_target(birth, r)
                k = row_layer(birth, persistent_assignment(birth, anchored=anchored), r)
                exponent = layer_exponent(birth, k)
                initial = (birth, list(target), exponent)
                for n in range(birth, DESCENDANT_MAX_ORDER):
                    lifted = (2 * (n + 1) - 1,) + target
                    lifted_exponent = exponent + 2 * (n + 1) - 1
                    haa.validate_partition(lifted, strict=True)
                    require(sum(lifted) == (n + 1) ** 2 - 4, (n, r, lifted))
                    require(tdf.tail_deficit_record(n + 1, lifted)["tail_deficit"] == 4,
                            (n, r, lifted, "not a recursive j4 descendant"))
                    require(lifted_exponent - exponent == 2 * (n + 1) - 1, (n, r))
                    target, exponent = lifted, lifted_exponent
                    count += 1
                if (birth, r) in ((3, 3), (4, 4), (5, 4)):
                    examples.append({"birth_order": birth, "r": r, "anchored": anchored,
                                     "initial": list(initial), "final_order": DESCENDANT_MAX_ORDER,
                                     "final_target": list(target), "final_exponent": exponent})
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


def saved_target_audit(target_path: str | Path = TARGET_DATA) -> dict:
    """Explicit finite audit, separated from the target-free formal witness."""
    path = Path(target_path)
    require(path.exists(), f"saved target audit requires an explicit target file: {path}")
    targets = research.load_targets(path)
    orders = []
    for n in range(3, 10):
        P, H, E = aro.saved_polynomials(targets, n, 4)
        previous = aro.saved_polynomials(targets, n - 1, 4)[0]
        lifted = shift(previous, 2 * n - 1)
        U = clean(P - lifted)
        reference = diagonal_polynomial(n, canonical_assignment(n))
        for anchored in (False, True):
            alternative = diagonal_polynomial(n, persistent_assignment(n, anchored=anchored))
            U_alt = clean(U - reference + alternative)
            P_alt = clean(lifted + U_alt)
            E_alt = clean(P_alt - H)
            require(U_alt == U and P_alt == P and E_alt == E, (n, anchored))
        stable = [U[row["exponent"]] for row in asf.structural_rows(n)]
        expected = [row["total_conditional_coefficient"] for row in asf.structural_rows(n)]
        require(stable == expected, (n, stable, expected))
        orders.append({
            "n": n, "stable_saved_U_coefficients": stable,
            "conditional_three_fan_coefficients": expected,
            "saved_P_coefficient_sum": sum(P.values()),
            "conditional_H_coefficient_sum": sum(H.values()),
            "saved_E_coefficient_sum": sum(E.values()),
            "saved_U_coefficient_sum": sum(U.values()),
            "both_persistent_alternatives_reproduce_P_H_E_U": True,
            "individual_row_assignment_confirmed": False,
        })
    return {
        "orders": orders, "orders_checked": [3, 9],
        "target_file": str(path), "target_file_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "target_file_read": True, "target_used_only_for_separate_finite_audit": True,
        "all_area_four_aggregate_polynomials_and_stable_fan_coefficients_match": True,
        "saved_target_provenance_not_independently_recomputed": True,
        "audit_does_not_identify_actual_path_exponents": True,
        "audit_is_not_an_arbitrary_order_theorem": True,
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
    parser.add_argument("--target-audit", action="store_true")
    parser.add_argument("--target-path", default=str(TARGET_DATA))
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    if args.target_audit:
        print(json.dumps(saved_target_audit(args.target_path), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else DEFAULT_WITNESS
    if output.exists() and not args.force:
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
