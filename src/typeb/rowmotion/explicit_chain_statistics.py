#!/usr/bin/env python3
"""Round 62: the two named corrections on two explicit longest chains.

On the low-area prefix of H_n, the strict partition is obtained from the full
staircase by deleting the last shifted cell in rows n-a,...,n-1.  Both named
corrections have c=r through area n-2, but c=r-1 at area n-1.  Thus their first
failure on this chosen chain has exponent deficit exactly two.

This is chain-specific.  On the old principal chain P_n, partitions before the
last one-row segment have largest part 2n-1, while that segment has r=0.  Both
corrections therefore have c=r throughout and realize the complete longest
string.  Two explicit longest chains already differ
at area one.  Consequently H_n is not forced by length or saturation, and its
failure is not an obstruction to every chain realization or every nonlocal rule.

The build and verifier use no target coefficients and no solver.  Finite path
checks replay the arbitrary-order proofs; they do not replace them.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.chains import principal_chains as pc
from typeb.core import research
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import half_poset_extension as hpe
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
Cell = tuple[int, int]
VerificationError = bco.VerificationError
require = bco.require
RULES = bco.RULES


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 3, n)


def validate_prefix_area(n: int, area: int) -> None:
    validate_order(n)
    require(type(area) is int and 0 <= area <= n - 1, (n, area))


def deleted_rows(n: int, area: int) -> tuple[int, ...]:
    """One-based staircase rows n-area,...,n-1; empty at area zero."""
    validate_prefix_area(n, area)
    return tuple(range(n - area, n))


def prefix_partition(n: int, area: int) -> Partition:
    """The proved staircase coordinate mu_{n,area} on H_n's low prefix."""
    validate_prefix_area(n, area)
    changed = list(gsp.staircase(n))
    for row in deleted_rows(n, area):
        changed[row - 1] -= 1
    partition = tuple(changed)
    bco.validate_fitted_partition(n, partition)
    require(len(partition) == n and sum(partition) == n * n - area,
            (n, area, partition))
    return partition


def prefix_word(n: int, area: int) -> str:
    """(NE)^(n-1-a) N^2 E (NE)^(a-1) E, with a separate a=0 case."""
    validate_prefix_area(n, area)
    if area == 0:
        word = "NE" * n
    else:
        word = ("NE" * (n - 1 - area) + "NNE"
                + "NE" * (area - 1) + "E")
    gsp.validate_word(n, word)
    require(research.area(word) == area, (n, area, word))
    return word


def prefix_area_cells(n: int, area: int) -> frozenset[Cell]:
    """The a superdiagonal roots (i,i+1), n-1-a<=i<=n-2."""
    validate_prefix_area(n, area)
    return frozenset((i, i + 1) for i in range(n - 1 - area, n - 1))


def prefix_deleted_cells(n: int, area: int) -> tuple[Cell, ...]:
    validate_prefix_area(n, area)
    delta = gsp.staircase(n)
    return tuple((row - 1, row - 1 + delta[row - 1] - 1)
                 for row in deleted_rows(n, area))


def validate_longest_chain(n: int, chain: list[str], label: str) -> None:
    validate_order(n)
    require(len(chain) == n * n + 1, (label, n, len(chain)))
    for area, word in enumerate(chain):
        gsp.validate_word(n, word)
        require(research.area(word) == area, (label, n, area, word))
    for area, (left, right) in enumerate(zip(chain, chain[1:])):
        require(right in research.local_covers(left), (label, n, area, left, right))


def prefix_certificate(n: int) -> dict:
    """Replay the H_n prefix word, root-cell, partition, and defect formulas."""
    validate_order(n)
    N = n * n
    chain = hpe.half_poset_chain(n)
    validate_longest_chain(n, chain, "H_n")
    delta_cells = elo.shifted_cells(gsp.staircase(n))
    rows = []
    for area in range(n):
        word = prefix_word(n, area)
        partition = prefix_partition(n, area)
        rows_deleted = deleted_rows(n, area)
        cells_deleted = prefix_deleted_cells(n, area)
        require(chain[area] == word, (n, area, "H_n word", chain[area], word))
        require(research.path_cells(word) == prefix_area_cells(n, area),
                (n, area, "superdiagonal area cells"))
        require(gsp.root_filter_partition(n, word) == partition,
                (n, area, "root-filter partition"))
        require(gsp.path_from_partition(n, partition) == word,
                (n, area, "inverse path"))
        require(delta_cells - elo.shifted_cells(partition) == set(cells_deleted),
                (n, area, "deleted shifted cells"))
        even_deleted = sum(row % 2 == 0 for row in rows_deleted)
        alpha = haa.alternating_sum(partition)
        even_sum = haa.odd_even_sums(partition)[1]
        require(alpha == n - area + 2 * even_deleted,
                (n, area, alpha, even_deleted))
        require(even_sum == n * (n - 1) // 2 - even_deleted,
                (n, area, even_sum, even_deleted))
        rule_rows = {}
        for rule in RULES:
            correction = bco.correction(n, partition, rule)
            statistic = bco.corrected_statistic(n, partition, rule)
            expected_defect = int(area == n - 1)
            require(correction == even_sum - expected_defect,
                    (n, area, rule, correction, even_sum))
            require(statistic == N - area - 2 * expected_defect,
                    (n, area, rule, statistic))
            rule_rows[rule] = {
                "correction": correction,
                "defect_r_minus_c": even_sum - correction,
                "statistic": statistic,
                "chain_required_statistic": N - area,
                "matches_longest_string_at_this_vertex": statistic == N - area,
            }
        rows.append({
            "area": area,
            "word": word,
            "partition": list(partition),
            "deleted_rows_one_based": list(rows_deleted),
            "deleted_shifted_cells": [list(cell) for cell in cells_deleted],
            "alternating_sum": alpha,
            "even_position_sum": even_sum,
            "rules": rule_rows,
        })
    require(all(row["rules"][rule]["matches_longest_string_at_this_vertex"]
                for row in rows[:-1] for rule in RULES), (n, "prefix before first failure"))
    require(all(not rows[-1]["rules"][rule]["matches_longest_string_at_this_vertex"]
                for rule in RULES), (n, "first failure"))
    return {
        "n": n,
        "chain": "H_n",
        "chain_vertices": len(chain),
        "prefix_areas": [0, n - 1],
        "rows": rows,
        "first_failure_area": n - 1,
        "first_failure_partition": list(rows[-1]["partition"]),
        "candidate_statistic_at_first_failure": N - n - 1,
        "chain_required_statistic_at_first_failure": N - n + 1,
        "exponent_deficit_at_first_failure": 2,
        "first_failure_is_specific_to_this_selected_chain": True,
        "arbitrary_target_decomposition_forced_to_use_this_prefix": False,
    }


def principal_partition(n: int, e: int, q: int) -> Partition:
    """delta's first e-1 rows followed by q+1, for a principal shape."""
    validate_order(n)
    require(type(e) is int and type(q) is int, (n, e, q))
    require(1 <= e <= n and 0 <= q <= 2 * n - 2 * e, (n, e, q))
    partition = gsp.staircase(n)[:e - 1] + (q + 1,)
    bco.validate_fitted_partition(n, partition)
    return partition


def principal_word(n: int, e: int, q: int) -> str:
    """(NE)^(e-1) N^p E N^q, where p=2n-2e+1-q."""
    partition = principal_partition(n, e, q)
    require(partition[-1] == q + 1, (n, e, q))
    p = 2 * n - 2 * e + 1 - q
    require(p >= 1, (n, e, q, p))
    word = "NE" * (e - 1) + "N" * p + "E" + "N" * q
    gsp.validate_word(n, word)
    require(pc.principal_shape(word) == (e, p, q), (n, e, q, word))
    return word


def principal_area(n: int, e: int, p: int, q: int) -> int:
    """(n-e)^2+p-1 on a nonterminal principal-chain vertex."""
    validate_order(n)
    require(type(p) is int and type(q) is int, (n, e, p, q))
    require(1 <= e <= n and p >= 1 and q >= 0 and p + q == 2 * n - 2 * e + 1,
            (n, e, p, q))
    return (n - e) ** 2 + p - 1


def principal_chain_certificate(n: int, check_coordinates: bool = True) -> dict:
    """Replay the arbitrary-order principal-chain realization for both rules."""
    validate_order(n)
    require(type(check_coordinates) is bool, check_coordinates)
    N = n * n
    chain = pc.principal_chain(n)
    validate_longest_chain(n, chain, "P_n")
    rows = []
    for area, word in enumerate(chain):
        if area == N:
            require(word == "N" * (2 * n), (n, "principal terminal"))
            shape = [0, 2 * n, 0]
            partition = ()
        else:
            actual_shape = pc.principal_shape(word)
            require(actual_shape is not None, (n, area, word))
            e, p, q = actual_shape
            require(1 <= e <= n, (n, area, actual_shape))
            expected_word = principal_word(n, e, q)
            require(word == expected_word, (n, area, word, expected_word))
            require(principal_area(n, e, p, q) == area,
                    (n, area, actual_shape, "shape area"))
            partition = principal_partition(n, e, q)
            shape = [e, p, q]
        require(sum(partition) == N - area, (n, area, partition))
        if check_coordinates:
            require(gsp.root_filter_partition(n, word) == partition,
                    (n, area, "principal root-filter partition"))
            require(gsp.path_from_partition(n, partition) == word,
                    (n, area, "principal inverse path"))
        alpha = haa.alternating_sum(partition)
        even_sum = haa.odd_even_sums(partition)[1]
        if partition and partition[0] == 2 * n - 1:
            saturation_reason = "full first row forces both corrections to saturate r"
        else:
            require(len(partition) <= 1 and even_sum == 0,
                    (n, area, partition, "final one-row segment"))
            saturation_reason = "empty or one-row partition has r=0"
        rule_rows = {}
        for rule in RULES:
            correction = bco.correction(n, partition, rule)
            statistic = bco.corrected_statistic(n, partition, rule)
            require(correction == even_sum and statistic == N - area,
                    (n, area, rule, correction, even_sum, statistic))
            rule_rows[rule] = {
                "correction": correction,
                "defect_r_minus_c": 0,
                "statistic": statistic,
                "chain_required_statistic": N - area,
            }
        rows.append({
            "area": area,
            "word": word,
            "shape_e_p_q": shape,
            "partition": list(partition),
            "alternating_sum": alpha,
            "even_position_sum": even_sum,
            "root_coordinate_checked": check_coordinates,
            "saturation_reason": saturation_reason,
            "rules": rule_rows,
        })
    return {
        "n": n,
        "chain": "P_n",
        "chain_vertices": len(rows),
        "all_areas_covered_exactly_once": True,
        "root_coordinates_checked_for_every_vertex": check_coordinates,
        "both_named_rules_realize_the_complete_longest_string": True,
        "rows": rows,
        "global_candidate_polynomials_are_not_thereby_proved_correct": True,
        "complete_target_path_decomposition_claimed": False,
    }


def principal_regression(max_n: int = 30, coordinate_max_n: int = 12) -> dict:
    """Finite regression; arbitrary-order scope comes from the proof, not this table."""
    require(type(max_n) is int and 5 <= max_n <= 30, max_n)
    require(type(coordinate_max_n) is int and 5 <= coordinate_max_n <= max_n,
            coordinate_max_n)
    orders = []
    for n in range(3, max_n + 1):
        certificate = principal_chain_certificate(n, n <= coordinate_max_n)
        require(certificate["both_named_rules_realize_the_complete_longest_string"], n)
        orders.append({
            "n": n,
            "vertices_checked": certificate["chain_vertices"],
            "root_coordinates_checked_for_every_vertex": n <= coordinate_max_n,
            "both_rules_have_zero_defect_at_every_vertex": True,
            "chain_sha256": hashlib.sha256(
                json.dumps([row["word"] for row in certificate["rows"]],
                           ensure_ascii=False, separators=(",", ":")).encode()
            ).hexdigest(),
        })
    return {
        "orders": orders,
        "shape_word_and_area_orders_checked": [3, max_n],
        "all_root_coordinates_orders_checked": [3, coordinate_max_n],
        "target_file_read": False,
        "finite_checks_are_not_general_proof": True,
    }


def chain_choice_control(n: int) -> dict:
    """Show that longest-chain length and saturation do not select H_n."""
    validate_order(n)
    H = hpe.half_poset_chain(n)
    P = pc.principal_chain(n)
    validate_longest_chain(n, H, "H_n")
    validate_longest_chain(n, P, "P_n")
    require(H[1] != P[1], (n, "area-one chains must differ"))
    require(H[n - 1] != P[n - 1], (n, "first-failure area chains must differ"))
    H_first = prefix_partition(n, 1)
    P_first = gsp.root_filter_partition(n, P[1])
    H_failure = prefix_partition(n, n - 1)
    P_at_failure = gsp.root_filter_partition(n, P[n - 1])
    require((H_first, H_failure) != (P_first, P_at_failure), n)
    for rule in RULES:
        require(bco.corrected_statistic(n, H_first, rule) == n * n - 1, (n, rule))
        require(bco.corrected_statistic(n, P_first, rule) == n * n - 1, (n, rule))
        require(bco.corrected_statistic(n, H_failure, rule) == n * n - n - 1,
                (n, rule, "H failure"))
        require(bco.corrected_statistic(n, P_at_failure, rule) == n * n - n + 1,
                (n, rule, "P success"))
    return {
        "n": n,
        "H_area_one_word": H[1],
        "P_area_one_word": P[1],
        "H_area_one_partition": list(H_first),
        "P_area_one_partition": list(P_first),
        "H_partition_at_area_n_minus_1": list(H_failure),
        "P_partition_at_area_n_minus_1": list(P_at_failure),
        "both_candidates_succeed_on_P_at_that_area": True,
        "both_candidates_fail_on_H_at_that_area": True,
        "length_and_saturation_uniquely_select_H": False,
        "H_failure_excludes_all_chain_realizations": False,
        "P_realization_repairs_the_global_candidate_polynomial": False,
    }


def build_analysis(max_n: int = 9) -> dict:
    """Build the deterministic, target-free Round-62 witness."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    h_prefixes = [prefix_certificate(n) for n in range(3, 31)]
    principal_details = [principal_chain_certificate(n) for n in range(3, max_n + 1)]
    regression = principal_regression(30, 12)
    controls = [chain_choice_control(n) for n in range(3, max_n + 1)]
    require(all(row["first_failure_area"] == row["n"] - 1 for row in h_prefixes),
            "H_n first-failure formula")
    require(all(row["exponent_deficit_at_first_failure"] == 2 for row in h_prefixes),
            "H_n deficit formula")
    return {
        "metadata": {
            "witness_kind": "explicit-longest-chain-statistics-round62-v1",
            "round": 62,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/显式最长链上的候选统计量.md",
            "H_prefix_partition_formula_proved": True,
            "H_first_failure_formula_proved": True,
            "P_complete_longest_string_realization_proved": True,
            "chain_choice_nonuniqueness_control_included": True,
            "uses_C002": False,
            "uses_Gaussian_second_exponent_marginal": False,
            "H_prefix_forced_in_arbitrary_target_decomposition": False,
            "other_nonlocal_statistics_excluded": False,
            "global_candidate_exclusions_T061_T063_unchanged": True,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {
            "max_n": max_n,
            "H_prefix_closed_formula_orders": [3, 30],
            "P_detail_orders": [3, max_n],
            "P_shape_and_arithmetic_orders": [3, 30],
            "P_all_root_coordinate_orders": [3, 12],
        },
        "general_formulas": {
            "H_prefix_word": "(NE)^n at a=0; (NE)^(n-1-a)N^2E(NE)^(a-1)E for 1<=a<=n-1",
            "H_prefix_area_cells": "{(i,i+1):n-1-a<=i<=n-2}",
            "H_prefix_partition": "delete the last shifted cell in one-based rows n-a,...,n-1",
            "H_candidate_before_first_failure": "c=r and s=N-a for 0<=a<=n-2",
            "H_candidate_at_first_failure": "a=n-1, c=r-1, s=N-n-1; chain requires N-n+1",
            "P_shape": "(NE)^(e-1)N^pEN^q, p+q=2n-2e+1",
            "P_partition": "delta_n's first e-1 rows followed by q+1; empty at the terminal",
            "P_area": "(n-e)^2+p-1",
            "P_candidate": "c=r and s=N-area at every vertex for both named rules",
            "conditional_H_defect_constraint": "if s=|mu|-2d and H_n realizes the longest string, d=0 throughout the prefix",
        },
        "H_prefix_certificates": h_prefixes,
        "P_chain_certificates": principal_details,
        "P_chain_regression": regression,
        "chain_choice_controls": controls,
        "summary": {
            "H_prefix_orders_checked": [3, 30],
            "P_detail_orders_checked": [3, max_n],
            "P_regression_orders_checked": [3, 30],
            "H_first_failure_area": "n-1",
            "H_candidate_exponent_at_first_failure": "N-n-1",
            "H_chain_required_exponent_at_first_failure": "N-n+1",
            "H_exponent_deficit": 2,
            "P_longest_string_realized_by_both_candidates": True,
            "H_low_prefix_is_not_forced_by_length_or_saturation": True,
            "target_audit_in_this_witness": False,
            "global_candidate_polynomials_rehabilitated": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis(raw.get("generation", {}).get("max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=9)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
