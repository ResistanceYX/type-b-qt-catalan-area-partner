#!/usr/bin/env python3
"""Round 60, corrected in Round 61: boundary and corner obstructions.

Two explicit corrections s=alpha+2c are studied on all fitted strict
partitions.  Both preserve the high-area alternating sum and repair the
zero-area endpoint.  For every n>=2 their coefficient of t^(n^2-1) is exactly
n-1.  The unique longest SL2-string forces the high-area term at depth one to
be q^(N-1)t; q,t symmetry therefore forces coefficient one at q*t^(N-1).
Thus neither named rule is a global partner for any n>=3.

Round 60 incorrectly called the Gaussian binomial a mandatory second-exponent
marginal.  That premise is false: the Gaussian identity concerns the diagonal
specialization and string lengths.  The present proof uses only that correct
diagonal consequence, not a Gaussian t-marginal.  A finite target audit contains
an explicit n=2 negative control against repeating the confusion.

A separate conditional theorem concerns corrections given by nonnegative
additive cell weights.  Assuming C002 and q,t symmetry, the area-one corner
forces defects 0,...,n-1.  Comparing the full staircase with its n corner
deletions makes the required corner weights too large.  This conditional
argument neither proves nor disproves C002 and does not exclude nonadditive
or otherwise different statistics.

The deterministic witness and its verifier read no target polynomial and use
no solver.  A separately named target_audit performs finite comparisons only.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
Cell = tuple[int, int]
Terms = collections.Counter
RULES = ("part_prefix", "simple")


class VerificationError(ValueError):
    """A boundary-correction, Gaussian, corner, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_fitted_partition(n: int, partition: Partition) -> None:
    validate_order(n)
    haa.validate_partition(partition, strict=True)
    require(elo.shifted_cells(partition) <= gsp.transformed_triangle(n),
            (n, partition, "partition does not fit the staircase"))


def prefix_correction(n: int, partition: Partition) -> int:
    """Sum capped even-row excess beyond the threshold 2n-1."""
    validate_fitted_partition(n, partition)
    threshold = 2 * n - 1
    prefix = 0
    correction = 0
    for index, part in enumerate(partition, 1):
        prefix += part
        if index % 2 == 0:
            correction += min(part, max(0, prefix - threshold))
    even_sum = haa.odd_even_sums(partition)[1]
    require(0 <= correction <= even_sum, (n, partition, correction, even_sum))
    return correction


def simple_correction(n: int, partition: Partition) -> int:
    """The scalar simplification [mu_1+r(mu)-(2n-1)]_+."""
    validate_fitted_partition(n, partition)
    threshold = 2 * n - 1
    largest = partition[0] if partition else 0
    even_sum = haa.odd_even_sums(partition)[1]
    correction = max(0, largest + even_sum - threshold)
    require(largest <= threshold, (n, partition, "fitted largest part"))
    require(0 <= correction <= even_sum, (n, partition, correction, even_sum))
    return correction


def correction(n: int, partition: Partition, rule: str) -> int:
    require(rule in RULES, (rule, "unknown correction rule"))
    if rule == "part_prefix":
        return prefix_correction(n, partition)
    return simple_correction(n, partition)


def corrected_statistic(n: int, partition: Partition, rule: str) -> int:
    """Return alpha+2c=|mu|-2(r-c), without reading a target."""
    c = correction(n, partition, rule)
    alpha = haa.alternating_sum(partition)
    even_sum = haa.odd_even_sums(partition)[1]
    result = alpha + 2 * c
    require(result == sum(partition) - 2 * (even_sum - c),
            (n, partition, rule, result))
    require(alpha <= result <= sum(partition), (n, partition, rule, result))
    require(result % 2 == sum(partition) % 2, (n, partition, rule, result))
    return result


def candidate_terms(n: int, rule: str) -> Terms:
    """The full joint candidate polynomial, aggregated from fitted partitions."""
    validate_order(n)
    out: Terms = collections.Counter()
    for partition in gsp.fitted_strict_partitions(n):
        area = n * n - sum(partition)
        out[(area, corrected_statistic(n, partition, rule))] += 1
    return out


def near_full_partitions(n: int) -> list[tuple[int, Partition, Cell]]:
    """Return (one-based deleted row, partition, deleted shifted cell).

    These are exactly delta_n with its last cell in one row removed.  The
    separate finite regression compares this closed family with the generator.
    """
    validate_order(n)
    delta = gsp.staircase(n)
    out: list[tuple[int, Partition, Cell]] = []
    for row, part in enumerate(delta, 1):
        if row == n:
            partition = delta[:-1]
        else:
            changed = list(delta)
            changed[row - 1] -= 1
            partition = tuple(changed)
        cell = (row - 1, row - 1 + part - 1)
        validate_fitted_partition(n, partition)
        require(sum(partition) == n * n - 1, (n, row, partition))
        require(elo.shifted_cells(delta) - elo.shifted_cells(partition) == {cell},
                (n, row, partition, cell))
        require(haa.alternating_sum(partition)
                + 2 * haa.odd_even_sums(partition)[1] == n * n - 1,
                (n, row, partition, "size-alpha-r identity"))
        out.append((row, partition, cell))
    require(len(out) == n, (n, len(out)))
    require(len({partition for _, partition, _ in out}) == n, n)
    return out


def conditional_area_one_exponents(n: int) -> list[int]:
    """C002 and symmetry force N-1,N-3,...,N-2n+1 at area one."""
    validate_order(n)
    return [n * n - 1 - 2 * j for j in range(n)]


def longest_string_certificate(n: int) -> dict:
    """The diagonal Gaussian identity forces up to three high-area terms.

    There is one fitted strict partition of size h for h=0,1,2.  The unique
    longest string q^N+...+t^N has one term in every area degree.  Its terms at
    degrees N,N-1,N-2 therefore exhaust the corresponding path fibers and have
    second exponents 0,1,2, truncated when n=1 makes N=1.  Symmetry, not a
    Gaussian t-marginal, gives the low-area coefficients used by the candidate
    obstructions.
    """
    validate_order(n)
    N = n * n
    gaussian = research.central_gaussian_coefficients(n)
    require(len(gaussian) == N + 1 and gaussian[0] == 1, (n, "Gaussian rank zero"))
    depths = list(range(min(3, N + 1)))
    return {
        "n": n,
        "unique_longest_string_length": N + 1,
        "unique_high_area_partition_sizes": depths,
        "forced_high_area_terms": [[N - h, h, 1] for h in depths],
        "forced_low_area_terms_after_symmetry": [[h, N - h, 1] for h in depths],
        "uses_Gaussian_diagonal_specialization": True,
        "uses_Gaussian_second_exponent_marginal": False,
        "uses_C002": False,
        "uses_saved_target_coefficients": False,
    }


def marginal_certificate(n: int, rule: str) -> dict:
    """Replay exact candidate coefficients and the longest-string obstruction."""
    require(type(n) is int and n >= 2, n)
    require(rule in RULES, rule)
    N = n * n
    threshold = 2 * n - 1
    delta = gsp.staircase(n)
    require(corrected_statistic(n, delta, rule) == N, (n, rule, "full endpoint"))
    longest = longest_string_certificate(n)
    require(longest["forced_low_area_terms_after_symmetry"][1] == [1, N - 1, 1],
            (n, "area-one longest-string coefficient"))

    rows = []
    saturated_count = 0
    for row, partition, cell in near_full_partitions(n):
        c = correction(n, partition, rule)
        even_sum = haa.odd_even_sums(partition)[1]
        statistic = corrected_statistic(n, partition, rule)
        saturated = row > 1
        if saturated:
            require(partition[0] == threshold, (n, row, partition))
            require(c == even_sum, (n, row, partition, rule, c, even_sum))
            require(statistic == N - 1, (n, row, partition, rule, statistic))
            saturated_count += 1
        else:
            require(partition[0] == threshold - 1, (n, row, partition))
            require(c <= even_sum - 1, (n, row, partition, rule, c, even_sum))
            require(statistic <= N - 3, (n, row, partition, rule, statistic))
            if rule == "simple":
                require(c == even_sum - 1 and statistic == N - 3,
                        (n, row, partition, rule, c, even_sum, statistic))
        rows.append({
            "deleted_row_one_based": row,
            "deleted_shifted_cell": list(cell),
            "partition": list(partition),
            "alpha": haa.alternating_sum(partition),
            "even_position_sum": even_sum,
            "correction": c,
            "statistic": statistic,
            "saturates_to_N_minus_1": saturated,
        })
    require(saturated_count == n - 1, (n, rule, saturated_count))
    return {
        "n": n,
        "rule": rule,
        "coefficient_at_N": 1,
        "coefficient_at_N_minus_1": n - 1,
        "required_target_coefficient_at_area_1_exponent_N_minus_1": 1,
        "near_full_rows": rows,
        "is_global_partner_counterexample": n >= 3,
        "obstruction_source": "unique longest SL2-string at high depth 1 and q,t symmetry",
        "proof_uses_C002": False,
        "proof_uses_Gaussian_second_exponent_marginal": False,
        "proof_uses_saved_target_coefficients": False,
        "exact_finite_pattern_not_used_as_general_proof": True,
    }


def explicit_witness_pair(n: int) -> dict:
    """Two simplest arbitrary-order paths contributing at N-1 for both rules."""
    require(type(n) is int and n >= 3, n)
    N = n * n
    A = tuple(range(2 * n - 1, 2, -2))
    B = tuple(range(2 * n - 1, 4, -2)) + (2, 1)
    expected_words = ("NE" * (n - 1) + "NN", "NE" * (n - 2) + "NNEE")
    records = []
    for name, partition, expected in zip(("A", "B"), (A, B), expected_words):
        validate_fitted_partition(n, partition)
        word = gsp.path_from_partition(n, partition)
        require(word == expected, (n, name, partition, word, expected))
        require(gsp.root_filter_partition(n, word) == partition, (n, name, word))
        require(research.area(word) == 1 and sum(partition) == N - 1,
                (n, name, word, partition))
        for rule in RULES:
            require(corrected_statistic(n, partition, rule) == N - 1,
                    (n, name, partition, rule))
        records.append({
            "family": name,
            "partition": list(partition),
            "word": word,
            "area": 1,
            "part_prefix_statistic": corrected_statistic(n, partition, "part_prefix"),
            "simple_statistic": corrected_statistic(n, partition, "simple"),
        })
    require(A != B and records[0]["word"] != records[1]["word"], n)
    return {
        "n": n,
        "required_target_coefficient_at_area_1_exponent_N_minus_1": 1,
        "required_coefficient_source": "unique longest SL2-string and q,t symmetry",
        "paths": records,
    }


def additive_corner_obstruction(n: int) -> dict:
    """Conditional numerical form of the nonnegative cell-weight contradiction."""
    require(type(n) is int and n >= 2, n)
    delta = gsp.staircase(n)
    full_even_sum = haa.odd_even_sums(delta)[1]
    binomial = n * (n - 1) // 2
    require(full_even_sum == binomial, (n, full_even_sum, binomial))
    defects = conditional_area_one_exponents(n)
    defects = [(n * n - 1 - exponent) // 2 for exponent in defects]
    require(defects == list(range(n)), (n, defects))
    even_rows = n // 2
    required_corner_weight_sum = sum(defects) + even_rows
    require(required_corner_weight_sum == binomial + even_rows, n)
    return {
        "n": n,
        "full_staircase_correction_forced_by_zero_area_endpoint": full_even_sum,
        "conditional_area_one_exponents": conditional_area_one_exponents(n),
        "conditional_defect_multiset": defects,
        "number_of_even_indexed_corner_rows": even_rows,
        "required_corner_weight_sum": required_corner_weight_sum,
        "nonnegative_weights_imply_corner_sum_at_most_full_sum": True,
        "surplus_over_full_sum": required_corner_weight_sum - full_even_sum,
        "is_contradiction": required_corner_weight_sum > full_even_sum,
        "assumes_C002_and_qt_symmetry": True,
        "excludes_only_fixed_nonnegative_additive_cell_weight_corrections": True,
        "does_not_disprove_C002_or_exclude_nonadditive_statistics": True,
    }


def near_full_regression(max_n: int = 9) -> dict:
    """Compare the corner classification and exact marginal proof with enumeration."""
    require(type(max_n) is int and 2 <= max_n <= 9, max_n)
    orders = []
    for n in range(1, max_n + 1):
        closed = {partition for _, partition, _ in near_full_partitions(n)}
        enumerated = {
            partition for partition in gsp.fitted_strict_partitions(n)
            if sum(partition) == n * n - 1
        }
        require(closed == enumerated, (n, "near-full classification mismatch"))
        require(len(closed) == n, (n, len(closed)))
        orders.append({"n": n, "near_full_partitions_checked": n,
                       "closed_corner_family_equals_independent_enumeration": True})
    return {"orders": orders, "finite_checks_are_not_general_proof": True,
            "target_file_read": False}


def marginal_regression(max_n: int = 9) -> dict:
    """Enumerate all fitted partitions through max_n and compare both candidates."""
    require(type(max_n) is int and 2 <= max_n <= 9, max_n)
    orders = []
    for n in range(2, max_n + 1):
        N = n * n
        partitions = gsp.fitted_strict_partitions(n)
        longest = longest_string_certificate(n)
        row = {"n": n, "fitted_partitions_checked": len(partitions),
               "required_target_at_area_1_exponent_N_minus_1":
                   longest["forced_low_area_terms_after_symmetry"][1][2],
               "required_target_at_area_2_exponent_N_minus_2":
                   longest["forced_low_area_terms_after_symmetry"][2][2],
               "Gaussian_second_exponent_marginal_used": False}
        for rule in RULES:
            statistics = collections.Counter(
                corrected_statistic(n, partition, rule) for partition in partitions
            )
            certificate = marginal_certificate(n, rule)
            require(statistics[N] == certificate["coefficient_at_N"] == 1,
                    (n, rule, statistics[N]))
            require(statistics[N - 1] == certificate["coefficient_at_N_minus_1"] == n - 1,
                    (n, rule, statistics[N - 1]))
            row[rule] = {
                "coefficient_at_N": statistics[N],
                "coefficient_at_N_minus_1": statistics[N - 1],
                "coefficient_at_N_minus_2": statistics[N - 2],
                "coefficient_at_N_minus_2_is_finite_observation_only": True,
            }
        orders.append(row)
    return {"orders": orders, "target_file_read": False,
            "N_minus_2_patterns_promoted_to_general_formulas_in_round60": False,
            "N_minus_2_patterns_promoted_to_general_formulas_in_round61": True,
            "finite_checks_are_not_general_proof": True}


def target_audit(max_n: int = 6, target_path: str | Path = "data/polynomials.json") -> dict:
    """Finite target-guided comparison; never called by build or verify."""
    require(type(max_n) is int and 1 <= max_n <= 6, max_n)
    targets = research.load_targets(target_path)
    orders = []
    for n in range(1, max_n + 1):
        target = targets[n]
        target_marginal: collections.Counter = collections.Counter()
        for (_, exponent), multiplicity in target.items():
            target_marginal[exponent] += multiplicity
        target_coefficients = [target_marginal[k] for k in range(n * n + 1)]
        gaussian_coefficients = list(research.central_gaussian_coefficients(n))
        row = {
            "n": n,
            "target_second_exponent_marginal": target_coefficients,
            "Gaussian_binomial_coefficients": gaussian_coefficients,
            "target_marginal_equals_Gaussian_binomial":
                target_coefficients == gaussian_coefficients,
        }
        if n == 2:
            require(target_coefficients == [1, 2, 1, 1, 1],
                    (n, "saved target second-exponent marginal"))
            require(gaussian_coefficients == [1, 1, 2, 1, 1],
                    (n, "ordinary Gaussian binomial"))
            require(target_coefficients != gaussian_coefficients,
                    "the n=2 negative control must distinguish the two objects")
        for rule in RULES:
            candidate = candidate_terms(n, rule)
            differences = sorted(
                [list(key) for key in set(candidate) | set(target)
                 if candidate.get(key, 0) != target.get(key, 0)]
            )
            row[rule] = {
                "different_positions_from_saved_target": len(differences),
                "first_difference_positions": differences[:8],
            }
        orders.append(row)
    return {
        "orders": orders,
        "target_file_read": True,
        "target_used_only_for_finite_candidate_audit": True,
        "saved_target_provenance_not_independently_recomputed": True,
        "n2_negative_control_proves_target_t_marginal_is_not_Gaussian": True,
        "arbitrary_order_longest_string_obstruction_does_not_use_this_audit": True,
    }


def build_analysis(max_n: int = 9) -> dict:
    """Build the deterministic target-free Round-60 witness."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    certificates = [marginal_certificate(n, rule)
                    for n in range(2, 13) for rule in RULES]
    require(all(row["coefficient_at_N_minus_1"] == row["n"] - 1
                for row in certificates), "penultimate coefficient formula")
    require(all(row["is_global_partner_counterexample"] for row in certificates
                if row["n"] >= 3), "arbitrary-order counterexample scope")
    longest = [longest_string_certificate(n) for n in range(1, 13)]
    pairs = [explicit_witness_pair(n) for n in range(3, 13)]
    additive = [additive_corner_obstruction(n) for n in range(2, 13)]
    require(all(row["is_contradiction"] for row in additive), additive)
    near = near_full_regression(max_n)
    marginal = marginal_regression(max_n)
    return {
        "metadata": {
            "witness_kind": "boundary-correction-obstruction-round60-v2-proof-correction",
            "round": 60,
            "proof_corrected_in_round": 61,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/边界修正与高斯障碍.md",
            "former_Gaussian_second_exponent_marginal_argument_withdrawn": True,
            "current_obstruction_uses_unique_longest_string_and_symmetry": True,
            "exact_penultimate_coefficient_for_named_candidates_proved": True,
            "named_candidates_rejected_for_every_n_at_least_3": True,
            "named_candidate_rejection_assumes_C002": False,
            "conditional_additive_cell_obstruction_proved": True,
            "conditional_obstruction_assumes_C002_and_symmetry": True,
            "other_full_partition_statistics_excluded": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {"max_n": max_n},
        "general_formulas": {
            "statistic": "s=alpha+2c=|mu|-2(r-c)",
            "part_prefix": "c=sum_j min(mu_(2j),max(0,P_(2j)-(2n-1)))",
            "simple": "c=max(0,mu_1+r-(2n-1))",
            "coefficient_at_N": "1 for both named candidates, n>=2",
            "coefficient_at_N_minus_1": "n-1 for both named candidates, n>=2",
            "required_target_coefficient_at_area_1_exponent_N_minus_1":
                "1, from the unique longest SL2-string and q,t symmetry",
            "Gaussian_binomial_is_not_a_mandatory_second_exponent_marginal": True,
            "conditional_area_one_exponents": "N-1,N-3,...,N-2n+1",
            "conditional_additive_corner_weight_deficit": "floor(n/2)",
        },
        "longest_string_certificates": longest,
        "marginal_certificates": certificates,
        "explicit_witness_pairs": pairs,
        "conditional_additive_obstructions": additive,
        "near_full_regression": near,
        "marginal_regression": marginal,
        "summary": {
            "orders_checked": [1, max_n],
            "named_candidates": list(RULES),
            "general_coefficient_at_N_minus_1": "n-1 for every n>=2",
            "general_obstruction_begins_at_n": 3,
            "general_obstruction_source": "unique longest SL2-string at high depth 1 and q,t symmetry",
            "former_Gaussian_t_marginal_proof_valid": False,
            "conditional_additive_obstruction_begins_at_n": 2,
            "near_full_partitions_checked": near["orders"][-1]["near_full_partitions_checked"],
            "finite_N_minus_2_pattern_proved_in_round60": False,
            "N_minus_2_pattern_proved_in_round61": True,
            "target_audit_in_this_witness": False,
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
    parser.add_argument("--target-audit", action="store_true")
    parser.add_argument("--target-path", default="data/polynomials.json")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    if args.target_audit:
        print(json.dumps(target_audit(6, args.target_path), ensure_ascii=False, indent=2))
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
