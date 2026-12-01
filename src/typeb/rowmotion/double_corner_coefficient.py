#!/usr/bin/env python3
"""Round 61: double-corner classification and the second exact coefficient.

For either named boundary correction from Round 60, the coefficient of
t^(N-2) is one at n=2 and binomial(n-1,2) for every n>=3.  The proof classifies
all size N-2 fitted strict partitions as deletions of the last shifted cell in
two distinct staircase rows.

The unique longest SL2-string forces the unique path of area N-2 to have second
exponent 2.  By q,t symmetry the target coefficient at area 2 and exponent N-2
is one.  Thus the same two candidates fail independently at this second layer
for every n>=4.  This uses no C002 assumption, saved target coefficient, or
solver.  It does not exclude unrelated nonlocal statistics.

The deterministic build and verifier are target-free.  target_audit is a
separate finite comparison with the saved targets and retains their provenance
limits.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import boundary_correction_obstruction as bco
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import global_strict_partition as gsp
from typeb.rowmotion import high_area_alternating as haa

Partition = tuple[int, ...]
Cell = tuple[int, int]
VerificationError = bco.VerificationError
require = bco.require
RULES = bco.RULES


def double_corner_partitions(n: int) -> list[tuple[int, int, Partition, tuple[Cell, Cell]]]:
    """Return all two-row last-cell deletions of the shifted staircase."""
    bco.validate_order(n)
    require(n >= 2, n)
    delta = gsp.staircase(n)
    out = []
    for first in range(1, n + 1):
        for second in range(first + 1, n + 1):
            changed = list(delta)
            cells = []
            for row in (first, second):
                part = delta[row - 1]
                cells.append((row - 1, row - 1 + part - 1))
                changed[row - 1] = 0 if row == n else changed[row - 1] - 1
            partition = tuple(part for part in changed if part)
            bco.validate_fitted_partition(n, partition)
            require(sum(partition) == n * n - 2, (n, first, second, partition))
            require(elo.shifted_cells(delta) - elo.shifted_cells(partition)
                    == set(cells), (n, first, second, partition, cells))
            out.append((first, second, partition, (cells[0], cells[1])))
    require(len(out) == n * (n - 1) // 2, (n, len(out)))
    require(len({row[2] for row in out}) == len(out), (n, "double corners must be distinct"))
    return out


def expected_second_coefficient(n: int) -> int:
    """The proved candidate coefficient at N-2, including the n=2 exception."""
    require(type(n) is int and n >= 2, n)
    return 1 if n == 2 else (n - 1) * (n - 2) // 2


def second_coefficient_certificate(n: int, rule: str) -> dict:
    """Replay the arbitrary-order double-corner proof for one named rule."""
    require(type(n) is int and n >= 2, n)
    require(rule in RULES, rule)
    N = n * n
    rows = []
    saturated_count = 0
    first_row_count = 0
    for first, second, partition, cells in double_corner_partitions(n):
        c = bco.correction(n, partition, rule)
        even_sum = haa.odd_even_sums(partition)[1]
        statistic = bco.corrected_statistic(n, partition, rule)
        if first > 1:
            require(partition[0] == 2 * n - 1, (n, first, second, partition))
            require(c == even_sum and statistic == N - 2,
                    (n, rule, first, second, partition, c, even_sum, statistic))
            saturated_count += 1
            case = "two noninitial rows: full saturation"
        elif n >= 3:
            require(partition[0] == 2 * n - 2, (n, first, second, partition))
            require(even_sum >= 2, (n, first, second, partition, even_sum))
            require(c == even_sum - 1 and statistic == N - 4,
                    (n, rule, first, second, partition, c, even_sum, statistic))
            first_row_count += 1
            case = "initial row participates: one unit of deficit"
        else:
            require((first, second, partition) == (1, 2, (2,)),
                    (n, first, second, partition))
            require(c == even_sum == 0 and statistic == N - 2,
                    (n, rule, partition, c, even_sum, statistic))
            saturated_count += 1
            case = "n=2 exceptional empty even-position sum"
        rows.append({
            "deleted_rows_one_based": [first, second],
            "deleted_shifted_cells": [list(cell) for cell in cells],
            "partition": list(partition),
            "even_position_sum": even_sum,
            "correction": c,
            "defect": even_sum - c,
            "statistic": statistic,
            "case": case,
        })
    expected = expected_second_coefficient(n)
    require(saturated_count == expected, (n, rule, saturated_count, expected))
    if n >= 3:
        require(first_row_count == n - 1, (n, rule, first_row_count))
    longest = bco.longest_string_certificate(n)
    require(longest["forced_low_area_terms_after_symmetry"][2] == [2, N - 2, 1],
            (n, "area-two longest-string coefficient"))
    return {
        "n": n,
        "rule": rule,
        "double_corner_partitions": len(rows),
        "coefficient_at_N_minus_2": expected,
        "required_target_coefficient_at_area_2_exponent_N_minus_2": 1,
        "is_independent_second_layer_counterexample": expected != 1,
        "first_layer_obstruction_already_applies": n >= 3,
        "proof_uses_C002": False,
        "proof_uses_saved_target_coefficients": False,
        "proof_uses_Gaussian_second_exponent_marginal": False,
        "obstruction_source": "unique longest SL2-string at high depth 2 and q,t symmetry",
        "rows": rows,
    }


def double_corner_regression(max_n: int = 9) -> dict:
    """Compare the closed classification and coefficients with full enumeration."""
    require(type(max_n) is int and 2 <= max_n <= 9, max_n)
    orders = []
    for n in range(2, max_n + 1):
        N = n * n
        partitions = gsp.fitted_strict_partitions(n)
        closed = {row[2] for row in double_corner_partitions(n)}
        enumerated = {partition for partition in partitions if sum(partition) == N - 2}
        require(closed == enumerated, (n, "double-corner classification mismatch"))
        row = {
            "n": n,
            "fitted_partitions_checked": len(partitions),
            "size_N_minus_2_partitions_checked": len(closed),
            "closed_double_corner_family_equals_independent_enumeration": True,
        }
        for rule in RULES:
            statistics = collections.Counter(
                bco.corrected_statistic(n, partition, rule) for partition in partitions
            )
            certificate = second_coefficient_certificate(n, rule)
            require(statistics[N - 2] == certificate["coefficient_at_N_minus_2"]
                    == expected_second_coefficient(n),
                    (n, rule, statistics[N - 2]))
            row[rule] = {
                "coefficient_at_N_minus_2": statistics[N - 2],
                "matches_arbitrary_order_certificate": True,
            }
        orders.append(row)
    return {
        "orders": orders,
        "target_file_read": False,
        "finite_checks_are_not_general_proof": True,
        "general_proof": "文档/定理/双删角与第二系数.md",
    }


def target_audit(max_n: int = 6, target_path: str | Path = "data/polynomials.json") -> dict:
    """Finite post-proof target comparison; never called by build or verify."""
    require(type(max_n) is int and 2 <= max_n <= 6, max_n)
    targets = research.load_targets(target_path)
    orders = []
    for n in range(2, max_n + 1):
        N = n * n
        target = targets[n]
        require(target[(N - 2, 2)] == 1 and target[(2, N - 2)] == 1,
                (n, "saved target high/low second-layer coefficients"))
        row = {
            "n": n,
            "target_high_area_N_minus_2_exponent_2": target[(N - 2, 2)],
            "target_area_2_exponent_N_minus_2": target[(2, N - 2)],
        }
        for rule in RULES:
            candidate = bco.candidate_terms(n, rule)
            observed = candidate[(2, N - 2)]
            require(observed == expected_second_coefficient(n),
                    (n, rule, observed, "candidate area-two coefficient"))
            row[rule] = {
                "candidate_area_2_exponent_N_minus_2": observed,
                "differs_from_saved_target_at_this_position": observed != target[(2, N - 2)],
            }
        orders.append(row)
    return {
        "orders": orders,
        "target_file_read": True,
        "target_used_only_for_finite_post_proof_audit": True,
        "saved_target_provenance_not_independently_recomputed": True,
        "arbitrary_order_proof_does_not_use_this_audit": True,
    }


def build_analysis(max_n: int = 9) -> dict:
    """Build the deterministic, target-free Round-61 witness."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    certificates = [second_coefficient_certificate(n, rule)
                    for n in range(2, 31) for rule in RULES]
    require(all(row["coefficient_at_N_minus_2"] == expected_second_coefficient(row["n"])
                for row in certificates), "second-coefficient formula")
    require(all(row["is_independent_second_layer_counterexample"]
                for row in certificates if row["n"] >= 4), "second-layer scope")
    regression = double_corner_regression(max_n)
    return {
        "metadata": {
            "witness_kind": "double-corner-second-coefficient-round61-v1",
            "round": 61,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/双删角与第二系数.md",
            "double_corner_classification_proved": True,
            "second_coefficient_formula_proved": True,
            "independent_second_layer_obstruction_begins_at_n": 4,
            "uses_C002": False,
            "uses_Gaussian_second_exponent_marginal": False,
            "other_nonlocal_statistics_excluded": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {"max_n": max_n, "closed_formula_orders": [2, 30]},
        "general_formulas": {
            "size_N_minus_2_partition_count": "binomial(n,2) for n>=2",
            "candidate_coefficient_at_N_minus_2": "1 at n=2; binomial(n-1,2) for n>=3",
            "required_target_coefficient_at_area_2_exponent_N_minus_2":
                "1 from the unique longest SL2-string and q,t symmetry",
            "initial_row_double_corners": "n-1 objects with c=r-1 for n>=3",
            "noninitial_row_double_corners": "binomial(n-1,2) objects with c=r",
        },
        "second_coefficient_certificates": certificates,
        "double_corner_regression": regression,
        "summary": {
            "orders_enumerated": [2, max_n],
            "closed_formula_orders_checked": [2, 30],
            "double_corner_partitions_at_max_n": max_n * (max_n - 1) // 2,
            "candidate_coefficients_n2_through_n9": [expected_second_coefficient(n)
                                                       for n in range(2, 10)],
            "required_target_coefficient": 1,
            "independent_second_layer_obstruction_begins_at_n": 4,
            "former_Gaussian_t_marginal_argument_used": False,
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
