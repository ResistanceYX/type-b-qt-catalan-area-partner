#!/usr/bin/env python3
"""Round 55: endpoint--length linear obstructions for the truncated chains.

Only two proved specializations are used: the Type-B area marginal and the
Gaussian diagonal specialization.  If x[m,L] is any nonnegative REAL family of
SL2-string parameters, put M=m+L-1, N=n^2, and define

  A(a)=sum_{m<=a<=M} x[m,L],   C(L)=sum_m x[m,L].

The two identities

  A(0)+A(N-3)-2*C(N+1)-C(N-3)=0,
  A(0)+A(N-5)-2*C(N+1)-C(N-3)-C(N-5)=0

are weighted sums of nonnegative per-string weights.  The Q^- and P^- strings
have weight one in the first and second identity, respectively, so their
coefficients must vanish.  Integrality is unnecessary.  The formal certificate
and witness builder read no target polynomial and use no solver, matching, or
total-degree hypothesis.  Exploratory LP/MILP was used only to discover candidate
weights; no exploratory solver output is a proof input.

The needed high-area values are A(N-j)=p_distinct(j) for 0<=j<2*n.  The proof
uses the shifted-Young-diagram description of filters in the Type-B root poset.
Finite enumerations in this file are independent regressions, not the proof.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from functools import lru_cache
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import external_integral_augmentation as eia
from typeb.rowmotion import optimal_cover_strings as ocs


class VerificationError(ValueError):
    """An endpoint identity, root-filter check, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


@lru_cache(maxsize=None)
def distinct_partition_counts(max_size: int) -> tuple[int, ...]:
    """Number of partitions of each size into pairwise distinct positive parts."""
    require(type(max_size) is int and max_size >= 0, max_size)
    counts = [0] * (max_size + 1)
    counts[0] = 1
    for part in range(1, max_size + 1):
        for size in range(max_size, part - 1, -1):
            counts[size] += counts[size - part]
    return tuple(counts)


def strict_partitions(size: int) -> list[tuple[int, ...]]:
    """Independent descending-generation of strict partitions, for small sizes."""
    require(type(size) is int and 0 <= size <= 30, size)
    if size == 0:
        return [()]
    out: list[tuple[int, ...]] = []

    def visit(remaining: int, largest: int, prefix: tuple[int, ...]) -> None:
        if remaining == 0:
            out.append(prefix)
            return
        for part in range(min(remaining, largest), 0, -1):
            visit(remaining - part, part - 1, prefix + (part,))

    visit(size, size, ())
    return sorted(out, reverse=True)


def shifted_cells(partition: tuple[int, ...]) -> frozenset[tuple[int, int]]:
    """Shifted Young diagram {(a,a+c):0<=c<lambda_a}."""
    cells = {(a, a + c) for a, part in enumerate(partition) for c in range(part)}
    require(sum(partition) == len(cells), partition)
    require(all(a <= b for a, b in cells), partition)
    for a, b in cells:
        if a:
            require((a - 1, b) in cells, (partition, "left predecessor", (a, b)))
        if a < b:
            require((a, b - 1) in cells, (partition, "lower predecessor", (a, b)))
    return frozenset(cells)


def verify_strict_partition_model(max_size: int = 12) -> dict:
    """Check distinct-partition DP and shifted-diagram closure independently."""
    require(type(max_size) is int and 5 <= max_size <= 20, max_size)
    counts = distinct_partition_counts(max_size)
    partitions_checked = 0
    cells_checked = 0
    for size in range(max_size + 1):
        partitions = strict_partitions(size)
        require(len(partitions) == counts[size], (size, len(partitions), counts[size]))
        require(len(partitions) == len(set(partitions)), (size, "duplicate strict partition"))
        for partition in partitions:
            require(all(left > right for left, right in zip(partition, partition[1:])),
                    (size, partition, "not strict"))
            cells = shifted_cells(partition)
            if size < 2 * 5:  # the common finite boundary regression, n=5
                require(all(a + b <= 2 * 5 - 2 for a, b in cells),
                        (size, partition, "unexpected triangular boundary contact"))
            partitions_checked += 1
            cells_checked += len(cells)
    require((counts[0], counts[3], counts[5]) == (1, 2, 3), counts[:6])
    return {
        "max_size": max_size,
        "strict_partitions_checked": partitions_checked,
        "shifted_cells_checked": cells_checked,
        "distinct_counts": list(counts),
        "p_distinct_0_3_5": [counts[0], counts[3], counts[5]],
        "finite_checks_are_not_general_proof": True,
    }


def high_area_coefficient(n: int, depth: int) -> int:
    """A_n(n^2-depth), in the proved stable range 0<=depth<2*n."""
    validate_order(n)
    require(type(depth) is int and 0 <= depth < 2 * n, (n, depth))
    return distinct_partition_counts(depth)[depth]


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    """Transform a high-area path's root filter to its strict partition."""
    validate_order(n)
    N = n * n
    depth = N - research.area(word)
    require(0 <= depth < 2 * n, (n, word, depth))
    ideal = research.path_cells(word)
    root_filter = research.root_poset_cells(n) - ideal
    transformed = frozenset((i, 2 * n - 1 - j) for i, j in root_filter)
    require(len(transformed) == depth, (n, word, "filter size"))
    lengths = []
    a = 0
    while any(left == a for left, _ in transformed):
        row = sorted(right for left, right in transformed if left == a)
        require(row == list(range(a, a + len(row))), (n, word, "non-contiguous row"))
        lengths.append(len(row))
        a += 1
    partition = tuple(lengths)
    require(all(left > right for left, right in zip(partition, partition[1:])),
            (n, word, partition, "not strict"))
    require(shifted_cells(partition) == transformed, (n, word, partition, "diagram mismatch"))
    return partition


def verify_high_area_against_paths(max_n: int = 8, max_depth: int = 9) -> dict:
    """Independent path/filter enumeration; no target file is involved."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    require(type(max_depth) is int and 5 <= max_depth < 10, max_depth)
    coefficients_checked = 0
    paths_checked = 0
    filter_diagrams_checked = 0
    records = []
    for n in range(5, max_n + 1):
        N = n * n
        area_counts = {}
        partitions_at_depth: dict[int, set[tuple[int, ...]]] = {}
        paths = research.enumerate_paths(n)
        for word in paths:
            area = research.area(word)
            area_counts[area] = area_counts.get(area, 0) + 1
            depth = N - area
            if 0 <= depth <= max_depth and depth < 2 * n:
                partition = root_filter_partition(n, word)
                partitions_at_depth.setdefault(depth, set()).add(partition)
                filter_diagrams_checked += 1
        for depth in range(min(max_depth, 2 * n - 1) + 1):
            actual = area_counts.get(N - depth, 0)
            expected = high_area_coefficient(n, depth)
            require(actual == expected, (n, depth, actual, expected))
            require(partitions_at_depth.get(depth, set()) == set(strict_partitions(depth)),
                    (n, depth, "filter-to-strict-partition bijection"))
            coefficients_checked += 1
        require(area_counts.get(0) == 1, (n, "unique zero-area path"))
        paths_checked += len(paths)
        records.append({"n": n, "paths": len(paths),
                        "depths_checked": [0, min(max_depth, 2 * n - 1)]})
    return {
        "orders_checked": [5, max_n],
        "paths_checked": paths_checked,
        "high_area_coefficients_checked": coefficients_checked,
        "root_filter_diagrams_checked": filter_diagrams_checked,
        "filter_to_strict_partition_bijection_checked": True,
        "records": records,
        "method": "independent path-word, root-filter and shifted-diagram enumeration",
        "finite_checks_are_not_general_proof": True,
    }


def small_gaussian_prefix(n: int) -> tuple[int, int, int, int]:
    """The stable degree-at-most-three prefix of [2n choose n]_q.

    Since n>=5, every partition of size at most three fits in the n-by-n box.
    An unrestricted-partition DP therefore computes the prefix without building
    the full Gaussian polynomial (whose degree is n^2).
    """
    validate_order(n)
    counts = [0, 0, 0, 0]
    counts[0] = 1
    for part in range(1, 4):
        for size in range(part, 4):
            counts[size] += counts[size - part]
    prefix = tuple(counts)
    require(prefix == (1, 1, 2, 3), (n, prefix))
    return prefix


def special_counts(n: int) -> dict:
    """Exactly the six area/length counts entering the two linear certificates."""
    validate_order(n)
    N = n * n
    g0, g1, g2, g3 = small_gaussian_prefix(n)
    rows = {
        "N": N,
        "area_0": 1,
        "area_N_minus_3": high_area_coefficient(n, 3),
        "area_N_minus_5": high_area_coefficient(n, 5),
        "length_N_plus_1": g0,
        "length_N_minus_3": g2 - g1,
        "length_N_minus_5": g3 - g2,
    }
    require((rows["area_0"], rows["area_N_minus_3"], rows["area_N_minus_5"]) == (1, 2, 3),
            (n, rows))
    require((rows["length_N_plus_1"], rows["length_N_minus_3"],
             rows["length_N_minus_5"]) == (1, 1, 1), (n, rows))
    rows["Q_balance"] = (rows["area_0"] + rows["area_N_minus_3"]
                         - 2 * rows["length_N_plus_1"] - rows["length_N_minus_3"])
    rows["P_balance"] = (rows["area_0"] + rows["area_N_minus_5"]
                         - 2 * rows["length_N_plus_1"] - rows["length_N_minus_3"]
                         - rows["length_N_minus_5"])
    require(rows["Q_balance"] == rows["P_balance"] == 0, (n, rows))
    return rows


def weight(n: int, m: int, L: int, kind: str) -> int:
    """Per-string weight; nonnegative for every real nonnegative string family."""
    validate_order(n)
    require(kind in ("P", "Q"), kind)
    N = n * n
    require(type(m) is int and type(L) is int and m >= 0 and L >= 1, (n, m, L))
    M = m + L - 1
    require(M <= N, (n, m, L, M, "top above area support"))
    high = N - (3 if kind == "Q" else 5)
    value = int(m == 0) + int(m <= high <= M) - 2 * int(L == N + 1)
    value -= int(L == N - 3)
    if kind == "P":
        value -= int(L == N - 5)
    return value


def endpoint_record(n: int, label: str) -> dict:
    """Closed endpoint data for one unchanged truncated path."""
    validate_order(n)
    require(label in ("P-", "Q-"), label)
    row = ocs.closed_parameters(n, label)
    N = n * n
    m, M, L = int(row["m"]), int(row["top_area"]), int(row["L"])
    require(M == m + L - 1 and L == n - 1, (n, label, row))
    require(label not in eia.parity_failure_labels(n), (n, label, "was augmented"))
    kind = label[0]
    result = {
        "label": label,
        "m": m,
        "top_area": M,
        "L": L,
        "bottom_u": m,
        "top_depth_v": N - M,
        "kappa": (N + 1 - L) // 2,
        "r_req": (N - m - M) // 2,
        "unchanged_by_round53_augmentation": True,
        "certificate": kind,
        "weight": weight(n, m, L, kind),
    }
    require(result["weight"] == 1, (n, label, result))
    require(m > 0 and L not in (N + 1, N - 3, N - 5), (n, label, "exceptional case"))
    return result


def verify_general_weight_split(n: int) -> dict:
    """Arithmetic replay of the arbitrary-order case split, not an exhaustive scan."""
    validate_order(n)
    N = n * n
    # The longest possible string is uniquely (m,L)=(0,N+1).
    for kind in ("P", "Q"):
        require(weight(n, 0, N + 1, kind) == 0, (n, kind, "longest string"))
        # At L=N-3, 0<=m<=4; exactly one of the two area indicators is one.
        for m in range(5):
            value = weight(n, m, N - 3, kind)
            expected = int(m == 0) if kind == "P" else 0
            require(value == expected >= 0, (n, kind, m, "N-3", value))
        # At L=N-5, 0<=m<=6.  P cancels exactly; Q has no length penalty
        # here and its high-area indicator is N-3<=M iff m>=3.
        for m in range(7):
            value = weight(n, m, N - 5, kind)
            expected = int(m == 0) + int(m >= 3) if kind == "Q" else 0
            require(value == expected >= 0, (n, kind, m, "N-5", value))
    return {
        "n": n,
        "longest_case_weight_zero": True,
        "length_N_minus_3_cases_checked": 10,
        "length_N_minus_5_cases_checked": 14,
        "all_other_lengths_have_no_negative_penalty": True,
        "all_per_string_weights_nonnegative_by_general_split": True,
    }


def verify_order(n: int) -> dict:
    counts = special_counts(n)
    split = verify_general_weight_split(n)
    endpoints = [endpoint_record(n, "P-"), endpoint_record(n, "Q-")]
    require([row["weight"] for row in endpoints] == [1, 1], (n, endpoints))
    return {
        "n": n,
        "counts": counts,
        "general_weight_split": split,
        "endpoints": endpoints,
        "P_forced_coefficient_zero_in_real_relaxation": True,
        "Q_forced_coefficient_zero_in_real_relaxation": True,
        "augmented_family_can_match_target_strings": False,
        "target_file_read": False,
    }


def exhaustive_weight_scan(max_n: int = 10) -> dict:
    """Finite exhaustive regression over every endpoint-compatible (m,L)."""
    require(type(max_n) is int and 5 <= max_n <= 14, max_n)
    variables_checked = 0
    for n in range(5, max_n + 1):
        N = n * n
        for L in range(1, N + 2):
            for m in range(N - L + 2):
                for kind in ("P", "Q"):
                    require(weight(n, m, L, kind) >= 0, (n, m, L, kind))
                    variables_checked += 1
        for label in ("P-", "Q-"):
            row = endpoint_record(n, label)
            require(weight(n, int(row["m"]), int(row["L"]), label[0]) == 1,
                    (n, label))
    return {
        "orders_checked": [5, max_n],
        "real_variables_checked": variables_checked,
        "all_weights_nonnegative": True,
        "all_P_and_Q_weights_equal_one": True,
        "finite_checks_are_not_general_proof": True,
    }


def build_analysis(max_n: int = 60) -> dict:
    require(type(max_n) is int and 10 <= max_n <= 100, max_n)
    cases = [verify_order(n) for n in range(5, max_n + 1)]
    return {
        "metadata": {
            "witness_kind": "endpoint-length-linear-obstruction-round55-v1",
            "round": 55,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "solver_scope": "formal certificate and deterministic witness construction only",
            "exploratory_lp_milp_used_for_discovery_only": True,
            "exploratory_solver_output_is_not_proof_input": True,
            "matching_enumeration_used": False,
            "integer_programming_used": False,
            "integer_programming_scope": "formal certificate and deterministic witness construction only",
            "real_nonnegative_relaxation_suffices": True,
            "old_official_family_modified": False,
            "round53_path_construction_modified": False,
            "general_proof": "文档/定理/端点与长度的线性障碍.md",
            "arbitrary_order_obstruction_range": "all n>=5",
            "P_and_Q_individually_forced_to_vanish": True,
            "negative_r_req_used_as_obstruction": False,
            "total_degree_upper_bound_assumed": False,
            "gaussian_capacity_implies_full_target_compatibility": False,
            "postconstruction_saved_target_audit_in_this_witness": False,
            "complete_E_n_cover": False,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"max_n": max_n},
        "strict_partition_regression": verify_strict_partition_model(12),
        "high_area_path_regression": verify_high_area_against_paths(8, 9),
        "exhaustive_weight_regression": exhaustive_weight_scan(10),
        "cases": cases,
        "summary": {
            "orders_checked": [5, max_n],
            "orders_count": max_n - 4,
            "linear_balances_checked": 2 * (max_n - 4),
            "individual_obstruction_certificates": 2 * (max_n - 4),
            "P_minus_excluded_for_every_order": True,
            "Q_minus_excluded_for_every_order": True,
            "round53_augmented_family_excluded_for_every_n_at_least_5": True,
            "general_proof_range": "all n>=5",
            "integrality_required": False,
            "target_coefficients_required": False,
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
    parser.add_argument("--max-n", type=int, default=60)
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
