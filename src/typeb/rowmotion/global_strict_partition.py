#!/usr/bin/env python3
"""Round 59: global root-filter coordinates and exact extension obstructions.

For every order n>=1, path root filters are strict-partition shifted diagrams
fitted in the staircase (2n-1,2n-3,...,1).  The earlier size<2n hypothesis is
only a sufficient way to make the triangular boundary automatic; it is not
needed for the bijection itself.  The inverse construction returns an actual
Type-B path word and never reads a target polynomial.

The raw alternating sum is nevertheless not a global area partner: the unique
zero-area path has partition delta_n, size n^2 and alternating sum n, whereas
the target endpoint has second exponent n^2.  A separate, explicitly named
audit reads committed low-order targets for finite comparisons only.  The
conditional low-area/high-second-exponent corner formula and complement
obstruction assume conjecture C002 and q,t symmetry; they are not promoted to
an arbitrary-order target theorem or a formula for the whole low-area strip.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import endpoint_length_obstruction as elo
from typeb.rowmotion import high_area_alternating as haa
from typeb.rowmotion import high_area_tail_chains as hatc

Partition = tuple[int, ...]
Cell = tuple[int, int]
Terms = collections.Counter


class VerificationError(ValueError):
    """A global-coordinate, inverse-path, obstruction, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def staircase(n: int) -> Partition:
    """The full fitted strict partition delta_n=(2n-1,2n-3,...,1)."""
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def transformed_triangle(n: int) -> frozenset[Cell]:
    """U_n={(a,b):0<=a<=b, a+b<=2n-2}."""
    validate_order(n)
    return frozenset(
        (a, b)
        for a in range(n)
        for b in range(a, 2 * n - 1 - a)
    )


def validate_word(n: int, word: str) -> None:
    """Validate the length-2n Type-B encoding, allowing variable N-count."""
    validate_order(n)
    require(isinstance(word, str) and len(word) == 2 * n, (n, word))
    x = y = 0
    for step in word:
        require(step in ("N", "E"), (n, word, "unknown step"))
        if step == "N":
            require(y < 2 * n, (n, word, "too many N steps"))
            y += 1
        else:
            require(x < y, (n, word, "E step crosses the diagonal"))
            x += 1
    require(research.area(word) == len(research.path_cells(word)), (n, word))


def component_ideal_closed(cells: frozenset[Cell], n: int) -> bool:
    """Check componentwise down-closure inside U_n by local predecessors."""
    validate_order(n)
    triangle = transformed_triangle(n)
    if not cells <= triangle:
        return False
    for a, b in cells:
        if a and (a - 1, b) not in cells:
            return False
        if a < b and (a, b - 1) not in cells:
            return False
    return True


def root_filter_cells(n: int, word: str) -> frozenset[Cell]:
    """Return the transformed root filter J, without a high-area restriction."""
    validate_word(n, word)
    ideal = research.path_cells(word)
    triangular = research.root_poset_cells(n)
    require(ideal <= triangular, (n, word, "path cells outside the root triangle"))
    root_filter = triangular - ideal
    transformed = frozenset((i, 2 * n - 1 - j) for i, j in root_filter)
    require(len(transformed) == n * n - research.area(word),
            (n, word, "root-filter size"))
    require(component_ideal_closed(transformed, n),
            (n, word, "transformed root filter is not an ideal in U_n"))
    return transformed


def root_filter_partition(n: int, word: str) -> Partition:
    """Read the unique fitted strict partition from any actual path."""
    transformed = root_filter_cells(n, word)
    lengths: list[int] = []
    a = 0
    while any(left == a for left, _ in transformed):
        row = sorted(right for left, right in transformed if left == a)
        require(row == list(range(a, a + len(row))),
                (n, word, "non-contiguous transformed row"))
        lengths.append(len(row))
        a += 1
    partition = tuple(lengths)
    haa.validate_partition(partition, strict=True)
    require(elo.shifted_cells(partition) == transformed,
            (n, word, partition, "shifted-diagram mismatch"))
    require(sum(partition) == n * n - research.area(word),
            (n, word, partition, "size-area mismatch"))
    return partition


def fitted_strict_partitions(n: int) -> list[Partition]:
    """Generate every strict partition whose shifted diagram fits in U_n.

    Row i (starting at zero) has bound part<=2n-1-2i.  Combining this with
    strict decrease is exactly the shifted-staircase containment condition.
    """
    validate_order(n)
    out: list[Partition] = []

    def visit(row: int, previous: int | None, prefix: Partition) -> None:
        out.append(prefix)
        if row == n:
            return
        bound = 2 * n - 1 - 2 * row
        if previous is not None:
            bound = min(bound, previous - 1)
        for part in range(bound, 0, -1):
            visit(row + 1, part, prefix + (part,))

    visit(0, None, ())
    result = sorted(out, reverse=True)
    require(len(result) == len(set(result)), (n, "duplicate fitted partition"))
    for partition in result:
        haa.validate_partition(partition, strict=True)
        require(elo.shifted_cells(partition) <= transformed_triangle(n),
                (n, partition, "generator crossed the staircase"))
    return result


def word_from_ideal(n: int, ideal: frozenset[Cell]) -> str:
    """Invert a root ideal to its unique Type-B word at any positive order."""
    validate_order(n)
    require(isinstance(ideal, frozenset), type(ideal))
    triangular = research.root_poset_cells(n)
    require(ideal <= triangular, (n, "ideal is not a subset of T_n"))
    word: list[str] = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in row), (n, y, row, capacity))
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "invalid terminal E run", x, y))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y,
                    (n, "invalid E step", x, y, previous, new_x))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n, (n, result))
    validate_word(n, result)
    require(research.path_cells(result) == ideal,
            (n, "inverse word does not reconstruct the ideal"))
    return result


def path_from_partition(n: int, partition: Partition) -> str:
    """Construct the unique actual path labelled by a fitted strict partition."""
    validate_order(n)
    haa.validate_partition(partition, strict=True)
    shifted = elo.shifted_cells(partition)
    require(shifted <= transformed_triangle(n),
            (n, partition, "strict partition does not fit the staircase"))
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    triangular = research.root_poset_cells(n)
    require(root_filter <= triangular, (n, partition, "filter outside T_n"))
    ideal = frozenset(triangular - root_filter)
    word = word_from_ideal(n, ideal)
    require(root_filter_partition(n, word) == partition,
            (n, partition, word, "partition-path-partition failure"))
    require(research.area(word) == n * n - sum(partition),
            (n, partition, word, "inverse area mismatch"))
    return word


def alternating_candidate(n: int) -> Terms:
    """The raw global alternating-sum polynomial, with no target input."""
    validate_order(n)
    out: Terms = collections.Counter()
    for word in research.enumerate_paths(n):
        partition = root_filter_partition(n, word)
        out[(research.area(word), haa.alternating_sum(partition))] += 1
    require(sum(out.values()) == math.comb(2 * n, n), n)
    return out


def zero_area_record(n: int) -> dict:
    """The arbitrary-order endpoint obstruction for the raw alternating sum."""
    validate_order(n)
    word = "NE" * n
    partition = root_filter_partition(n, word)
    delta = staircase(n)
    require(partition == delta, (n, word, partition, delta))
    require(research.area(word) == 0, (n, word))
    require(sum(partition) == n * n, (n, partition))
    alpha = haa.alternating_sum(partition)
    require(alpha == n, (n, partition, alpha))
    required = n * n
    return {
        "n": n,
        "word": word,
        "partition": list(partition),
        "area": 0,
        "alternating_sum": alpha,
        "required_second_exponent_by_longest_string_and_symmetry": required,
        "is_counterexample": n >= 2 and alpha != required,
    }


def conditional_corner_terms(n: int) -> Terms:
    """Low-area/high-second-exponent corner forced by C002 and symmetry.

    A high term (area,s)=(n^2-|mu|,alpha(mu)) has symmetric image
    (area,s)=(alpha(mu),n^2-|mu|).  Its area is <2n and its second exponent
    is >n^2-2n.  Conversely, symmetry sends every target term in that corner
    back to the high region.  Other low-area terms are not forced this way.
    """
    validate_order(n)
    out: Terms = collections.Counter()
    for depth in range(2 * n):
        for partition in elo.strict_partitions(depth):
            alpha = haa.alternating_sum(partition)
            require(0 <= alpha <= depth < 2 * n, (n, partition, alpha))
            out[(alpha, n * n - depth)] += 1
    return out


def complement_obstruction(n: int, partition: Partition = (2, 1)) -> dict:
    """Literal staircase complement has the wrong size for the symmetric mate."""
    validate_order(n)
    haa.validate_partition(partition, strict=True)
    depth = sum(partition)
    require(0 <= depth < 2 * n, (n, partition, "not in the high region"))
    alpha = haa.alternating_sum(partition)
    complement_size = n * n - depth
    required_size = n * n - alpha
    return {
        "n": n,
        "high_partition": list(partition),
        "depth": depth,
        "alternating_sum": alpha,
        "literal_complement_size": complement_size,
        "required_global_partition_size_under_C002_and_symmetry": required_size,
        "sizes_differ": complement_size != required_size,
        "conditional_on_C002": True,
        "excludes_non_size_preserving_or_more_general_involutions": False,
    }


def path_regression(max_n: int = 9) -> dict:
    """Independently enumerate both sides of the global bijection."""
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    orders = []
    total_paths = total_partitions = high_paths = 0
    for n in range(1, max_n + 1):
        paths = research.enumerate_paths(n)
        partitions = fitted_strict_partitions(n)
        expected_count = math.comb(2 * n, n)
        require(len(paths) == len(partitions) == expected_count,
                (n, len(paths), len(partitions), expected_count))
        actual: dict[Partition, str] = {}
        for word in paths:
            partition = root_filter_partition(n, word)
            require(partition not in actual, (n, partition, "duplicate path label"))
            actual[partition] = word
        require(set(actual) == set(partitions), (n, "path labels are not all fitted partitions"))

        generated: dict[Partition, str] = {}
        high_count = 0
        for partition in partitions:
            word = path_from_partition(n, partition)
            require(actual[partition] == word, (n, partition, "inverse path mismatch"))
            generated[partition] = word
            depth = sum(partition)
            if depth < 2 * n:
                high_count += 1
                if n >= 5:
                    require(elo.root_filter_partition(n, word) == partition,
                            (n, partition, "old high-coordinate mismatch"))
                    require(hatc.path_from_partition(n, partition) == word,
                            (n, partition, "round58 inverse mismatch"))
        require(set(generated) == set(partitions), (n, "inverse cover mismatch"))
        require(generated[()] == "N" * (2 * n), (n, "empty partition endpoint"))
        require(generated[staircase(n)] == "NE" * n, (n, "full staircase endpoint"))
        require(high_count == sum(elo.distinct_partition_counts(2 * n - 1)),
                (n, high_count, "high cumulative count"))
        orders.append({
            "n": n,
            "paths_checked": len(paths),
            "fitted_strict_partitions_checked": len(partitions),
            "expected_central_binomial": expected_count,
            "high_area_paths_checked": high_count,
            "all_path_labels_unique": True,
            "all_fitted_partitions_reached": True,
            "all_inverse_words_match_independent_path_enumeration": True,
            "area_equals_n_squared_minus_partition_size": True,
            "old_high_interfaces_checked": n >= 5,
            "old_high_interfaces_not_applicable_below_order_five": n < 5,
        })
        total_paths += len(paths)
        total_partitions += len(partitions)
        high_paths += high_count
    return {
        "orders": orders,
        "paths_checked": total_paths,
        "fitted_strict_partitions_checked": total_partitions,
        "high_area_paths_checked": high_paths,
        "global_bijection_checked_for_orders": [1, max_n],
        "finite_checks_are_not_general_proof": True,
        "target_file_read": False,
    }


def target_audit(max_n: int = 6, target_path: str | Path = "data/polynomials.json") -> dict:
    """Finite target-guided audit; this function is not a construction input."""
    require(type(max_n) is int and 1 <= max_n <= 6, max_n)
    targets = research.load_targets(target_path)
    rows = []
    for n in range(1, max_n + 1):
        candidate = alternating_candidate(n)
        target = targets[n]
        difference_keys = sorted(
            key for key in set(candidate) | set(target)
            if candidate.get(key, 0) != target.get(key, 0)
        )
        zero = zero_area_record(n)
        require(target[(0, n * n)] == 1, (n, "saved zero-area endpoint"))
        require(target[(n * n, 0)] == 1, (n, "saved top-area endpoint"))
        conditional = conditional_corner_terms(n)
        saved_corner = collections.Counter({
            key: value for key, value in target.items()
            if key[0] < 2 * n and key[1] > n * n - 2 * n
        })
        require(conditional == saved_corner, (n, "conditional corner formula mismatch"))
        rows.append({
            "n": n,
            "candidate_terms": sum(candidate.values()),
            "different_positions_from_saved_target": len(difference_keys),
            "first_difference_positions": [list(key) for key in difference_keys[:8]],
            "candidate_zero_area_exponent": zero["alternating_sum"],
            "saved_target_zero_area_exponent": n * n,
            "conditional_corner_formula_matches_saved_corner": True,
            "whole_low_area_strip_is_not_forced_by_high_terms": True,
            "saved_target_provenance_not_independently_recomputed": True,
        })

    collision_words = ["NNEENE", "NENENN", "NENNEE"]
    collision = []
    for word in collision_words:
        partition = root_filter_partition(3, word)
        collision.append({
            "word": word,
            "area": research.area(word),
            "partition": list(partition),
            "alternating_sum": haa.alternating_sum(partition),
        })
    require([row["area"] for row in collision] == [1, 1, 1], collision)
    require([row["alternating_sum"] for row in collision] == [2, 2, 4], collision)
    required_exponents = sorted(
        s for (area, s), coefficient in targets[3].items()
        if area == 1 for _ in range(coefficient)
    )
    require(required_exponents == [4, 6, 8], required_exponents)
    return {
        "orders": rows,
        "target_file_read": True,
        "target_used_only_for_finite_audit": True,
        "three_order_low_information_collision": {
            "paths": collision,
            "saved_target_second_exponents_at_area_one": required_exponents,
            "any_function_of_only_area_and_alternating_sum_has_at_most_two_values": True,
            "saved_target_has_three_distinct_values": True,
        },
        "finite_audit_is_not_an_arbitrary_order_distribution_theorem": True,
    }


def build_analysis(max_n: int = 9) -> dict:
    """Build the deterministic target-free witness for the global construction."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    regression = path_regression(max_n)
    zero_records = [zero_area_record(n) for n in range(1, max_n + 1)]
    complement_records = [complement_obstruction(n) for n in range(2, max_n + 1)]
    require(all(row["is_counterexample"] for row in zero_records[1:]), zero_records)
    require(all(row["sizes_differ"] for row in complement_records), complement_records)
    return {
        "metadata": {
            "witness_kind": "global-strict-partition-round59-v1",
            "round": 59,
            "date": "2026-12-01",
            "construction_reads_target_coefficients": False,
            "target_file_read_by_build_or_verify": False,
            "solver_used_by_build_or_verify": False,
            "general_proof": "文档/定理/全局互异分拆坐标.md",
            "global_root_filter_strict_partition_bijection_proved": True,
            "global_area_formula_proved": True,
            "raw_alternating_sum_is_global_partner": False,
            "raw_alternating_zero_area_obstruction_for_every_n_at_least_2": True,
            "conditional_corner_formula_is_unconditional_target_theorem": False,
            "literal_complement_obstruction_conditional_on_C002": True,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "original_problem_solved": False,
        },
        "generation": {"max_n": max_n},
        "general_formulas": {
            "staircase": "delta_n=(2n-1,2n-3,...,1)",
            "area": "area(D)=n^2-|mu(D)|",
            "zero_area_raw_alternating_sum": "alpha(delta_n)=n",
            "zero_area_required_second_exponent": "n^2",
            "conditional_symmetric_mate": "|nu|=n^2-alpha(mu), s(nu)=n^2-|mu|",
            "literal_complement_size": "n^2-|mu|",
        },
        "path_regression": regression,
        "zero_area_records": zero_records,
        "conditional_complement_records": complement_records,
        "summary": {
            "orders_checked": [1, max_n],
            "paths_checked": regression["paths_checked"],
            "fitted_strict_partitions_checked": regression["fitted_strict_partitions_checked"],
            "high_area_paths_checked": regression["high_area_paths_checked"],
            "global_bijection_finite_regression_only": True,
            "raw_alternating_sum_rejected_for_every_n_at_least_2_by_general_endpoint_argument": True,
            "target_audit_in_this_witness": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("max_n"))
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
