#!/usr/bin/env python3
"""Round 107: area-four tail recursion and the order-79 capacity cliff.

For n>=3, area-four targets have tail deficits j=2,3,4 with multiplicities
n-2, c_{n-1,3}, and c_{n-1,4}.  Thus c_{n,4}=(n-1)(n-2)+binomial(n,4), and
the nonrecursive capacity is A_{n,4}=2n-4+binomial(n-1,3).  High alpha=4
sources are parametrized by ordinary partitions with parts at most four and
size at most n-3, so S_{n,4}=F_4(n-3).  Exact evaluation gives S<A for
3<=n<=78, S-A=189 at n=79, and a composition lower bound proves S-A strictly
increases for n>=80.  Hence every full source-fiber injection uses recursive
j=4 targets from order 79 onward.  Total target capacity remains positive.

More generally, at fixed area a, nonrecursive targets number O(n^(a-1)) while
high sources number asymptotically n^a/(a!)^2, so the fraction of sources
forced into the recursive class tends to one.  No particular source is forced,
no complete injection is constructed, and no natural area partner is claimed.
The main construction reads no saved target and uses no solver.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path


Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四递归容量断崖.json"


class VerificationError(ValueError):
    """An area-four loss, source, recursion, capacity, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def bounded_partitions(size: int, max_part: int) -> list[Partition]:
    require(type(size) is int and size >= 0 and type(max_part) is int and max_part >= 0,
            (size, max_part))
    if size == 0:
        return [()]
    output = []
    def visit(remaining: int, upper: int, prefix: list[int]) -> None:
        if remaining == 0:
            output.append(tuple(prefix)); return
        for part in range(min(remaining, upper), 0, -1):
            visit(remaining - part, part, prefix + [part])
    if max_part:
        visit(size, max_part, [])
    return output


def ordinary_partitions(size: int) -> list[Partition]:
    return bounded_partitions(size, size)


def p3(size: int) -> int:
    require(type(size) is int and size >= 0, size)
    value = sum((size - 3 * threes) // 2 + 1 for threes in range(size // 3 + 1))
    require(value == len(bounded_partitions(size, 3)) if size <= 20 else True,
            (size, value, "independent p3"))
    return value


def target_count_three(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return 0 if n == 1 else n - 1 + math.comb(n, 3)


def validate_partition(partition: Partition, *, strict: bool = False,
                       odd: bool = False) -> None:
    require(isinstance(partition, tuple) and
            all(type(part) is int and part > 0 for part in partition) and
            all(partition[i] >= partition[i + 1] for i in range(len(partition) - 1)),
            partition)
    if strict:
        require(all(partition[i] > partition[i + 1] for i in range(len(partition) - 1)),
                partition)
    if odd:
        require(all(part % 2 for part in partition), partition)


def alternating_sum(partition: Partition) -> int:
    validate_partition(partition, strict=True)
    return sum(partition[0::2]) - sum(partition[1::2])


def conjugate(partition: Partition) -> Partition:
    validate_partition(partition)
    return tuple(sum(part >= column for part in partition)
                 for column in range(1, (partition[0] if partition else 0) + 1))


def sylvester_image(theta: Partition) -> Partition:
    validate_partition(theta, odd=True)
    if not theta:
        return ()
    d = 0
    for j, part in enumerate(theta, 1):
        if part >= 2 * j - 1:
            d = j
        else:
            break
    epsilon = int(theta[d - 1] == 2 * d - 1)
    transposed = conjugate(theta)
    def cp(k: int) -> int:
        return transposed[k - 1] if k <= len(transposed) else 0
    image = []
    for j in range(1, d + 1):
        image.append((theta[j - 1] + 1) // 2 + cp(2 * j - 1) - 2 * j + 1)
        if j <= d - epsilon:
            image.append((theta[j - 1] - 1) // 2 + cp(2 * j + 1) - 2 * j + 1)
    result = tuple(image)
    validate_partition(result, strict=True)
    require(sum(result) == sum(theta) and alternating_sum(result) == len(theta),
            (theta, result, "independent Sylvester"))
    return result


def active_pair_from_odd(theta: Partition) -> tuple[Partition, int]:
    validate_partition(theta, odd=True)
    k = sum(part == 1 for part in theta)
    nu = tuple((part - 1) // 2 for part in theta if part != 1)
    lam = conjugate(nu)
    require(sum(theta) == 2 * sum(lam) + (lam[0] if lam else 0) + k and
            len(theta) == (lam[0] if lam else 0) + k, (theta, lam, k))
    return lam, k


def odd_from_active_pair(lam: Partition, k: int) -> Partition:
    validate_partition(lam)
    require(type(k) is int and k >= 0, k)
    parts = [2 * part + 1 for part in conjugate(lam)] + [1] * k
    result = tuple(sorted(parts, reverse=True))
    require(active_pair_from_odd(result) == (lam, k), (lam, k, result))
    return result


def active_pair_from_strict(partition: Partition) -> tuple[Partition, int]:
    validate_partition(partition, strict=True)
    alpha = alternating_sum(partition)
    lambda_size = (sum(partition) - alpha) // 2
    hits = []
    for lam in ordinary_partitions(lambda_size):
        k = alpha - (lam[0] if lam else 0)
        if k >= 0 and sylvester_image(odd_from_active_pair(lam, k)) == partition:
            hits.append((lam, k))
    require(len(hits) == 1, (partition, hits, "active inverse uniqueness"))
    return hits[0]


def strict_partitions(size: int) -> list[Partition]:
    if size == 0:
        return [()]
    output = []
    def visit(remaining: int, upper: int, prefix: list[int]) -> None:
        if remaining == 0:
            output.append(tuple(prefix)); return
        for part in range(min(remaining, upper), 0, -1):
            visit(remaining - part, part - 1, prefix + [part])
    visit(size, size, [])
    return output


def fitted_high_partitions(n: int) -> list[Partition]:
    require(type(n) is int and n >= 1, n)
    result = []
    for size in range(2 * n):
        for mu in strict_partitions(size):
            if all(part <= 2 * n - 2 * row - 1 for row, part in enumerate(mu)):
                result.append(mu)
    return result


def validate_high_partition(n: int, partition: Partition) -> None:
    require(type(n) is int and n >= 1, n)
    validate_partition(partition, strict=True)
    require(sum(partition) < 2 * n and
            all(part <= 2 * n - 2 * row - 1 for row, part in enumerate(partition)),
            (n, partition, "high fit"))


def tail_deficit_record(n: int, partition: Partition) -> dict:
    validate_partition(partition, strict=True)
    require(all(part <= 2 * n - 2 * row - 1 for row, part in enumerate(partition)),
            (n, partition, "target fit"))
    tail = partition[1:]
    alpha = n * n - sum(partition)
    deficit = (n - 1) ** 2 - sum(tail)
    first = partition[0] if partition else 0
    require(deficit >= 0 and deficit <= alpha and
            first == 2 * n - 1 - alpha + deficit and
            (not tail or first > tail[0]), (n, partition, "tail coordinates"))
    return {"alpha": alpha, "tail_deficit": deficit}


def area_three_target_records(n: int) -> list[dict]:
    require(type(n) is int and n >= 1, n)
    if n == 1:
        return []
    full = tuple(range(2 * n - 1, 0, -2))
    output = []
    def visit(row: int, remaining: int, parts: list[int]) -> None:
        if row == n:
            if remaining == 0:
                candidate = tuple(part for part in parts if part)
                if all(candidate[i] > candidate[i + 1] for i in range(len(candidate) - 1)):
                    output.append(candidate)
            return
        for loss in range(min(3, remaining, full[row]) + 1):
            part = full[row] - loss
            if parts and parts[-1] <= part:
                continue
            visit(row + 1, remaining - loss, parts + [part])
    visit(0, 3, [])
    return [{"partition": list(mu)} for mu in sorted(set(output), reverse=True)]


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def staircase(n: int) -> Partition:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def p4(size: int) -> int:
    """Partitions into parts at most four, evaluated by part-four multiplicity."""
    require(type(size) is int and size >= 0, size)
    value = sum(p3(size - 4 * fours) for fours in range(size // 4 + 1))
    if size <= 20:
        require(value == len(bounded_partitions(size, 4)),
                (size, value, "p4 direct enumeration"))
    return value


def F4(bound: int) -> int:
    """Cumulative p4; negative bounds are empty sums."""
    require(type(bound) is int, bound)
    return sum(p4(size) for size in range(bound + 1)) if bound >= 0 else 0


def target_count(n: int) -> int:
    validate_order(n)
    return (n - 1) * (n - 2) + math.comb(n, 4)


def nonrecursive_capacity(n: int) -> int:
    validate_order(n)
    require(n >= 2, n)
    return 2 * n - 4 + math.comb(n - 1, 3)


def source_count(n: int) -> int:
    validate_order(n)
    require(n >= 2, n)
    return F4(n - 3)


def signed_source_excess(n: int) -> int:
    """S-A; negative values are nonrecursive spare capacity, not negative sources."""
    return source_count(n) - nonrecursive_capacity(n)


def recursive_lower_bound(n: int) -> int:
    return max(0, signed_source_excess(n))


def residual_count(n: int) -> int:
    validate_order(n)
    require(n >= 2, n)
    return target_count(n) - source_count(n)


def area_four_target_records(n: int) -> list[dict]:
    """Enumerate all four-cell row losses without using a saved target list."""
    validate_order(n)
    if n <= 2:
        return []
    full = staircase(n)
    records: list[dict] = []

    def visit(row: int, remaining: int, parts: list[int], losses: list[int]) -> None:
        if row == n:
            if remaining:
                return
            partition = tuple(part for part in parts if part)
            if any(partition[i] <= partition[i + 1]
                   for i in range(len(partition) - 1)):
                return
            tail = tail_deficit_record(n, partition)
            require(tail["alpha"] == 4, (n, partition, losses, tail))
            deficit = sum(losses[1:])
            require(deficit == tail["tail_deficit"],
                    (n, partition, losses, deficit, tail))
            records.append({
                "partition": list(partition), "row_losses": losses,
                "first_row_loss": losses[0], "tail_deficit": deficit,
                "loss_class": ("recursive" if deficit == 4 else
                               "nonrecursive_unit_first_loss" if deficit == 3 else
                               "nonrecursive_double_first_loss"),
            })
            return
        original = full[row]
        for loss in range(min(4, remaining, original) + 1):
            part = original - loss
            if parts and parts[-1] <= part:
                continue
            visit(row + 1, remaining - loss, parts + [part], losses + [loss])

    visit(0, 4, [], [])
    records.sort(key=lambda row: tuple(row["partition"]), reverse=True)
    require(len(records) == len({tuple(row["partition"]) for row in records}),
            (n, "duplicate area-four targets"))
    return records


def _check_double_first_loss_pattern(n: int, losses: list[int]) -> None:
    require(losses[0] == 2 and losses[1] == 1, (n, losses, "double first loss"))
    adjacent = losses[2] == 1 and not any(losses[3:])
    separated = (losses[2] == 0 and sum(losses[3:]) == 1 and
                 all(value in (0, 1) for value in losses[3:]))
    require(adjacent or separated, (n, losses, "unknown j=2 pattern"))
    if separated:
        require(sum(losses[3:]) == 1, (n, losses, "separated terminal loss"))


def target_certificate(n: int, *, direct: bool = False,
                       include_records: bool = False) -> dict:
    validate_order(n)
    require(n >= 2, n)
    A = nonrecursive_capacity(n)
    previous = target_count(n - 1)
    previous_three = target_count_three(n - 1)
    histogram = {2: n - 2, 3: previous_three, 4: previous}
    histogram = {key: value for key, value in histogram.items() if value}
    count = target_count(n)
    require(count == A + previous and A == n - 2 + previous_three,
            (n, count, A, previous, previous_three, "area-four recursion"))
    records = area_four_target_records(n) if direct or include_records else None
    if records is not None:
        actual: dict[int, int] = {}
        for row in records:
            j = row["tail_deficit"]
            actual[j] = actual.get(j, 0) + 1
            losses = row["row_losses"]
            if j == 2:
                _check_double_first_loss_pattern(n, losses)
            elif j == 3:
                require(losses[0] == 1 and sum(losses[1:]) == 3,
                        (n, row, "j=3 loss pattern"))
            else:
                require(j == 4 and losses[0] == 0 and sum(losses) == 4,
                        (n, row, "j=4 loss pattern"))
        require(len(records) == count and actual == histogram,
                (n, len(records), count, actual, histogram, "direct target census"))
    result = {
        "n": n, "target_count": count,
        "closed_target_count": "(n-1)(n-2)+binomial(n,4)",
        "nonrecursive_target_count": A,
        "recursive_target_count": previous,
        "tail_deficit_histogram": {str(key): value for key, value in histogram.items()},
        "target_recursion": "c_n4=n-2+c_(n-1),3+c_(n-1),4",
        "direct_enumeration_checked": records is not None,
    }
    if include_records:
        result["records"] = records
    return result


def alpha_four_source_records(n: int) -> list[dict]:
    """Generate high alpha=4 sources from bounded active ordinary partitions."""
    validate_order(n)
    require(n >= 2, n)
    records: list[dict] = []
    for size in range(n - 2):
        # The final size is n-3; range(n-2) is exact and includes the empty case.
        for lam in bounded_partitions(size, 4):
            largest = lam[0] if lam else 0
            k = 4 - largest
            theta = odd_from_active_pair(lam, k)
            source = sylvester_image(theta)
            validate_high_partition(n, source)
            require(alternating_sum(source) == 4 and sum(source) == 4 + 2 * size,
                    (n, lam, source, "source size or alternating sum"))
            require(active_pair_from_strict(source) == (lam, k),
                    (n, lam, k, source, "active inverse"))
            records.append({
                "active_lambda": list(lam), "active_lambda_size": size,
                "active_k": k, "part_four_multiplicity": lam.count(4),
                "source": list(source), "source_size": 4 + 2 * size,
                "second_exponent_conditional_on_C002": n * n - 4 - 2 * size,
                "boundary_stratum": size == n - 3,
            })
    require(len(records) == len({tuple(row["source"]) for row in records}),
            (n, "source collision"))
    return records


def capacity_certificate(n: int, *, direct: bool = False,
                         include_records: bool = False) -> dict:
    validate_order(n)
    require(n >= 2, n)
    A = nonrecursive_capacity(n)
    S = source_count(n)
    signed = signed_source_excess(n)
    forced = recursive_lower_bound(n)
    R = residual_count(n)
    require(S - A == signed and forced == max(0, signed), (n, S, A, signed, forced))
    require(R == target_count(n) - S and R >= 0, (n, R, "total capacity"))
    require((R > 0) == (n >= 3), (n, R, "positive residual threshold"))
    require((signed > 0) == (n >= 79), (n, signed, "capacity cliff threshold"))
    require((signed == 0) == (n == 2), (n, signed, "zero signed excess"))
    records = alpha_four_source_records(n) if direct or include_records else None
    if records is not None:
        require(len(records) == S, (n, len(records), S, "source census"))
        boundary = sum(row["boundary_stratum"] for row in records)
        require(boundary == (p4(n - 3) if n >= 3 else 0),
                (n, boundary, "boundary source stratum"))
    result = {
        "n": n, "target_count": target_count(n), "source_count": S,
        "nonrecursive_target_capacity": A,
        "signed_source_excess_over_nonrecursive_capacity": signed,
        "minimum_sources_sent_to_recursive_j4_by_any_full_fiber_injection": forced,
        "recursive_target_capacity": target_count(n - 1),
        "residual_target_count": R,
        "nonrecursive_capacity_insufficient": signed > 0,
        "capacity_cliff_starts_at_order": 79,
        "complete_source_fiber_injection_constructed": False,
        "arbitrary_injection_forces_particular_source": False,
        "conditional_residual_deficit_lower_bound": n - 2 if R else None,
        "conditional_residual_second_exponent_upper_bound": n * n - 2 * n if R else None,
        "residual_exponents_conditional_on_C002_and_symmetry": True,
        "individual_residual_exponents_determined": False,
        "direct_source_enumeration_checked": records is not None,
    }
    if include_records:
        result["records"] = records
    return result


def tail_bijection_certificate(n: int) -> dict:
    """Replay both nonrecursive j=3 and recursive j=4 tail bijections."""
    validate_order(n)
    require(n >= 2, n)
    records = area_four_target_records(n)
    recursive = [row for row in records if row["tail_deficit"] == 4]
    unit_first = [row for row in records if row["tail_deficit"] == 3]
    recursive_tails = [tuple(row["partition"][1:]) for row in recursive]
    unit_tails = [tuple(row["partition"][1:]) for row in unit_first]
    expected_recursive = [tuple(row["partition"]) for row in area_four_target_records(n - 1)]
    expected_unit = [tuple(row["partition"]) for row in area_three_target_records(n - 1)]
    require(len(recursive_tails) == len(set(recursive_tails)) and
            set(recursive_tails) == set(expected_recursive),
            (n, "recursive j=4 tail bijection"))
    require(len(unit_tails) == len(set(unit_tails)) and
            set(unit_tails) == set(expected_unit),
            (n, "nonrecursive j=3 tail bijection"))
    for row in recursive:
        require(row["partition"][0] == 2 * n - 1 and row["row_losses"][0] == 0,
                (n, row, "recursive first row"))
    for row in unit_first:
        require(row["partition"][0] == 2 * n - 2 and row["row_losses"][0] == 1,
                (n, row, "unit first row"))
    return {
        "n": n, "recursive_j4_targets": len(recursive),
        "lower_order_area_four_targets": len(expected_recursive),
        "recursive_tail_deletion_is_bijection": True,
        "nonrecursive_j3_targets": len(unit_first),
        "lower_order_area_three_targets": len(expected_unit),
        "unit_first_loss_tail_deletion_is_bijection": True,
    }


def verify_order(n: int) -> dict:
    validate_order(n)
    high = fitted_high_partitions(n)
    actual = [mu for mu in high if alternating_sum(mu) == 4]
    if n == 1:
        require(not actual and not area_four_target_records(n), (n, actual))
        return {"n": n, "area_four_targets": 0, "high_alpha_four_sources": 0,
                "target_classification_checked": True, "source_census_checked": True,
                "dual_tail_bijections_checked": False}
    target = target_certificate(n, direct=True)
    source = capacity_certificate(n, direct=True)
    generated = [tuple(row["source"]) for row in alpha_four_source_records(n)]
    require(set(generated) == set(actual) and len(generated) == len(actual),
            (n, generated, actual, "high alpha-four census"))
    tails = tail_bijection_certificate(n)
    return {"n": n, "area_four_targets": target["target_count"],
            "high_alpha_four_sources": source["source_count"],
            "target_classification_checked": True, "source_census_checked": True,
            "dual_tail_bijections_checked": True}


def tail_growth_certificate(n: int) -> dict:
    """The induction step used for every n>=80, replayed finitely in the witness."""
    validate_order(n)
    require(n >= 80, n)
    source_increment = p4(n - 3)
    target_increment = (nonrecursive_capacity(n) - nonrecursive_capacity(n - 1))
    composition_lower_bound = math.comb(n, 3) / 24
    require(target_increment == 2 + math.comb(n - 2, 2),
            (n, target_increment, "A increment"))
    require(source_increment >= composition_lower_bound > target_increment,
            (n, source_increment, composition_lower_bound, target_increment,
             "strict D increment"))
    polynomial = n ** 3 - 75 * n ** 2 + 362 * n - 720
    require(polynomial > 0, (n, polynomial, "shifted positive polynomial"))
    return {"n": n, "source_increment_p4": source_increment,
            "nonrecursive_capacity_increment": target_increment,
            "composition_lower_bound": composition_lower_bound,
            "positive_polynomial_n3_minus_75n2_plus_362n_minus_720": polynomial,
            "signed_excess_strictly_increases": True}


def order_79_cliff_certificate() -> dict:
    n = 79
    A = nonrecursive_capacity(n)
    S = source_count(n)
    previous_signed = signed_source_excess(78)
    require((A, S, S - A, previous_signed) == (76230, 76419, 189, -572),
            (A, S, S - A, previous_signed, "order-79 values"))
    require(p4(76) == 3689 and nonrecursive_capacity(79) -
            nonrecursive_capacity(78) == 2928, "order-79 increments")
    return {
        "n": n, "nonrecursive_capacity": A, "source_count": S,
        "minimum_sources_sent_to_recursive_j4": 189,
        "signed_excess_at_order_78": previous_signed,
        "source_boundary_stratum_p4_76": p4(76),
        "nonrecursive_capacity_increment": 2928,
        "signed_excess_increment": 761,
        "target_count": target_count(n), "residual_target_count": residual_count(n),
        "conditional_residual_deficit_lower_bound": 77,
        "conditional_residual_second_exponent_upper_bound": 6083,
        "first_order_with_positive_signed_excess": True,
        "positive_for_all_later_orders_by_induction": True,
        "particular_source_forced": False,
        "complete_injection_constructed": False,
    }


def fixed_area_framework(area: int) -> dict:
    """General fixed-area asymptotics, independent of the area-four threshold."""
    require(type(area) is int and 1 <= area <= 12, area)
    bound_shift = 1 + area // 2
    leading_denominator = math.factorial(area) ** 2
    return {
        "area": area,
        "high_source_active_bound": "r<=n-1-floor(area/2)",
        "bound_shift_for_M_n_minus_bound_shift": bound_shift,
        "source_count_formula": "F_area(n-1-floor(area/2))",
        "source_asymptotic": f"n^{area}/{leading_denominator}",
        "nonrecursive_weak_composition_upper_bound": "binomial(n+area-2,area-1)",
        "nonrecursive_growth": f"O(n^{area - 1})",
        "minimum_recursive_fraction": "at least 1-A_n,a/S_n,a when positive",
        "recursive_fraction_limit": 1,
        "nonrecursive_only_full_fiber_injection_has_finite_lifespan": True,
    }


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = [verify_order(n) for n in range(1, max_n + 1)]
    target_details = [target_certificate(n, direct=True, include_records=True)
                      for n in range(2, 21)]
    source_details = [capacity_certificate(n, direct=True, include_records=True)
                      for n in range(2, 21)]
    target_formulas = [target_certificate(n) for n in range(2, 101)]
    formula_orders = [capacity_certificate(n) for n in range(2, 101)]
    tails = [tail_bijection_certificate(n) for n in range(2, 21)]
    tail_growth = [tail_growth_certificate(n) for n in range(80, 201)]
    result = {
        "metadata": {
            "witness_kind": "area-four-recursive-capacity-cliff-round107-v1",
            "round": 107, "date": "2026-12-03",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False, "solver_used": False,
            "area_four_classification_proved_for_arbitrary_order": True,
            "capacity_cliff_after_order_79_proved_by_induction": True,
            "fixed_area_recursive_dominance_is_asymptotic": True,
            "C002_proved_or_disproved": False,
            "residual_exponents_conditional_on_C002_and_symmetry": True,
            "individual_residual_exponents_determined": False,
            "arbitrary_injection_forces_particular_source": False,
            "complete_area_four_fiber_injection_constructed": False,
            "global_path_partner_involution_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "generation": {"max_n": max_n, "detailed_orders_through": 20,
                       "formula_orders_through": 100, "tail_growth_replay_through": 200},
        "general_formulas": {
            "target_recursion": "c_n4=n-2+c_(n-1),3+c_(n-1),4",
            "target_count": "c_n4=(n-1)(n-2)+binomial(n,4)",
            "deficit_histogram": "j=2:n-2; j=3:c_(n-1),3; j=4:c_(n-1),4",
            "nonrecursive_capacity": "A_n4=2n-4+binomial(n-1,3)",
            "source_parametrization": "parts(lambda)<=4, r=|lambda|<=n-3, k=4-lambda_1, h=4+2r",
            "source_count": "S_n4=F4(n-3)",
            "capacity_cliff": "S<A for 3<=n<=78; S-A=189 at n=79; S-A>0 and increasing for n>=79",
            "residual_count": "R_n4=c_n4-S_n4>0 for n>=3",
            "conditional_residual_bound": "deficit>=n-2 and second exponent<=n^2-2n",
            "fixed_area_dominance": "A_n,a=O(n^(a-1)), S_n,a~n^a/(a!)^2, forced recursive fraction->1",
        },
        "orders": orders,
        "target_detailed_orders": target_details,
        "source_detailed_orders": source_details,
        "target_formula_orders": target_formulas,
        "capacity_formula_orders": formula_orders,
        "dual_tail_bijection_certificates": tails,
        "tail_growth_certificates": tail_growth,
        "order_79_cliff_certificate": order_79_cliff_certificate(),
        "fixed_area_framework": [fixed_area_framework(area) for area in range(1, 5)],
        "summary": {
            "orders_enumerated": [1, max_n],
            "area_four_targets_in_low_orders": sum(row["area_four_targets"] for row in orders),
            "high_alpha_four_sources_in_low_orders": sum(row["high_alpha_four_sources"] for row in orders),
            "detailed_target_records": sum(len(row["records"]) for row in target_details),
            "detailed_source_records": sum(len(row["records"]) for row in source_details),
            "target_formula_orders": len(target_formulas),
            "capacity_formula_orders": len(formula_orders),
            "dual_tail_bijections_checked": len(tails),
            "tail_growth_steps_replayed": len(tail_growth),
            "capacity_cliff_order": 79,
            "order_79_minimum_recursive_sources": 189,
            "conditional_residual_exponent_bound": "n^2-2n",
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }
    return result


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis(raw.get("generation", {}).get("max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["summary"]



def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused")
    parser = argparse.ArgumentParser(description="Standard-library independent round-107 replay")
    parser.add_argument("path", nargs="?", const=str(DEFAULT_WITNESS), default=str(DEFAULT_WITNESS))
    args = parser.parse_args()
    path = Path(args.path)
    summary = verify_witness(path)
    print(json.dumps({
        "status": "ok",
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "detailed_target_records": summary["detailed_target_records"],
        "detailed_source_records": summary["detailed_source_records"],
        "capacity_cliff_order": summary["capacity_cliff_order"],
        "order_79_minimum_recursive_sources": summary["order_79_minimum_recursive_sources"],
        "project_module_imported": False,
        "target_file_read": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
