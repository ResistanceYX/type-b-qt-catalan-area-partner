#!/usr/bin/env python3
"""Independent standard-library replay of the round-108 witness.

No project module is imported and no saved target is read.  Strict partitions,
row losses, Sylvester coordinates, high sources, recursive injections and all
certificates are rebuilt locally before the complete JSON is compared.
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path

Partition = tuple[int, ...]
ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四源递归提升.json"


def _strict(partition: Partition) -> None:
    if not isinstance(partition, tuple) or any(type(x) is not int or x <= 0 for x in partition):
        raise ValueError(partition)
    if any(partition[i] <= partition[i + 1] for i in range(len(partition) - 1)):
        raise ValueError(partition)


def _ordinary(partition: Partition) -> None:
    if not isinstance(partition, tuple) or any(type(x) is not int or x <= 0 for x in partition):
        raise ValueError(partition)
    if any(partition[i] < partition[i + 1] for i in range(len(partition) - 1)):
        raise ValueError(partition)


def _bounded(size: int, max_part: int) -> list[Partition]:
    if size == 0:
        return [()]
    if max_part == 0:
        return []
    output = []
    def visit(remaining: int, upper: int, prefix: list[int]) -> None:
        if remaining == 0:
            output.append(tuple(prefix))
            return
        for part in range(min(remaining, upper), 0, -1):
            visit(remaining - part, part, prefix + [part])
    visit(size, max_part, [])
    return output


def _p3(size: int) -> int:
    return sum((size - 3 * threes) // 2 + 1
               for threes in range(size // 3 + 1))


def _conjugate(partition: Partition) -> Partition:
    _ordinary(partition)
    return tuple(sum(part >= column for part in partition)
                 for column in range(1, (partition[0] if partition else 0) + 1))


def _alternating(partition: Partition) -> int:
    _strict(partition)
    return sum(partition[0::2]) - sum(partition[1::2])


def _odd_from_active(lam: Partition, k: int) -> Partition:
    _ordinary(lam)
    nu = _conjugate(lam)
    return tuple(sorted([2 * part + 1 for part in nu] + [1] * k, reverse=True))


def _active_from_odd(theta: Partition) -> tuple[Partition, int]:
    k = sum(part == 1 for part in theta)
    nu = tuple((part - 1) // 2 for part in theta if part != 1)
    return _conjugate(nu), k


def _sylvester(theta: Partition) -> Partition:
    if not theta:
        return ()
    if any(part % 2 == 0 for part in theta):
        raise ValueError(theta)
    _ordinary(theta)
    d = 0
    for j, part in enumerate(theta, 1):
        if part >= 2 * j - 1:
            d = j
        else:
            break
    epsilon = int(theta[d - 1] == 2 * d - 1)
    transposed = _conjugate(theta)
    def cp(k: int) -> int:
        return transposed[k - 1] if 1 <= k <= len(transposed) else 0
    image = []
    for j in range(1, d + 1):
        image.append((theta[j - 1] + 1) // 2 + cp(2 * j - 1) - 2 * j + 1)
        if j <= d - epsilon:
            image.append((theta[j - 1] - 1) // 2 + cp(2 * j + 1) - 2 * j + 1)
    result = tuple(image)
    _strict(result)
    if sum(result) != sum(theta) or _alternating(result) != len(theta):
        raise ValueError((theta, result))
    return result


def _active_pair_from_strict(partition: Partition) -> tuple[Partition, int]:
    _strict(partition)
    alpha = _alternating(partition)
    size = (sum(partition) - alpha) // 2
    hits = []
    for lam in _bounded(size, alpha):
        k = alpha - (lam[0] if lam else 0)
        if k >= 0 and _sylvester(_odd_from_active(lam, k)) == partition:
            hits.append((lam, k))
    if len(hits) != 1:
        raise ValueError((partition, hits))
    return hits[0]


def _validate_high(n: int, partition: Partition) -> None:
    _strict(partition)
    if sum(partition) >= 2 * n:
        raise ValueError((n, partition, "not high"))
    delta = tuple(range(2 * n - 1, 0, -2))
    if any(part > delta[i] for i, part in enumerate(partition)):
        raise ValueError((n, partition, "does not fit"))


def _fitted_high(n: int) -> list[Partition]:
    delta = tuple(range(2 * n - 1, 0, -2))
    found = []
    def visit(row: int, upper: int, prefix: list[int], size: int) -> None:
        if size >= 2 * n:
            return
        if row == n:
            found.append(tuple(prefix))
            return
        for part in range(min(delta[row], upper), -1, -1):
            if part == 0:
                found.append(tuple(prefix))
                return
            visit(row + 1, part - 1, prefix + [part], size + part)
    visit(0, 2 * n, [], 0)
    return found


def _tail_record(n: int, partition: Partition) -> dict:
    _strict(partition) if partition else None
    tail = partition[1:]
    first = partition[0] if partition else 0
    deficit = (n - 1) ** 2 - sum(tail)
    alpha = n * n - sum(partition)
    if deficit < 0 or first != 2 * n - 1 - alpha + deficit or deficit > alpha:
        raise ValueError((n, partition, deficit, alpha))
    if tail and first <= tail[0]:
        raise ValueError((n, partition, "interface"))
    return {"alpha": alpha, "tail_deficit": deficit}


def _area_three_targets(n: int) -> list[dict]:
    if n == 1:
        return []
    full = tuple(range(2 * n - 1, 0, -2))
    records = []
    def visit(row: int, remaining: int, parts: list[int], losses: list[int]) -> None:
        if row == n:
            if remaining:
                return
            partition = tuple(x for x in parts if x)
            tail = _tail_record(n, partition)
            deficit = sum(losses[1:])
            if tail["alpha"] != 3 or tail["tail_deficit"] != deficit:
                raise ValueError((n, partition, losses, tail))
            records.append({"partition": list(partition), "tail_deficit": deficit})
            return
        original = full[row]
        for loss in range(min(3, remaining, original) + 1):
            part = original - loss
            if parts:
                previous = parts[-1]
                if previous == 0:
                    if part != 0:
                        continue
                elif previous <= part:
                    continue
            visit(row + 1, remaining - loss, parts + [part], losses + [loss])
    visit(0, 3, [], [])
    return records


class adc:
    p3 = staticmethod(_p3)
    bounded_partitions = staticmethod(_bounded)
    target_count = staticmethod(lambda n: 0 if n == 1 else n - 1 + math.comb(n, 3))
    area_three_target_records = staticmethod(_area_three_targets)


class haa:
    odd_from_active_pair = staticmethod(_odd_from_active)
    sylvester_image = staticmethod(_sylvester)
    alternating_sum = staticmethod(_alternating)


class sam:
    validate_high_partition = staticmethod(_validate_high)
    active_pair_from_strict = staticmethod(_active_pair_from_strict)
    fitted_high_partitions = staticmethod(_fitted_high)


class tdf:
    tail_deficit_record = staticmethod(_tail_record)


# The certificate layer below is replayed against the independent primitives above.

class VerificationError(ValueError):
    """A corrected target, recursive lift, capacity, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def staircase(n: int) -> Partition:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def short_prefix_target(n: int) -> Partition:
    """The recursive target omitted by zero-part truncation in round 107."""
    validate_order(n)
    require(n >= 3, n)
    return tuple(range(2 * n - 1, 4, -2))


def p4(size: int) -> int:
    require(type(size) is int, size)
    if size < 0:
        return 0
    value = sum(adc.p3(size - 4 * fours)
                for fours in range(size // 4 + 1))
    if size <= 20:
        require(value == len(adc.bounded_partitions(size, 4)),
                (size, value, "p4 direct enumeration"))
    return value


def F4(bound: int) -> int:
    require(type(bound) is int, bound)
    return sum(p4(size) for size in range(bound + 1)) if bound >= 0 else 0


def target_count(n: int) -> int:
    validate_order(n)
    if n == 1:
        return 0
    return 1 + (n - 1) * (n - 2) + math.comb(n, 4)


def nonrecursive_capacity(n: int) -> int:
    """Current nonrecursive targets; n=2 is the exceptional empty target."""
    validate_order(n)
    require(n >= 2, n)
    if n == 2:
        return 1
    return 2 * n - 4 + math.comb(n - 1, 3)


def source_count(n: int) -> int:
    validate_order(n)
    if n == 1:
        return 0
    return F4(n - 3)


def signed_source_excess(n: int) -> int:
    require(n >= 2, n)
    return source_count(n) - nonrecursive_capacity(n)


def residual_count(n: int) -> int:
    validate_order(n)
    return target_count(n) - source_count(n)


def boundary_surplus(n: int) -> int:
    """B_n=A_n-p4(n-3), defined for the recursive step n>=3."""
    validate_order(n)
    require(n >= 3, n)
    return nonrecursive_capacity(n) - p4(n - 3)


def area_four_target_records(n: int) -> list[dict]:
    """Enumerate row losses, allowing zero parts followed only by zero parts."""
    validate_order(n)
    if n == 1:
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
            tail = tdf.tail_deficit_record(n, partition)
            require(tail["alpha"] == 4, (n, partition, losses, tail))
            deficit = sum(losses[1:])
            require(deficit == tail["tail_deficit"],
                    (n, partition, losses, deficit, tail))
            if n == 2:
                require(partition == () and losses == [3, 1] and deficit == 1,
                        (n, partition, losses, deficit, "exceptional empty target"))
                loss_class = "exceptional_empty_order_two"
            elif deficit == 4:
                loss_class = "recursive"
            elif deficit == 3:
                loss_class = "nonrecursive_unit_first_loss"
            else:
                require(deficit == 2, (n, partition, losses, deficit))
                loss_class = "nonrecursive_double_first_loss"
            records.append({
                "partition": list(partition), "row_losses": losses,
                "first_row_loss": losses[0], "tail_deficit": deficit,
                "loss_class": loss_class,
                "restored_short_prefix": n >= 3 and partition == short_prefix_target(n),
            })
            return
        original = full[row]
        for loss in range(min(4, remaining, original) + 1):
            part = original - loss
            if parts:
                previous = parts[-1]
                if previous == 0:
                    if part != 0:
                        continue
                elif previous <= part:
                    continue
            visit(row + 1, remaining - loss, parts + [part], losses + [loss])

    visit(0, 4, [], [])
    records.sort(key=lambda row: tuple(row["partition"]), reverse=True)
    require(len(records) == len({tuple(row["partition"]) for row in records}),
            (n, "duplicate corrected area-four targets"))
    require(len(records) == target_count(n),
            (n, len(records), target_count(n), "corrected target census"))
    return records


def target_certificate(n: int, *, direct: bool = False,
                       include_records: bool = False) -> dict:
    validate_order(n)
    require(n >= 2, n)
    count = target_count(n)
    if n == 2:
        histogram = {1: 1}
        recursive = 0
        recurrence = "exceptional empty target; c_2,4=1"
    else:
        previous_three = adc.target_count(n - 1)
        previous = target_count(n - 1)
        histogram = {2: n - 2, 3: previous_three, 4: previous}
        histogram = {key: value for key, value in histogram.items() if value}
        recursive = previous
        require(count == nonrecursive_capacity(n) + recursive,
                (n, count, nonrecursive_capacity(n), recursive, "corrected recursion"))
        recurrence = "c_n4=n-2+c_(n-1),3+c_(n-1),4 for n>=3"
    records = area_four_target_records(n) if direct or include_records else None
    if records is not None:
        actual: dict[int, int] = {}
        for row in records:
            j = row["tail_deficit"]
            actual[j] = actual.get(j, 0) + 1
            if n >= 3:
                require(j in (2, 3, 4), (n, row, "nonexceptional deficit"))
            if row["restored_short_prefix"]:
                require(j == 4 and row["first_row_loss"] == 0,
                        (n, row, "restored recursive prefix"))
        require(actual == histogram and len(records) == count,
                (n, actual, histogram, len(records), count, "direct corrected census"))
        if n >= 3:
            require(sum(row["restored_short_prefix"] for row in records) == 1,
                    (n, "exactly one restored short prefix"))
    result = {
        "n": n, "target_count": count,
        "closed_target_count": "1+(n-1)(n-2)+binomial(n,4) for n>=2",
        "nonrecursive_target_count": nonrecursive_capacity(n),
        "recursive_target_count": recursive,
        "tail_deficit_histogram": {str(key): value for key, value in histogram.items()},
        "target_recursion": recurrence,
        "round_107_count_correction": 1,
        "exceptional_empty_order_two_target": n == 2,
        "direct_enumeration_checked": records is not None,
    }
    if include_records:
        result["records"] = records
    return result


def alpha_four_source_records(n: int) -> list[dict]:
    validate_order(n)
    require(n >= 2, n)
    records: list[dict] = []
    for size in range(n - 2):
        for lam in adc.bounded_partitions(size, 4):
            largest = lam[0] if lam else 0
            k = 4 - largest
            theta = haa.odd_from_active_pair(lam, k)
            source = haa.sylvester_image(theta)
            sam.validate_high_partition(n, source)
            require(haa.alternating_sum(source) == 4 and sum(source) == 4 + 2 * size,
                    (n, lam, source, "source size or alternating sum"))
            require(sam.active_pair_from_strict(source) == (lam, k),
                    (n, lam, k, source, "active inverse"))
            records.append({
                "active_lambda": list(lam), "active_lambda_size": size,
                "active_k": k, "source": list(source), "source_size": 4 + 2 * size,
                "second_exponent_conditional_on_C002": n * n - 4 - 2 * size,
                "boundary_stratum": size == n - 3,
            })
    require(len(records) == source_count(n), (n, len(records), source_count(n)))
    require(len(records) == len({tuple(row["source"]) for row in records}),
            (n, "source collision"))
    return records


def tail_bijection_certificate(n: int) -> dict:
    validate_order(n)
    require(n >= 3, n)
    records = area_four_target_records(n)
    recursive = [row for row in records if row["tail_deficit"] == 4]
    unit_first = [row for row in records if row["tail_deficit"] == 3]
    recursive_tails = [tuple(row["partition"][1:]) for row in recursive]
    unit_tails = [tuple(row["partition"][1:]) for row in unit_first]
    expected_recursive = [tuple(row["partition"]) for row in area_four_target_records(n - 1)]
    expected_unit = [tuple(row["partition"]) for row in adc.area_three_target_records(n - 1)]
    require(len(recursive_tails) == len(set(recursive_tails)) and
            set(recursive_tails) == set(expected_recursive),
            (n, "corrected recursive tail bijection"))
    require(len(unit_tails) == len(set(unit_tails)) and
            set(unit_tails) == set(expected_unit),
            (n, "unit-first tail bijection"))
    return {
        "n": n, "recursive_j4_targets": len(recursive),
        "lower_order_area_four_targets": len(expected_recursive),
        "recursive_tail_deletion_is_bijection": True,
        "nonrecursive_j3_targets": len(unit_first),
        "lower_order_area_three_targets": len(expected_unit),
        "unit_first_loss_tail_deletion_is_bijection": True,
        "restored_short_prefix_participates": True,
    }


def capacity_certificate(n: int, *, direct: bool = False,
                         include_records: bool = False) -> dict:
    validate_order(n)
    require(n >= 2, n)
    A = nonrecursive_capacity(n)
    S = source_count(n)
    signed = signed_source_excess(n)
    R = residual_count(n)
    require(S - A == signed and R == target_count(n) - S,
            (n, A, S, signed, R, "corrected capacity"))
    require(R > 0, (n, R, "corrected residual positivity"))
    require((signed > 0) == (n >= 79), (n, signed, "unchanged cliff threshold"))
    require(signed < 0 if n < 79 else signed > 0,
            (n, signed, "no zero signed excess after base correction"))
    records = alpha_four_source_records(n) if direct or include_records else None
    if records is not None:
        boundary = sum(row["boundary_stratum"] for row in records)
        require(boundary == p4(n - 3), (n, boundary, p4(n - 3), "boundary census"))
    result = {
        "n": n, "target_count": target_count(n), "source_count": S,
        "nonrecursive_target_capacity": A,
        "signed_source_excess_over_nonrecursive_capacity": signed,
        "minimum_sources_sent_to_recursive_j4_by_any_nonrecursive_only_injection": max(0, signed),
        "residual_target_count": R,
        "round_107_residual_correction": 1,
        "capacity_cliff_starts_at_order": 79,
        "nonrecursive_capacity_insufficient": signed > 0,
        "complete_recursive_source_fiber_injection_constructed": True,
        "natural_area_partner_constructed": False,
        "direct_source_enumeration_checked": records is not None,
    }
    if include_records:
        result["records"] = records
    return result


def boundary_capacity_certificate(n: int) -> dict:
    """Prove p4(n-3)<=A_n using strictification and a shifted polynomial."""
    validate_order(n)
    require(n >= 3, n)
    boundary = p4(n - 3)
    A = nonrecursive_capacity(n)
    B = boundary_surplus(n)
    strictification_numerator = math.comb(n + 6, 3)
    require(24 * boundary <= strictification_numerator,
            (n, boundary, strictification_numerator, "p4 strictification upper bound"))
    m = n - 4
    shifted = 23 * m ** 3 + 117 * m ** 2 + 310 * m
    if n == 3:
        require((boundary, A, B) == (1, 2, 1), (n, boundary, A, B, "order-three base"))
    else:
        require(144 * A - 6 * strictification_numerator == shifted >= 0,
                (n, A, strictification_numerator, shifted, "capacity polynomial"))
    require(B >= 0 and residual_count(n) == residual_count(n - 1) + B,
            (n, B, residual_count(n), residual_count(n - 1), "residual increment"))
    require(B > 0, (n, B, "strict residual growth"))
    return {
        "n": n, "boundary_sources_p4_n_minus_3": boundary,
        "nonrecursive_capacity_A": A, "nonrecursive_surplus_B": B,
        "strictification_upper_bound": "24*p4(n-3)<=binomial(n+6,3)",
        "strictification_numerator_binomial_n_plus_6_3": strictification_numerator,
        "shifted_polynomial_n_equals_m_plus_4": shifted if n >= 4 else None,
        "shifted_polynomial": "23*m^3+117*m^2+310*m>=0 for n=m+4>=4; n=3 checked directly",
        "previous_residual": residual_count(n - 1),
        "current_residual": residual_count(n),
        "residual_increment_equals_B": True,
        "residual_strictly_increases": True,
    }


def _injection_history(max_n: int) -> dict[int, list[dict]]:
    """Build all recursive injections through max_n in one deterministic pass."""
    validate_order(max_n)
    require(2 <= max_n <= 20, max_n)
    history: dict[int, list[dict]] = {2: []}
    for n in range(3, max_n + 1):
        targets = area_four_target_records(n)
        target_set = {tuple(row["partition"]) for row in targets}
        recursive_targets = {tuple(row["partition"]) for row in targets
                             if row["tail_deficit"] == 4}
        nonrecursive_targets = sorted(
            (tuple(row["partition"]) for row in targets if row["tail_deficit"] != 4),
            reverse=True)
        boundary_sources = [row for row in alpha_four_source_records(n)
                            if row["boundary_stratum"]]
        require(len(nonrecursive_targets) == nonrecursive_capacity(n),
                (n, len(nonrecursive_targets), nonrecursive_capacity(n)))
        require(len(boundary_sources) == p4(n - 3), (n, "boundary source count"))
        records: list[dict] = []
        for previous in history[n - 1]:
            target = (2 * n - 1,) + tuple(previous["target"])
            require(target in recursive_targets, (n, target, "interior target lift"))
            size = previous["active_lambda_size"]
            records.append({
                "active_lambda": previous["active_lambda"],
                "active_lambda_size": size,
                "source": previous["source"], "target": list(target),
                "conditional_second_exponent": n * n - 4 - 2 * size,
                "recursion_mode": "interior_source_and_target_lift",
                "exponent_shift_from_previous_order": 2 * n - 1,
            })
        for source, target in zip(boundary_sources, nonrecursive_targets):
            size = source["active_lambda_size"]
            records.append({
                "active_lambda": source["active_lambda"],
                "active_lambda_size": size,
                "source": source["source"], "target": list(target),
                "conditional_second_exponent": n * n - 4 - 2 * size,
                "recursion_mode": "boundary_source_to_nonrecursive_target",
                "exponent_shift_from_previous_order": None,
            })
        require(len(records) == source_count(n), (n, len(records), source_count(n)))
        require(len({tuple(row["source"]) for row in records}) == len(records),
                (n, "injection source collision"))
        require(len({tuple(row["target"]) for row in records}) == len(records),
                (n, "injection target collision"))
        require({tuple(row["target"]) for row in records} <= target_set,
                (n, "injection outside target fiber"))
        history[n] = records
    return history


def injection_certificate(n: int, *, direct: bool = False,
                          include_records: bool = False) -> dict:
    validate_order(n)
    require(n >= 2, n)
    S = source_count(n)
    R = residual_count(n)
    if n == 2:
        interior = boundary = 0
        B = None
        unused_nonrecursive = 0
        unused_recursive = 0
    else:
        interior = source_count(n - 1)
        boundary = p4(n - 3)
        B = boundary_surplus(n)
        unused_nonrecursive = B
        unused_recursive = residual_count(n - 1)
        require(S == interior + boundary and R == B + unused_recursive,
                (n, S, R, interior, boundary, B, unused_recursive, "injection arithmetic"))
    records = _injection_history(n)[n] if direct or include_records else None
    if records is not None:
        require(len(records) == S and len(records) == len({tuple(row["target"])
                                                           for row in records}),
                (n, "direct injection census"))
        actual_interior = sum(row["recursion_mode"] == "interior_source_and_target_lift"
                              for row in records)
        actual_boundary = sum(row["recursion_mode"] == "boundary_source_to_nonrecursive_target"
                              for row in records)
        require((actual_interior, actual_boundary) == (interior, boundary),
                (n, actual_interior, actual_boundary, interior, boundary))
        for row in records:
            size = row["active_lambda_size"]
            require(row["conditional_second_exponent"] == n * n - 4 - 2 * size,
                    (n, row, "source-side exponent"))
    result = {
        "n": n, "source_count": S, "target_count": target_count(n),
        "interior_sources_lifted": interior,
        "boundary_sources_assigned_to_nonrecursive_targets": boundary,
        "nonrecursive_surplus_B": B,
        "unused_nonrecursive_targets": unused_nonrecursive,
        "unused_recursive_targets_from_previous_order": unused_recursive,
        "residual_target_count": R,
        "base_exceptional_empty_target_is_unused": n == 2,
        "complete_source_fiber_injection_constructed": True,
        "fixed_target_independent_lexicographic_boundary_order": True,
        "source_side_conditional_exponent_lift_checked": records is not None,
        "full_target_residual_lift_assumed": False,
        "individual_residual_exponents_determined": False,
        "natural_area_partner_constructed": False,
        "direct_injection_checked": records is not None,
    }
    if include_records:
        result["records"] = records
    return result


def conditional_corner_certificate(n: int) -> dict:
    """C002 corner recursion and the separate full-residual-lift prediction."""
    validate_order(n)
    require(n >= 3, n)
    boundary = p4(n - 3)
    boundary_exponent = n * n - 2 * n + 2
    minimal_residual_exponent = n * n - 2 * n
    predicted = p4(n - 2)
    require(boundary_exponent == (n - 1) ** 2 + 1,
            (n, boundary_exponent, "boundary exponent"))
    require(predicted == p4((n + 1) - 3), (n, predicted, "next boundary prediction"))
    return {
        "n": n,
        "corner_recursion": "H_n=t^(2n-1)*H_(n-1)+p4(n-3)*q^4*t^(n^2-2n+2)",
        "boundary_source_count": boundary,
        "boundary_second_exponent": boundary_exponent,
        "previous_minimal_residual_lifts_to_current_boundary": True,
        "minimal_residual_exponent": minimal_residual_exponent,
        "full_target_lift_coefficient_relation": "p4(n-3)=X_(n-1)+Y_n, Y_n>=0",
        "pure_lifted_residual_boundary_absorption_prediction": "X_n=p4(n-2)",
        "predicted_minimal_residual_multiplicity": predicted,
        "prediction_conditional_on_C002_symmetry_and_full_target_lift": True,
        "prediction_is_not_a_target_independent_theorem": True,
    }


def order_79_corrected_certificate() -> dict:
    n = 79
    A = nonrecursive_capacity(n)
    S = source_count(n)
    require((A, S, S - A) == (76230, 76419, 189), (A, S, S - A))
    require(signed_source_excess(78) == -572, signed_source_excess(78))
    require(residual_count(n) == 1432089, residual_count(n))
    return {
        "n": n, "nonrecursive_capacity": A, "source_count": S,
        "nonrecursive_only_minimum_recursive_sources": 189,
        "signed_excess_at_order_78": -572,
        "capacity_cliff_unchanged_by_base_case_erratum": True,
        "target_count_corrected": target_count(n),
        "residual_target_count_corrected": residual_count(n),
        "round_107_residual_was_smaller_by": 1,
        "complete_recursive_injection_exists": True,
        "particular_source_forced": False,
        "natural_area_partner_constructed": False,
    }


def verify_order(n: int) -> dict:
    validate_order(n)
    high = sam.fitted_high_partitions(n)
    actual = [mu for mu in high if haa.alternating_sum(mu) == 4]
    targets = area_four_target_records(n)
    if n == 1:
        require(not targets and not actual, (n, targets, actual))
        return {"n": n, "area_four_targets": 0, "high_alpha_four_sources": 0,
                "corrected_target_classification_checked": True,
                "source_census_checked": True}
    generated = [tuple(row["source"]) for row in alpha_four_source_records(n)]
    require(set(generated) == set(actual) and len(generated) == len(actual),
            (n, generated, actual, "high alpha-four census"))
    target_certificate(n, direct=True)
    if n >= 3:
        tail_bijection_certificate(n)
    return {"n": n, "area_four_targets": len(targets),
            "high_alpha_four_sources": len(generated),
            "corrected_target_classification_checked": True,
            "source_census_checked": True,
            "dual_tail_bijections_checked": n >= 3}


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 4 <= max_n <= 7, max_n)
    orders = [verify_order(n) for n in range(1, max_n + 1)]
    target_details = [target_certificate(n, direct=True, include_records=True)
                      for n in range(2, 21)]
    source_details = [capacity_certificate(n, direct=True, include_records=True)
                      for n in range(2, 21)]
    target_formulas = [target_certificate(n) for n in range(2, 101)]
    capacity_formulas = [capacity_certificate(n) for n in range(2, 101)]
    boundaries = [boundary_capacity_certificate(n) for n in range(3, 101)]
    tails = [tail_bijection_certificate(n) for n in range(3, 21)]
    injections = [injection_certificate(n, direct=True, include_records=True)
                  for n in range(2, 21)]
    corners = [conditional_corner_certificate(n) for n in range(3, 101)]
    cliff = order_79_corrected_certificate()
    injection_record_count = sum(len(row["records"]) for row in injections)
    result = {
        "schema": "typeb-area-four-recursive-lift-round-108-v1",
        "orders": orders,
        "target_details_orders_2_through_20": target_details,
        "source_details_orders_2_through_20": source_details,
        "target_formula_orders_2_through_100": target_formulas,
        "capacity_formula_orders_2_through_100": capacity_formulas,
        "boundary_capacity_orders_3_through_100": boundaries,
        "dual_tail_bijections_orders_3_through_20": tails,
        "recursive_injections_orders_2_through_20": injections,
        "conditional_corner_orders_3_through_100": corners,
        "order_79_corrected_certificate": cliff,
        "summary": {
            "area_four_targets_in_low_orders": sum(row["area_four_targets"] for row in orders),
            "high_alpha_four_sources_in_low_orders": sum(row["high_alpha_four_sources"]
                                                        for row in orders),
            "detailed_target_records": sum(len(row["records"]) for row in target_details),
            "detailed_source_records": sum(len(row["records"]) for row in source_details),
            "recursive_injection_records": injection_record_count,
            "target_formula_orders": len(target_formulas),
            "capacity_formula_orders": len(capacity_formulas),
            "boundary_capacity_orders": len(boundaries),
            "dual_tail_bijections_checked": len(tails),
            "recursive_injection_orders_checked": len(injections),
            "conditional_corner_orders": len(corners),
            "capacity_cliff_order": 79,
            "order_79_nonrecursive_only_minimum_recursive_sources": 189,
            "order_79_residual_target_count_corrected": residual_count(79),
            "order_10_minimal_residual_multiplicity_prediction": p4(8),
            "complete_area_four_fiber_injection_constructed": True,
            "residuals_strictly_increase_for_n_at_least_3": True,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "round_107_erratum": {
            "old_witness_preserved_unchanged": True,
            "old_enumerator_stopped_after_zero_part": True,
            "missed_order_two_empty_target": True,
            "missed_short_prefix_family": "(2n-1,2n-3,...,5), n>=3",
            "target_and_residual_counts_increase_by_one_for_n_at_least_2": True,
            "nonrecursive_classification_for_n_at_least_3_unchanged": True,
            "order_79_capacity_cliff_unchanged": True,
            "old_order_two_zero_residual_claim_withdrawn": True,
        },
        "metadata": {
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "main_construction_uses_round_107_target_enumerator": False,
            "complete_injection_is_recursive_but_not_natural": True,
            "source_side_exponent_lift_conditional_on_C002_and_symmetry": True,
            "full_target_residual_lift_not_assumed_by_injection": True,
            "minimal_residual_flow_prediction_not_used_by_main_injection": True,
            "individual_residual_exponents_determined": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }
    encoded = json.dumps(result, ensure_ascii=False, sort_keys=True,
                         separators=(",", ":")).encode()
    result["content_sha256_before_this_field"] = hashlib.sha256(encoded).hexdigest()
    return result



def main() -> None:
    if not __debug__:
        raise VerificationError("optimized Python mode is refused")
    observed = json.loads(DEFAULT_WITNESS.read_text(encoding="utf-8"))
    expected = build_analysis()
    require(observed == expected, "independent full-witness replay differs")
    digest = hashlib.sha256(DEFAULT_WITNESS.read_bytes()).hexdigest()
    print(json.dumps({
        "status": "ok", "sha256": digest,
        **observed["summary"],
        "project_module_imported": False,
        "target_file_read": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
