#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 014."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path


def binomial(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def ratio(m: int, s: int, r: int) -> Fraction:
    value = Fraction(m, r)
    for j in range(s + 1, m):
        value *= Fraction(j, r - j)
    return value


def shifted(m: int, coefficients, r: int) -> Fraction:
    return sum((Fraction(a) * binomial(r - 1, s) for s, a in enumerate(coefficients)), Fraction())


def head_product(m: int, r: int, k: int) -> Fraction:
    value = Fraction(1)
    for j in range(m - k, m):
        value *= Fraction(j, r - j)
    return value


def tail_mass(m: int, coefficients, k: int) -> Fraction:
    return sum((Fraction(a) * Fraction(2 ** s, 2 ** (m - k - 1))
                for s, a in enumerate(coefficients[:m - k])), Fraction())


def mixed(m: int, coefficients, r: int, k: int) -> Fraction:
    assert 0 <= k < m and r >= max(m, 3 * (m - k - 1))
    head = sum((Fraction(coefficients[s]) * ratio(m, s, r)
                for s in range(m - k, m)), Fraction())
    return head + Fraction(m, r) * head_product(m, r, k) * tail_mass(m, coefficients, k)


def defect(m: int, coefficients, r: int, k: int) -> Fraction:
    j = m - k - 1
    q = Fraction(j, r - j)
    return (Fraction(m, r) * head_product(m, r, k) *
            (Fraction(1, 2) - q) * tail_mass(m, coefficients, k + 1))


def families(m: int):
    top = tuple(Fraction(int(s == m - 1)) for s in range(m))
    constant = (Fraction(2 ** (m - 1)),) + (Fraction(0),) * (m - 1)
    mixed_family = tuple(Fraction(s + 1, 2) for s in range(m))
    extra = (Fraction(5),) + (Fraction(0),) * (m - 2) + ((Fraction(1),) if m > 1 else ())
    return top, constant, mixed_family, extra


def fraction_data(value: Fraction | int) -> list[int]:
    value = Fraction(value)
    return [value.numerator, value.denominator]


def named_example() -> None:
    coefficients = (5, 0, 1)
    assert shifted(3, coefficients, 5) == 11 and binomial(5, 3) == 10
    assert shifted(3, coefficients, 6) == 15 and binomial(6, 3) == 20
    assert [mixed(3, coefficients, 6, k) for k in range(3)] == [
        Fraction(9, 8), Fraction(9, 8), Fraction(3, 4)]
    assert defect(3, coefficients, 6, 1) == Fraction(3, 8)
    mass = sum((Fraction(a) * Fraction(2 ** s, 2 ** 2)
                for s, a in enumerate(coefficients)), Fraction())
    assert max(3, 6, math.ceil(3 * mass)) == 7


def general_audit() -> dict:
    bound_checks = cut_checks = exact_checks = 0
    for m in range(1, 8):
        for coefficients in families(m):
            assert len(coefficients) == m and all(a >= 0 for a in coefficients)
            for r in range(m, 3 * m + 3):
                direct = shifted(m, coefficients, r) / binomial(r, m)
                for k in range(m):
                    if r < max(m, 3 * (m - k - 1)):
                        continue
                    bound = mixed(m, coefficients, r, k)
                    assert direct <= bound
                    bound_checks += 1
                    if k == m - 1:
                        assert direct == bound
                        exact_checks += 1
                    if k < m - 1:
                        change = defect(m, coefficients, r, k)
                        assert bound - mixed(m, coefficients, r, k + 1) == change >= 0
                        cut_checks += 1
    assert (bound_checks, cut_checks, exact_checks) == (1188, 880, 308)
    return {
        "maximum_core_count": 7,
        "mixed_bound_checks": bound_checks,
        "cut_defect_identity_checks": cut_checks,
        "monotone_cut_checks": cut_checks,
        "full_exact_cut_checks": exact_checks,
        "violations": 0,
        "finite_audit_is_not_the_arbitrary_m_proof": True,
    }


def path_coefficient(d: int, t: int) -> int:
    return binomial(t + 1, 2 * t - d)


def contact_coefficients(m: int, d: int):
    return tuple(Fraction(path_coefficient(d, m - s)) for s in range(m))


def components(m: int, d: int):
    first = path_coefficient(d, 1)
    second = path_coefficient(d, 2)
    tail = sum((path_coefficient(d, t) * Fraction(8, 2 ** t)
                for t in range(3, m + 1)), Fraction())
    return first, second, tail


def contact_bound(m: int, r: int, d: int) -> Fraction:
    first, second, tail = components(m, d)
    q1 = Fraction(m - 1, r - m + 1)
    q2 = Fraction(m - 2, r - m + 2)
    return Fraction(m, r) * (first + second * q1 + q1 * q2 * tail)


def old_threshold(m: int) -> int:
    return 3 * m - 1 if m <= 3 else 3 * m - 2 if m <= 10 else 3 * m - 3


def numerator_certificates(j: int, m: int):
    r = 3 * m - j
    q1 = Fraction(m - 1, r - m + 1)
    q2 = Fraction(m - 2, r - m + 2)
    first = (r - m * (2 + q1)) * (r - m + 1)
    second = (r - m * (1 + 3 * q1 + q1 * q2)) * (r - m + 1) * (r - m + 2)
    expected = {
        1: (m * (m - 1), m * (m * m + 6 * m - 1)),
        2: (m * m - 4 * m + 2, m * (m - 2) * (m - 1)),
        3: ((m - 6) * (m - 1), (m - 1) * (m * m - 11 * m + 6)),
    }[j]
    assert (first, second) == expected
    return expected


def direct_rank_values(m: int, r: int):
    periodic = binomial(r, m)
    values = [periodic]
    for d in range(1, 2 * m + 1):
        values.append(int(shifted(m, contact_coefficients(m, d), r)))
    return values


def contact_audit() -> dict:
    bound_checks = numerator_checks = 0
    worst = Fraction(0)
    worst_type = None
    for m in range(3, 17):
        r = old_threshold(m)
        j = 1 if m <= 3 else 2 if m <= 10 else 3
        first_num, second_num = numerator_certificates(j, m)
        assert first_num > 0 and second_num > 0
        numerator_checks += 2
        q1 = Fraction(m - 1, r - m + 1)
        q2 = Fraction(m - 2, r - m + 2)
        for d in range(1, 2 * m + 1):
            coefficients = contact_coefficients(m, d)
            bound = contact_bound(m, r, d)
            direct = shifted(m, coefficients, r) / binomial(r, m)
            assert bound == mixed(m, coefficients, r, 2)
            assert direct <= bound < 1
            first, second, tail = components(m, d)
            assert first + Fraction(second, 2) + tail / 4 <= Fraction(11, 4)
            if d >= 3:
                outer = Fraction(m, r) * q1 * (3 + 5 * q2)
                assert first == 0 and second <= 3
                assert bound <= outer <= contact_bound(m, r, 2)
            bound_checks += 1
            if bound > worst:
                worst, worst_type = bound, {"core_count": m, "rank": r, "d": d}
    assert (bound_checks, numerator_checks) == (266, 28)
    assert worst == Fraction(209, 210)
    assert worst_type == {"core_count": 11, "rank": 30, "d": 2}
    first = direct_rank_values(1, 2)
    second = direct_rank_values(2, 5)
    assert first[0] == max(first[1:]) == 2
    assert [d for d in range(1, 3) if first[d] == 2] == [1]
    assert second[0] == 10 and max(second[1:]) == 9
    coefficients = contact_coefficients(11, 2)
    assert mixed(11, coefficients, 30, 0) == mixed(11, coefficients, 30, 1) == Fraction(121, 120)
    assert mixed(11, coefficients, 30, 2) == Fraction(209, 210)
    assert mixed(11, coefficients, 30, 1) - mixed(11, coefficients, 30, 2) == Fraction(11, 840)
    assert shifted(11, coefficients, 30) == 54367170 and binomial(30, 11) == 54627300
    return {
        "contact_second_cut_bound_checks": bound_checks,
        "half_mass_component_checks": bound_checks,
        "certificate_numerator_checks": numerator_checks,
        "strict_old_threshold_checks": bound_checks,
        "worst_replayed_bound": fraction_data(worst),
        "worst_replayed_type": worst_type,
        "small_initial_rows": [
            {"core_count": 1, "rank": 2, "periodic_value": 2,
             "maximum_nonperiodic_value": 2, "nonperiodic_types_attaining_maximum": [1],
             "periodic_strictly_dominates": False},
            {"core_count": 2, "rank": 5, "periodic_value": 10,
             "maximum_nonperiodic_value": 9, "nonperiodic_types_attaining_maximum": [1],
             "periodic_strictly_dominates": True},
        ],
        "large_exact_arithmetic_bases_needed": False,
        "violations": 0,
    }


def verify_witness(path: Path, general: dict, contact: dict) -> None:
    result = json.loads(path.read_bytes())
    assert result["metadata"]["round"] == 14
    assert [row["id"] for row in result["arbitrary_order_theorems"]] == [
        "B01-T065", "B01-T066", "B01-T067"]
    example = result["named_example"]
    assert example["mixed_bounds_at_rank_6_by_cut"] == [[9, 8], [9, 8], [3, 4]]
    assert example["before"]["shifted_value"] == [11, 1]
    assert example["at"]["shifted_value"] == [15, 1]
    assert result["targeted_audit"] == general
    replay = result["contact_path_replay"]
    for key, value in contact.items():
        assert replay[key] == value, key
    improvement = replay["m11_base_elimination"]
    assert improvement["cut_0_bound"] == improvement["cut_1_bound"] == [121, 120]
    assert improvement["cut_2_bound"] == [209, 210]
    assert improvement["second_cut_defect"] == [11, 840]
    assert improvement["direct_nonperiodic_value"] == 54367170
    assert improvement["periodic_value"] == 54627300
    print(f"verified {path}", file=__import__('sys').stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    named_example()
    general = general_audit()
    contact = contact_audit()
    if args.verify:
        root = Path(__file__).resolve().parents[1]
        verify_witness(root / "见证" / "运输" / "branch01-shifted-binomial-mixed-certificate.json",
                       general, contact)
    else:
        print(f"independent audit passed: {general['mixed_bound_checks']} mixed bounds, "
              f"{contact['strict_old_threshold_checks']} contact thresholds, 0 violations")


if __name__ == "__main__":
    main()
