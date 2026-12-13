#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 015."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def binomial(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def evaluate(coefficients, x: Fraction) -> Fraction:
    return sum((Fraction(a) * x ** i for i, a in enumerate(coefficients)), Fraction())


def brute_convolution(m: int, coefficients, r: int) -> Fraction:
    """Actually multiply the two polynomials and extract coefficient m."""
    source = [binomial(r - 1, j) for j in range(r)]
    product = [Fraction(0)] * (r - 1 + len(coefficients))
    for i, a in enumerate(coefficients):
        for j, b in enumerate(source):
            product[i + j] += Fraction(a) * b
    return product[m] if m < len(product) else Fraction(0)


def ratio(m: int, t: int, r: int) -> Fraction:
    if t == 0:
        return Fraction(r - m, r)
    value = Fraction(m, r)
    for ell in range(1, t):
        value *= Fraction(m - ell, r - m + ell)
    return value


def profile_ratio(m: int, coefficients, r: int) -> Fraction:
    return sum((Fraction(a) * ratio(m, t, r)
                for t, a in enumerate(coefficients) if t <= m), Fraction())


def limit_value(coefficients, x: Fraction) -> Fraction:
    return evaluate(coefficients, x) / (x + 1)


def path_coefficient(d: int, t: int) -> int:
    return binomial(t + 1, 2 * t - d)


def contact_polynomial(d: int) -> tuple[int, ...]:
    return tuple(path_coefficient(d, t) for t in range(d + 2))


def add(left, right):
    size = max(len(left), len(right))
    return tuple((left[i] if i < len(left) else 0) +
                 (right[i] if i < len(right) else 0) for i in range(size))


def recurrence_polynomial(d: int) -> tuple[int, ...]:
    if d == 0:
        return (1, 1)
    if d == 1:
        return (0, 2, 1)
    previous = add(recurrence_polynomial(d - 1), recurrence_polynomial(d - 2))
    return (0,) + previous


def contact_g(d: int, x: Fraction) -> Fraction:
    direct = evaluate(contact_polynomial(d), x)
    recurrence = evaluate(recurrence_polynomial(d), x)
    require(direct == recurrence, (d, x, "closed coefficients versus recurrence"))
    return direct


def growth_data(x: Fraction):
    lam = x + Fraction(1, 2)
    constant = min(1 + x, (2 * x + x * x) / lam)
    margin = x * (1 + lam) - lam * lam
    require(lam > 1 and constant > 0 and margin == (2 * x - 1) / 4 > 0,
            (x, "growth data"))
    return lam, constant


def general_audit() -> dict:
    families = ((1,), (1, 1), (0, 2, 1), (0, 1, 3, 1), (2, 1, 0, 3))
    ratio_checks = periodic_checks = 0
    for m in range(1, 7):
        for r in range(m, 3 * m + 2):
            for coefficients in families:
                value = brute_convolution(m, coefficients, r)
                require(profile_ratio(m, coefficients, r) == value / binomial(r, m),
                        (m, r, coefficients, "profile ratio"))
                ratio_checks += 1
                if coefficients == (1, 1):
                    require(value == binomial(r, m), (m, r, "Pascal"))
                    periodic_checks += 1
    limit_checks = 0
    for x in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2)):
        require(limit_value((1, 1), x) == 1, (x, "periodic limit"))
        require(limit_value((1,), x) == 1 / (x + 1), (x, "constant limit"))
        limit_checks += 2
    require((ratio_checks, periodic_checks, limit_checks) == (270, 54, 8), "general counts")
    return {
        "maximum_core_count": 6, "polynomial_families": 5,
        "exact_convolution_ratio_checks": ratio_checks,
        "periodic_pascal_checks": periodic_checks,
        "exact_limit_evaluation_checks": limit_checks,
        "violations": 0, "finite_audit_is_not_the_limit_proof": True,
    }


def phase_audit() -> dict:
    recurrence_checks = upper_checks = growth_checks = margin_checks = 0
    for x in (Fraction(1, 4), Fraction(1, 2), Fraction(53, 100), Fraction(2, 3)):
        require(contact_g(0, x) == 1 + x and contact_g(1, x) == 2 * x + x * x,
                (x, "initials"))
        for d in range(2, 13):
            require(contact_g(d, x) == x * (contact_g(d - 1, x) + contact_g(d - 2, x)),
                    (d, x, "recurrence"))
            recurrence_checks += 1
        if x <= Fraction(1, 2):
            for d in range(13):
                value = contact_g(d, x)
                require(value <= 1 + x, (d, x, "upper"))
                if d >= 1:
                    require(value < 1 + x, (d, x, "strict upper"))
                upper_checks += 1
        else:
            lam, constant = growth_data(x)
            margin_checks += 1
            for d in range(13):
                require(contact_g(d, x) >= constant * lam ** d, (d, x, "growth"))
                growth_checks += 1
    require((recurrence_checks, upper_checks, growth_checks, margin_checks) ==
            (44, 26, 26, 2), "phase counts")
    return {
        "maximum_d": 12, "rational_x_values": ["1/4", "1/2", "53/100", "2/3"],
        "recurrence_checks": recurrence_checks, "upper_phase_checks": upper_checks,
        "exponential_growth_checks": growth_checks,
        "growth_margin_identity_checks": margin_checks,
        "growth_lambda": "lambda=x+1/2>1",
        "growth_margin": "x(1+lambda)-lambda^2=(2x-1)/4>0 for x>1/2",
        "violations": 0, "finite_audit_is_not_the_phase_transition_proof": True,
    }


def cubic(m: int, r: int) -> int:
    return (r ** 3 + (3 - 3 * m) * r ** 2 + (2 - 3 * m) * r +
            m ** 3 - 3 * m ** 2 + 2 * m)


def d2_bound(m: int, r: int) -> Fraction:
    q1 = Fraction(m - 1, r - m + 1)
    q2 = Fraction(m - 2, r - m + 2)
    return Fraction(m, r) * (1 + 3 * q1 + q1 * q2)


def first_d2_rank(m: int) -> int:
    for r in range(m, 3 * m + 1):
        if cubic(m, r) >= 0:
            require(d2_bound(m, r) <= 1, (m, r, "cubic versus bound"))
            return r
    raise RuntimeError((m, "missing d2 rank"))


def rank_values(m: int, r: int):
    return [sum((Fraction(path_coefficient(d, t)) * binomial(r - 1, m - t)
                 for t in range(min(d + 1, m) + 1)), Fraction())
            for d in range(2 * m + 1)]


def counterexample_audit() -> dict:
    require(first_d2_rank(3) == 7, "small first rank")
    values = rank_values(3, 7)
    maximum = max(values[1:])
    small = {
        "core_count": 3, "rank": 7, "periodic_value": values[0],
        "d1_value": values[1], "d2_value": values[2],
        "maximum_nonperiodic_value": maximum,
        "maximizing_types": [d for d in range(1, 7) if values[d] == maximum],
        "d2_bound": [34, 35],
    }
    require((values[0], values[1], values[2]) == (35, 36, 34) and
            small["maximizing_types"] == [1] and d2_bound(3, 7) == Fraction(34, 35), small)
    pre_drift = 0
    drift = None
    for m in range(5, 53):
        r = first_d2_rank(m)
        values = rank_values(m, r)
        maximum = max(values[1:])
        maximizers = [d for d in range(1, 2 * m + 1) if values[d] == maximum]
        bound = d2_bound(m, r)
        require(bound == Fraction(values[2], values[0]) <= 1, (m, r, "d2 normalized"))
        if m < 52:
            require(maximizers == [2] and maximum <= values[0], (m, r, maximizers))
            pre_drift += 1
            continue
        require(maximizers == [4] and maximum > values[0] > values[2], (m, r, maximizers))
        for d in (0, 2, 4):
            require(brute_convolution(m, contact_polynomial(d), r) == values[d],
                    (m, r, d, "full polynomial product cross-check"))
        drift = {
            "core_count": m, "rank": r, "periodic_value": values[0],
            "d2_value": values[2], "d4_value": values[4],
            "maximum_nonperiodic_value": maximum, "maximizing_types": maximizers,
            "d2_bound": [bound.numerator, bound.denominator],
            "d2_normalized": [bound.numerator, bound.denominator],
            "d4_normalized": [Fraction(values[4], values[0]).numerator,
                              Fraction(values[4], values[0]).denominator],
            "d2_cubic_value": cubic(m, r), "previous_rank_cubic_value": cubic(m, r - 1),
            "periodic_dominates_all": False,
        }
    require(pre_drift == 47 and drift is not None and
            (drift["core_count"], drift["rank"], drift["d2_cubic_value"],
             drift["previous_rank_cubic_value"]) == (52, 148, 288, -19692), drift)
    return {
        "absolute_minimal_d2_control_counterexample": small,
        "refined_d2_regime_range_before_drift": [5, 51], "pre_drift_rows": pre_drift,
        "first_larger_drifting_type_counterexample": drift, "violations": 0,
        "finite_minimality_is_an_audit_not_the_asymptotic_proof": True,
    }


def verify_critical_examples(result: dict) -> None:
    critical = result["fixed_profile_critical_examples"]
    require(critical["d1"]["G_minus_1_minus_x_coefficients"] == [-1, 1, 1], "d1 equation")
    require(critical["d2"]["G_minus_1_minus_x_coefficients"] == [-1, 0, 3, 1], "d2 equation")
    require(critical["d2"]["y_equation_coefficients_for_y_equals_1_over_x"] ==
            [-1, -3, 0, 1], "d2 reciprocal equation")
    require(contact_polynomial(1) == (0, 2, 1) and
            contact_polynomial(2) == (0, 1, 3, 1), "critical polynomials")


def verify_witness(path: Path, general: dict, phase: dict, counterexamples: dict) -> None:
    result = json.loads(path.read_bytes())
    require(result["metadata"]["round"] == 15, "round")
    require([row["id"] for row in result["arbitrary_order_theorems"]] ==
            ["B01-T068", "B01-T069", "B01-T070"], "theorem ids")
    require(result["targeted_audit"] == general, "general audit")
    require(result["contact_phase_transition"] == phase, "phase audit")
    require(result["counterexamples"] == counterexamples, "counterexamples")
    verify_critical_examples(result)
    require(result["definitions"]["sharp_asymptotic"] == "R*(m)/m->3", "asymptotic")
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    general = general_audit()
    phase = phase_audit()
    counterexamples = counterexample_audit()
    if args.verify:
        root = Path(__file__).resolve().parents[1]
        verify_witness(root / "见证" / "运输" / "branch01-binomial-convolution-asymptotic.json",
                       general, phase, counterexamples)
    else:
        print(f"independent audit passed: {general['exact_convolution_ratio_checks']} profile ratios, "
              f"{phase['recurrence_checks']} recurrences, "
              f"{counterexamples['pre_drift_rows'] + 1} critical ranks, 0 violations")


if __name__ == "__main__":
    main()
