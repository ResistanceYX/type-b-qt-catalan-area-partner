#!/usr/bin/env python3
"""Branch 01, Round 015: binomial-convolution limits and a sharp uniform asymptotic.

A fixed polynomial profile has limit G(x)/(1+x) when r/m tends to 1+1/x.
For the contact recurrence, x=1/2 is the exact phase boundary.  Consequently
fixed-d critical ratios tend to 3 and the actual first uniform dominance rank
has linear asymptotic 3m.  The d=2 constant is fixed-type, not uniform.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_shifted_binomial_mixed_certificate as previous

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-binomial-convolution-asymptotic.json"
VerificationError = previous.VerificationError
require = previous.require
canonical_bytes = previous.canonical_bytes
path = previous.path

BRANCH = "01"
ROUND = 15
DATE = "2026-12-12"
PREVIOUS_ROUND_COMMIT = "d5ad53dac4685fa1a5ca10551416ef472e46c14e"
GENERAL_AUDIT_MAX_M = 6
RECURRENCE_AUDIT_MAX_D = 12
DRIFT_AUDIT_MAX_M = 52

Polynomial = tuple[Fraction, ...]


def fraction_data(value: Fraction | int) -> list[int]:
    value = Fraction(value)
    return [value.numerator, value.denominator]


def validate_polynomial(coefficients) -> Polynomial:
    require(len(coefficients) >= 1, coefficients)
    values = []
    for value in coefficients:
        require(type(value) in (int, Fraction), coefficients)
        values.append(Fraction(value))
    return tuple(values)


def safe_binomial(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def evaluate(coefficients, x: Fraction | int) -> Fraction:
    values = validate_polynomial(coefficients)
    x = Fraction(x)
    return sum((value * x ** degree for degree, value in enumerate(values)), Fraction(0))


def convolution_value(core_count: int, coefficients, rank: int) -> Fraction:
    """[z^m](1+z)^(r-1)G(z), without reading any saved target."""
    m, r = core_count, rank
    values = validate_polynomial(coefficients)
    require(type(m) is int and m >= 1 and type(r) is int and r >= m, (m, r))
    return sum((value * safe_binomial(r - 1, m - degree)
                for degree, value in enumerate(values) if degree <= m), Fraction(0))


def binomial_ratio(core_count: int, degree: int, rank: int) -> Fraction:
    """C(r-1,m-t)/C(r,m), including the t=0 boundary case."""
    m, t, r = core_count, degree, rank
    require(type(m) is int and m >= 1 and type(t) is int and 0 <= t <= m and
            type(r) is int and r >= m, (m, t, r))
    if t == 0:
        return Fraction(r - m, r)
    value = Fraction(m, r)
    for ell in range(1, t):
        value *= Fraction(m - ell, r - m + ell)
    return value


def profile_ratio(core_count: int, coefficients, rank: int) -> Fraction:
    values = validate_polynomial(coefficients)
    return sum((value * binomial_ratio(core_count, degree, rank)
                for degree, value in enumerate(values) if degree <= core_count), Fraction(0))


def profile_limit(coefficients, x: Fraction | int) -> Fraction:
    """The proved fixed-profile limit, evaluated exactly at rational x."""
    x = Fraction(x)
    require(x > 0, x)
    return evaluate(coefficients, x) / (x + 1)


def contact_polynomial(d: int) -> Polynomial:
    require(type(d) is int and d >= 0, d)
    return tuple(Fraction(value) for value in path.closed_form_g_polynomial(d))


def contact_g(d: int, x: Fraction | int) -> Fraction:
    return evaluate(contact_polynomial(d), x)


def growth_data(x: Fraction | int) -> tuple[Fraction, Fraction, Fraction]:
    """Rational exponential lower-bound data for x>1/2."""
    x = Fraction(x)
    require(x > Fraction(1, 2), x)
    lam = x + Fraction(1, 2)
    constant = min(1 + x, (2 * x + x * x) / lam)
    margin = x * (1 + lam) - lam * lam
    require(lam > 1 and constant > 0 and margin == (2 * x - 1) / 4 > 0,
            (x, lam, constant, margin))
    return lam, constant, margin


def general_audit() -> dict:
    families = (
        (Fraction(1),),
        (Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(2), Fraction(1)),
        (Fraction(0), Fraction(1), Fraction(3), Fraction(1)),
        (Fraction(2), Fraction(1), Fraction(0), Fraction(3)),
    )
    ratio_checks = periodic_checks = 0
    for m in range(1, GENERAL_AUDIT_MAX_M + 1):
        for r in range(m, 3 * m + 2):
            for coefficients in families:
                value = convolution_value(m, coefficients, r)
                normalized = profile_ratio(m, coefficients, r)
                require(value == sum((a * safe_binomial(r - 1, m - t)
                                      for t, a in enumerate(coefficients) if t <= m), Fraction(0)),
                        (m, r, coefficients))
                require(normalized == value / safe_binomial(r, m),
                        (m, r, coefficients, "exact profile ratio"))
                ratio_checks += 1
                if coefficients == (Fraction(1), Fraction(1)):
                    require(value == safe_binomial(r, m) and normalized == 1,
                            (m, r, "periodic Pascal profile"))
                    periodic_checks += 1
    limit_checks = 0
    for x in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2)):
        require(profile_limit((1, 1), x) == 1, (x, "periodic limit"))
        require(profile_limit((1,), x) == 1 / (x + 1), (x, "constant limit"))
        limit_checks += 2
    return {
        "maximum_core_count": GENERAL_AUDIT_MAX_M,
        "polynomial_families": len(families),
        "exact_convolution_ratio_checks": ratio_checks,
        "periodic_pascal_checks": periodic_checks,
        "exact_limit_evaluation_checks": limit_checks,
        "violations": 0,
        "finite_audit_is_not_the_limit_proof": True,
    }


def contact_phase_audit() -> dict:
    recurrence_checks = upper_checks = growth_checks = 0
    margin_checks = 0
    for x in (Fraction(1, 4), Fraction(1, 2), Fraction(53, 100), Fraction(2, 3)):
        require(contact_g(0, x) == 1 + x and contact_g(1, x) == 2 * x + x * x,
                (x, "initial polynomials"))
        for d in range(2, RECURRENCE_AUDIT_MAX_D + 1):
            require(contact_g(d, x) == x * (contact_g(d - 1, x) + contact_g(d - 2, x)),
                    (d, x, "contact recurrence"))
            recurrence_checks += 1
        if x <= Fraction(1, 2):
            for d in range(RECURRENCE_AUDIT_MAX_D + 1):
                require(contact_g(d, x) <= 1 + x, (d, x, "upper phase"))
                if d >= 1:
                    require(contact_g(d, x) < 1 + x, (d, x, "strict nonperiodic upper phase"))
                upper_checks += 1
        else:
            lam, constant, margin = growth_data(x)
            margin_checks += 1
            for d in range(RECURRENCE_AUDIT_MAX_D + 1):
                require(contact_g(d, x) >= constant * lam ** d,
                        (d, x, "exponential lower phase"))
                growth_checks += 1
    return {
        "maximum_d": RECURRENCE_AUDIT_MAX_D,
        "rational_x_values": ["1/4", "1/2", "53/100", "2/3"],
        "recurrence_checks": recurrence_checks,
        "upper_phase_checks": upper_checks,
        "exponential_growth_checks": growth_checks,
        "growth_margin_identity_checks": margin_checks,
        "growth_lambda": "lambda=x+1/2>1",
        "growth_margin": "x(1+lambda)-lambda^2=(2x-1)/4>0 for x>1/2",
        "violations": 0,
        "finite_audit_is_not_the_phase_transition_proof": True,
    }


def second_type_cubic(core_count: int, rank: int) -> int:
    m, r = core_count, rank
    require(type(m) is int and m >= 3 and type(r) is int and r >= m, (m, r))
    return (r ** 3 + (3 - 3 * m) * r ** 2 + (2 - 3 * m) * r +
            m ** 3 - 3 * m ** 2 + 2 * m)


def second_type_bound(core_count: int, rank: int) -> Fraction:
    m, r = core_count, rank
    require(type(m) is int and m >= 3 and type(r) is int and r >= m, (m, r))
    q1 = Fraction(m - 1, r - m + 1)
    q2 = Fraction(m - 2, r - m + 2)
    return Fraction(m, r) * (1 + 3 * q1 + q1 * q2)


def second_type_first_certificate_rank(core_count: int) -> int:
    m = core_count
    require(type(m) is int and m >= 3, m)
    for r in range(m, 3 * m + 1):
        if second_type_cubic(m, r) >= 0:
            require(second_type_bound(m, r) <= 1, (m, r))
            return r
    raise VerificationError((m, "no d=2 certificate rank before 3m"))


def counterexample_audit() -> dict:
    m, r = 3, 7
    require(second_type_first_certificate_rank(m) == r, (m, r))
    values = path.direct_rank_values(m, r)
    maximum = max(values[1:])
    small = {
        "core_count": m, "rank": r,
        "periodic_value": values[0], "d1_value": values[1], "d2_value": values[2],
        "maximum_nonperiodic_value": maximum,
        "maximizing_types": [d for d in range(1, 2 * m + 1) if values[d] == maximum],
        "d2_bound": fraction_data(second_type_bound(m, r)),
    }
    require(small["maximizing_types"] == [1] and values[1] > values[0] and
            values[2] < values[0] and
            second_type_bound(m, r) == Fraction(values[2], values[0]), small)

    pre_drift_rows = 0
    drift = None
    for m in range(5, DRIFT_AUDIT_MAX_M + 1):
        r = second_type_first_certificate_rank(m)
        values = path.direct_rank_values(m, r)
        maximum = max(values[1:])
        maximizers = [d for d in range(1, 2 * m + 1) if values[d] == maximum]
        bound = second_type_bound(m, r)
        require(bound == Fraction(values[2], values[0]) <= 1 and
                second_type_cubic(m, r) >= 0, (m, r, bound))
        if m < DRIFT_AUDIT_MAX_M:
            require(maximizers == [2] and maximum <= values[0], (m, r, maximizers))
            pre_drift_rows += 1
            continue
        require(maximizers == [4] and maximum > values[0] and values[2] < values[0],
                (m, r, maximizers))
        drift = {
            "core_count": m, "rank": r,
            "periodic_value": values[0], "d2_value": values[2], "d4_value": values[4],
            "maximum_nonperiodic_value": maximum, "maximizing_types": maximizers,
            "d2_bound": fraction_data(bound),
            "d2_normalized": fraction_data(Fraction(values[2], values[0])),
            "d4_normalized": fraction_data(Fraction(values[4], values[0])),
            "d2_cubic_value": second_type_cubic(m, r),
            "previous_rank_cubic_value": second_type_cubic(m, r - 1),
            "periodic_dominates_all": False,
        }
    require(pre_drift_rows == 47 and drift is not None and
            drift["d2_cubic_value"] == 288 and drift["previous_rank_cubic_value"] == -19692,
            (pre_drift_rows, drift))
    return {
        "absolute_minimal_d2_control_counterexample": small,
        "refined_d2_regime_range_before_drift": [5, 51],
        "pre_drift_rows": pre_drift_rows,
        "first_larger_drifting_type_counterexample": drift,
        "violations": 0,
        "finite_minimality_is_an_audit_not_the_asymptotic_proof": True,
    }


def critical_profile_examples() -> dict:
    require(contact_polynomial(1) == (Fraction(0), Fraction(2), Fraction(1)), "G1")
    require(contact_polynomial(2) == (Fraction(0), Fraction(1), Fraction(3), Fraction(1)), "G2")
    return {
        "equation_at_fixed_d": "G_d(x_d)=1+x_d, alpha_d=1+1/x_d",
        "all_fixed_d": "x_d>1/2 is unique, x_d->1/2, alpha_d->3, and the first per-d dominance rank R_d(m) satisfies R_d(m)/m->alpha_d; no monotonicity in d is asserted",
        "d1": {
            "G_minus_1_minus_x_coefficients": [-1, 1, 1],
            "x_expression": "(sqrt(5)-1)/2",
            "alpha_expression": "(3+sqrt(5))/2",
        },
        "d2": {
            "G_minus_1_minus_x_coefficients": [-1, 0, 3, 1],
            "y_equation_coefficients_for_y_equals_1_over_x": [-1, -3, 0, 1],
            "alpha_expression": "1+2*cos(pi/9)",
            "decimal_approximation": "2.87938524157182...",
            "scope": "fixed d=2 only; not a uniform all-d threshold",
        },
    }


def arbitrary_order_theorems() -> list[dict]:
    return [
        {
            "id": "B01-T068",
            "name": "fixed-polynomial binomial-convolution limit and growth obstruction",
            "statement": "For any fixed real polynomial G and F_{m,G}(r)=[z^m](1+z)^(r-1)G(z), if r_m/m->1+1/x with x>0, then F_{m,G}(r_m)/C(r_m,m)->G(x)/(1+x). The t=0 ratio is (r-m)/r and the t>=1 ratios are exact falling products. Thus, for a nonnegative family whose fixed profiles remain available as m grows, any G(x)>1+x forces eventual periodic-dominance failure along that rank sequence.",
        },
        {
            "id": "B01-T069",
            "name": "contact generating recurrence phase transition and fixed-profile critical ratios",
            "statement": "For G_0=1+x, G_1=2x+x^2, G_d=x(G_{d-1}+G_{d-2}), every 0<x<=1/2 gives G_d(x)<=1+x for all d, with strict inequality for d>=1. If x>1/2, lambda=x+1/2>1 and x(1+lambda)>lambda^2 give a positive constant c with G_d(x)>=c lambda^d, so the sequence is unbounded. Hence each fixed d>=1 has a unique x_d>1/2 solving G_d(x_d)=1+x_d; x_d->1/2 and alpha_d=1+1/x_d->3. If R_d(m) is the first rank dominating only type d, then R_d(m)/m->alpha_d. In particular alpha_1=(3+sqrt(5))/2 and alpha_2=1+2cos(pi/9), the latter being fixed-type only.",
        },
        {
            "id": "B01-T070",
            "name": "sharp uniform asymptotic rank and drifting-type counterexamples",
            "statement": "Let R*(m) be the first rank at which the periodic contact value dominates every nonperiodic type. For every 1<alpha<3, put x=1/(alpha-1)>1/2 and choose fixed d with G_d(x)>1+x; the fixed-profile limit then gives R*(m)>floor(alpha*m) eventually. The Round 014 bound R*(m)<=3m-3 for m>=11 gives the reverse estimate, so R*(m)/m->3. At m=52,r=148, d=2 has normalized value 175825/175861<1 but d=4 has 5837494/5803413>1; m=3,r=7,d=1 is the absolute smallest d=2-control counterexample. Exact finite-m first ranks remain unclassified.",
        },
    ]


def build_analysis() -> dict:
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "binomial-convolution limits and the sharp contact uniform asymptotic",
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "fixed_profile_limit_proved": True,
            "contact_generating_phase_transition_proved": True,
            "contact_uniform_asymptotic_threshold_sharp": True,
            "fixed_d2_constant_is_uniform": False,
            "second_independent_model_classified": False,
            "pointwise_optimal_periodic_threshold_classified": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "fixed_profile": "F_{m,G}(r)=[z^m](1+z)^(r-1)G(z)",
            "rank_scaling": "r_m/m->1+1/x, x>0",
            "fixed_profile_limit": "F/C(r,m)->G(x)/(1+x)",
            "contact_recurrence": "G_0=1+x, G_1=2x+x^2, G_d=x(G_{d-1}+G_{d-2})",
            "fixed_type_first_rank": "R_d(m)=min{r>=m:C(r,m)>=F_{m,d}(r)} for fixed d<=2m; R_d(m)/m->alpha_d",
            "uniform_first_rank": "R*(m)=min{r>=m:C(r,m)>=F_{m,d}(r) for every 1<=d<=2m}",
            "sharp_asymptotic": "R*(m)/m->3",
        },
        "targeted_audit": general_audit(),
        "contact_phase_transition": contact_phase_audit(),
        "fixed_profile_critical_examples": critical_profile_examples(),
        "counterexamples": counterexample_audit(),
        "scope_boundary": "This round proves a general fixed-profile limit, the contact recurrence phase transition, and the sharp linear asymptotic of the actual uniform first dominance rank. It does not give an exact finite-m formula for R*(m), a second independent model, unrestricted gap-(3m) fibers, arbitrary-gap multiplicities, a natural area partner, or the original problem. The d=2 algebraic constant is not an all-d uniform law.",
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), (str(path), "noncanonical bytes"))
    require(raw == canonical_bytes(build_analysis()), (str(path), "content mismatch"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {DEFAULT_WITNESS}", file=sys.stderr)
        return
    result = build_analysis()
    if args.write:
        write_new(result)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
