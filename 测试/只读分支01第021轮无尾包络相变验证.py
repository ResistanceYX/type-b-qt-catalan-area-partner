#!/usr/bin/env python3
"""Independent standard-library semantic replay for Branch 01 Round 021."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

BETAS = (Fraction(1, 3), Fraction(1, 2), Fraction(1),
         Fraction(2), Fraction(4), Fraction(17, 4))


def require(condition, message) -> None:
    if not condition:
        raise RuntimeError(message)


def integer_ceiling(value: Fraction) -> int:
    quotient, remainder = divmod(value.numerator, value.denominator)
    return quotient + (remainder != 0)


def offset(beta: Fraction, d: int) -> Fraction:
    require(beta > 0 and type(d) is int and d >= 1, (beta, d))
    return Fraction(-(d + 1) - (d - 1) * beta, 2)


def rank_one_threshold(beta: Fraction, m: int) -> int:
    require(beta > 0 and type(m) is int and m >= 1, (beta, m))
    return max(m, integer_ceiling((1 + beta) * m - 1))


def prefactor(e: int, d: int) -> Fraction:
    require(type(e) is int and e >= 1 and type(d) is int and d >= 1, (e, d))
    if d < e:
        return Fraction(1, 2)
    if d == 1:
        return Fraction(1)
    if d == e:
        return Fraction(1)
    return Fraction(d, d + 1)


def dominates(beta: Fraction, q: Fraction, m: int, d: int, r: int) -> bool:
    require(beta > 0 and 0 < q <= 1 and m >= 1 and 1 <= d <= m and r >= m,
            (beta, q, m, d, r))
    a = beta ** d * q
    return a.numerator * math.comb(r, m - d) <= a.denominator * math.comb(r, m)


def model_dominates(beta: Fraction, e: int, m: int, d: int, r: int) -> bool:
    return dominates(beta, prefactor(e, d), m, d, r)


def critical_dominates(m: int, d: int, r: int) -> bool:
    return dominates(Fraction(1), Fraction(d, d + 1), m, d, r)


def contracted_q(d: int) -> Fraction:
    return Fraction(1) if d == 1 else Fraction(1, (d + 1) ** 2)


def contracted_dominates(m: int, d: int, r: int) -> bool:
    return dominates(Fraction(1, 2), contracted_q(d), m, d, r)


def uniform(beta: Fraction, e: int, m: int, r: int) -> bool:
    return all(model_dominates(beta, e, m, d, r) for d in range(1, m + 1))


def direct_first_rank(beta: Fraction, e: int, m: int, only_e: bool = False) -> int:
    """Increasing scan, independent of the main formula-side certificates."""
    require(beta > 0 and e >= 1 and m >= e, (beta, e, m))
    upper = integer_ceiling((1 + beta) * m)
    types = (e,) if only_e else tuple(range(1, m + 1))
    require(all(model_dominates(beta, e, m, d, upper) for d in types),
            (beta, e, m, upper, "search upper"))
    for r in range(m, upper + 1):
        if all(model_dominates(beta, e, m, d, r) for d in types):
            return r
    raise AssertionError((beta, e, m, "no first rank"))


def direct_pure_rank(beta: Fraction, m: int) -> int:
    upper = rank_one_threshold(beta, m)
    require(all(dominates(beta, Fraction(1), m, d, upper)
                for d in range(1, m + 1)), (beta, m, upper, "upper"))
    for r in range(m, upper + 1):
        if all(dominates(beta, Fraction(1), m, d, r) for d in range(1, m + 1)):
            return r
    raise AssertionError((beta, m, "no pure-geometric rank"))


def direct_contracted_rank(m: int) -> int:
    upper = rank_one_threshold(Fraction(1, 2), m)
    require(all(contracted_dominates(m, d, upper) for d in range(1, m + 1)),
            (m, upper, "contracted upper"))
    for r in range(m, upper + 1):
        if all(contracted_dominates(m, d, r) for d in range(1, m + 1)):
            return r
    raise AssertionError((m, "no contracted rank"))


def audit() -> dict:
    differences = 0
    for beta in (Fraction(1, 3), Fraction(1), Fraction(2), Fraction(4)):
        previous = offset(beta, 1)
        for d in range(1, 13):
            current = offset(beta, d + 1)
            require(current - previous == Fraction(-(1 + beta), 2),
                    (beta, d, "difference"))
            previous = current
            differences += 1

    normalizations = 0
    for d in range(1, 65):
        q = Fraction(d, d + 1)
        require(0 < q < 1, (d, "critical"))
        expected = Fraction(1, 2) if d == 1 else Fraction(1) if d == 2 else q
        require(prefactor(2, d) == expected, (d, "delayed"))
        if d == 1:
            require(prefactor(1, d) == 1, (d, "first saturation"))
        normalizations += 2

    pure_rows = []
    pure_checks = 0
    for beta in BETAS:
        for m in range(1, 41):
            found = direct_pure_rank(beta, m)
            expected = rank_one_threshold(beta, m)
            require(found == expected, (beta, m, found, expected))
            require(found == m or not dominates(beta, Fraction(1), m, 1, found - 1),
                    (beta, m, found, "minimal"))
            if m in (1, 2, 3, 16, 40):
                pure_rows.append({"beta": str(beta), "core_count": m,
                                  "first_uniform_rank": found})
            pure_checks += 1

    saturated_checks = 0
    for m in range(1, 65):
        found = direct_first_rank(Fraction(2), 1, m)
        require(found == 3 * m - 1, (m, found, "saturated tail"))
        require(found == m or not model_dominates(Fraction(2), 1, m, 1, found - 1),
                (m, found, "minimal"))
        saturated_checks += 1

    rounding_checks = 0
    rounding_differences = set()
    for m in range(1, 41):
        found = direct_contracted_rank(m)
        expected = rank_one_threshold(Fraction(1, 2), m)
        require(found == expected, (m, found, expected, "rounding counterexample"))
        real_threshold = Fraction(3 * m, 2) - 1
        difference = found - real_threshold
        require(difference == Fraction(m % 2, 2), (m, difference))
        rounding_differences.add(str(difference))
        rounding_checks += 1

    delayed_rows = []
    delayed_checks = 0
    for m in range(2, 65):
        found = direct_first_rank(Fraction(1), 2, m)
        require(found == 2 * m - 2, (m, found, "delayed"))
        require(m == 2 or not model_dominates(Fraction(1), 2, m, 2, found - 1),
                (m, found, "minimal"))
        if m in (2, 3, 4, 16, 64):
            delayed_rows.append({"core_count": m, "first_uniform_rank": found})
        delayed_checks += 1

    reduction_rows = []
    reduction_checks = 0
    for beta in (Fraction(1, 2), Fraction(1), Fraction(2)):
        for e in (2, 3, 5):
            for m in (20, 24, 32, 40):
                single = direct_first_rank(beta, e, m, only_e=True)
                full = direct_first_rank(beta, e, m)
                require(full == single, (beta, e, m, full, single, "reduction"))
                recurrence = beta * Fraction(m - e, single - m + e + 1)
                require(recurrence < 1, (beta, e, m, recurrence))
                for d in range(e, m + 1):
                    pure = beta ** d
                    require(pure.numerator * math.comb(single, m - d) <=
                            pure.denominator * math.comb(single, m),
                            (beta, e, m, d, "pure suffix"))
                if m == 40:
                    reduction_rows.append({"beta": str(beta), "earliest_attainer": e,
                                           "core_count": m, "R_e": single,
                                           "R_star": full})
                reduction_checks += 1

    single = direct_first_rank(Fraction(1), 3, 3, only_e=True)
    full = direct_first_rank(Fraction(1), 3, 3)
    require((single, full) == (3, 4), (single, full, "finite-prefix counterexample"))

    scenarios = 0
    dominating_scenarios = 0
    for s in (2, 5):
        for m in (32, 64, 128, 256, 512, 1024, 2048):
            r = 2 * m - s
            require(all(critical_dominates(m, d, r) for d in range(1, m + 1)),
                    (s, m, r, "critical"))
            scenarios += 1
            dominating_scenarios += 1
    failure_profile = []
    for m, expected in ((32, 19), (64, 18), (128, 17), (256, 16),
                        (512, 13), (1024, 7), (2048, 0)):
        r = 2 * m - 20
        failures = sum(not critical_dominates(m, d, r) for d in range(1, m + 1))
        require(failures == expected, (m, failures, expected, "s=20"))
        failure_profile.append({"core_count": m, "failed_types": failures})
        scenarios += 1
        dominating_scenarios += failures == 0

    return {
        "offset_difference_checks": differences,
        "normalization_checks": normalizations,
        "pure_geometric_exact_rank_checks": pure_checks,
        "saturated_tail_exact_rank_checks": saturated_checks,
        "integer_rounding_counterexample_checks": rounding_checks,
        "integer_rounding_differences": sorted(rounding_differences),
        "delayed_attainment_exact_rank_checks": delayed_checks,
        "earliest_attainer_reduction_checks": reduction_checks,
        "pure_geometric_rank_replays": pure_rows,
        "delayed_attainment_rank_replays": delayed_rows,
        "earliest_attainer_reduction_replays": reduction_rows,
        "finite_prefix_counterexample": {"beta": "1", "earliest_attainer": 3,
                                          "core_count": 3, "R_e": single,
                                          "R_star": full},
        "critical_fixed_offset_scenarios": scenarios,
        "critical_dominating_scenarios": dominating_scenarios,
        "critical_s20_failure_profile": failure_profile,
        "finite_audits_are_not_the_general_proof": True,
        "finite_failures_are_not_asymptotic_counterexamples": True,
        "violations": 0,
    }


def verify_witness(path: Path, replay: dict) -> None:
    saved = json.loads(path.read_bytes())
    require(saved["metadata"]["round"] == 21, "round")
    require(saved["metadata"]["previous_round_commit"] ==
            "9230fd5d7bf08b7677d9269b5f050ea883d4af1e", "parent")
    require([row["id"] for row in saved["arbitrary_order_theorems"]] ==
            ["B01-T086", "B01-T087", "B01-T088"], "theorem ids")
    require(saved["tail_free_attainment_audit"] == replay, "mathematical audit")
    require(saved["metadata"]["tail_free_attainment_phase_transition_proved"] is True,
            "tail-free phase law")
    require(saved["metadata"]["earliest_attainer_exact_reduction_proved"] is True,
            "exact reduction")
    require(saved["metadata"]["infinite_attainment_set_classified"] is True,
            "infinite attainment")
    require(saved["metadata"]["real_threshold_integer_rounding_correction_proved"] is True,
            "integer rounding correction")
    require(saved["metadata"]["literal_integer_offset_o1_for_every_beta"] is False,
            "literal integer-o(1) boundary")
    require(saved["metadata"]["unattained_uniform_recoil_rate_classified"] is False,
            "uniform-rate boundary")
    print(f"verified {path}", file=sys.stderr)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    replay = audit()
    if args.verify:
        path = (Path(__file__).resolve().parents[1] / "见证" / "运输"
                / "branch01-tail-free-attainment-exact.json")
        verify_witness(path, replay)
        return
    print("independent audit passed: 240 pure geometric, 64 saturated-tail, "
          "63 delayed exact ranks, 36 reductions, 40 rounding counterexamples, "
          "21 critical scenarios, 0 violations")


if __name__ == "__main__":
    main()
