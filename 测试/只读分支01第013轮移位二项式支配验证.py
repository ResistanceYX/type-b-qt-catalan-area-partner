#!/usr/bin/env python3
"""Independent stdlib verifier for Branch 01 Round 013.

No project module is imported.  A normal run reads no repository file and prints
only a compact audit summary.  --verify explicitly reads the formal witness and
checks its mathematical fields without reconstructing its presentation JSON.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证" / "运输" / "branch01-shifted-binomial-dominance.json"
RATIO_AUDIT_MAX_M = 7
CONTACT_AUDIT_MAX_M = 8


def require(condition, message):
    if not condition:
        raise ValueError(message)


def comb(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def ratio(m: int, s: int, r: int) -> Fraction:
    value = Fraction(m, r)
    for j in range(s + 1, m):
        value *= Fraction(j, r - j)
    return value


def direct_ratio(m: int, s: int, r: int) -> Fraction:
    return Fraction(comb(r - 1, s), comb(r, m))


def value(m: int, coefficients, r: int) -> Fraction:
    require(len(coefficients) == m and all(x >= 0 for x in coefficients), coefficients)
    return sum((Fraction(a) * comb(r - 1, s) for s, a in enumerate(coefficients)),
               Fraction(0))


def mass(m: int, coefficients) -> Fraction:
    require(len(coefficients) == m and all(x >= 0 for x in coefficients), coefficients)
    return sum((Fraction(a) * Fraction(2 ** s, 2 ** (m - 1))
                for s, a in enumerate(coefficients)), Fraction(0))


def threshold(m: int, coefficients) -> int:
    return max(m, 3 * m - 3, math.ceil(m * mass(m, coefficients)))


def families(m: int):
    top = tuple(Fraction(int(s == m - 1)) for s in range(m))
    constant = (Fraction(2 ** (m - 1)),) + (Fraction(0),) * (m - 1)
    mixed = tuple(Fraction(s + 1, 2) for s in range(m))
    return top, constant, mixed


def path_coefficient(d: int, t: int) -> int:
    return comb(t + 1, 2 * t - d)


def direct_path_value(m: int, r: int, d: int) -> int:
    if d == 0:
        return comb(r, m)
    return sum(path_coefficient(d, t) * comb(r - 1, m - t)
               for t in range(1, d + 2))


def full_half_g(d: int) -> Fraction:
    return sum((path_coefficient(d, t) * Fraction(1, 2 ** t)
                for t in range(d + 2)), Fraction(0))


def contact_coefficients(m: int, d: int):
    return tuple(Fraction(path_coefficient(d, m - s)) for s in range(m))


def truncated_mass(m: int, d: int) -> Fraction:
    return sum((path_coefficient(d, t) * Fraction(1, 2 ** (t - 1))
                for t in range(1, m + 1)), Fraction(0))


def contact_threshold(m: int) -> int:
    return max(m, 3 * m - 3, math.ceil(Fraction(11 * m, 4)))


def truncated_threshold(m: int) -> int:
    if m <= 2:
        return (2, 5)[m - 1]
    return contact_threshold(m)


def independent_audit() -> dict:
    ratio_checks = monotonicity_checks = half_bound_checks = threshold_checks = 0
    for m in range(1, RATIO_AUDIT_MAX_M + 1):
        for r in range(m, 3 * m + 2):
            for s in range(m):
                require(ratio(m, s, r) == direct_ratio(m, s, r), (m, s, r))
                ratio_checks += 1
                if r < 3 * m + 1:
                    require(ratio(m, s, r + 1) < ratio(m, s, r), (m, s, r))
                    monotonicity_checks += 1
        for coefficients in families(m):
            h = mass(m, coefficients)
            u = threshold(m, coefficients)
            for r in range(max(m, 3 * m - 3), 3 * m + 2):
                require(value(m, coefficients, r) / comb(r, m) <= Fraction(m, r) * h,
                        (m, r, coefficients))
                half_bound_checks += 1
            require(value(m, coefficients, u) <= comb(u, m), (m, u))
            require(value(m, coefficients, u + 1) < comb(u + 1, m), (m, u + 1))
            threshold_checks += 2

    half_identities = value_checks = dominance_checks = law_checks = 0
    for m in range(1, CONTACT_AUDIT_MAX_M + 1):
        u = truncated_threshold(m)
        for d in range(1, 2 * m + 1):
            coefficients = contact_coefficients(m, d)
            require(mass(m, coefficients) == truncated_mass(m, d), (m, d))
            require(mass(m, coefficients) <= 2 * full_half_g(d) <= Fraction(11, 4),
                    (m, d, "truncated contact mass"))
            if m >= 3 and d == 2:
                require(mass(m, coefficients) == Fraction(11, 4), (m, d, "d=2 saturation"))
            half_identities += 1
            for r in sorted({m, u}):
                require(value(m, coefficients, r) == direct_path_value(m, r, d),
                        (m, r, d))
                value_checks += 1
            for r, strict in ((u, False), (u + 1, True)):
                f = direct_path_value(m, r, d)
                b = comb(r, m)
                require(f < b if strict else f <= b, (m, r, d))
                dominance_checks += 1
        refined = max(threshold(m, contact_coefficients(m, d)) for d in range(1, 2 * m + 1))
        require(refined == u, (m, refined, u))
        law_checks += 1

    require(mass(3, (0, 0, 1)) == 1 and threshold(3, (0, 0, 1)) == 6, "top example")
    require(value(3, (0, 0, 1), 3) == comb(3, 3), "initial equality")
    require(value(3, (0, 0, 1), 4) == 3 and comb(4, 3) == 4, "strict next rank")
    require(mass(2, (2, 0)) == 1 and threshold(2, (2, 0)) == 3, "constant example")
    require(value(2, (2, 0), 2) == 2 > comb(2, 2), "constant boundary failure")
    require(value(2, (2, 0), 3) == 2 < comb(3, 2), "constant boundary success")
    require(truncated_mass(1, 1) == 2 and 2 * full_half_g(1) == Fraction(5, 2),
            "minimal truncation counterexample")
    for offset, m in ((1, 4), (2, 8), (3, 12)):
        require(contact_threshold(m) == 3 * m - offset, (offset, m))
    base_values = [direct_path_value(11, 30, d) for d in range(23)]
    require(base_values[0] == 54627300, "m11 periodic base")
    require(max(base_values[1:]) == 54367170, "m11 nonperiodic base")
    require(contact_threshold(11) == 31 and truncated_threshold(11) == 31,
            "m11 uniform and truncated certificates")
    require([truncated_threshold(m) for m in range(1, 9)] == [2, 5, 9, 11, 14, 17, 20, 22],
            "truncated certificate law")

    return {
        "exact_ratio_checks": ratio_checks,
        "strict_ratio_monotonicity_checks": monotonicity_checks,
        "half_mass_bound_checks": half_bound_checks,
        "threshold_and_strict_tail_checks": threshold_checks,
        "truncated_half_mass_identities": half_identities,
        "shifted_path_value_checks": value_checks,
        "truncated_threshold_dominance_checks": dominance_checks,
        "truncated_certificate_law_checks": law_checks,
        "m11_periodic": base_values[0],
        "m11_nonperiodic": max(base_values[1:]),
        "violations": 0,
    }


def verify_witness() -> None:
    raw = WITNESS.read_bytes()
    result = json.loads(raw)
    canonical = (json.dumps(result, ensure_ascii=False, sort_keys=True,
                            separators=(",", ":")) + "\n").encode("utf-8")
    require(raw == canonical, "noncanonical witness")
    metadata = result["metadata"]
    require((metadata["branch"], metadata["round"]) == ("01", 13), "metadata round")
    require(metadata["previous_round_commit"] ==
            "e4c00d902c5651212f530995779ff1d8e06190a5", "baseline")
    for key in ("target_file_read", "saved_target_compared", "solver_used",
                "old_formal_witnesses_modified", "root_readme_modified",
                "main_registry_modified", "full_repository_tests_run",
                "cloud_operations_performed", "next_round_started",
                "second_independent_model_classified",
                "pointwise_optimal_periodic_threshold_classified",
                "original_problem_solved"):
        require(metadata[key] is False, key)
    require([row["id"] for row in result["arbitrary_order_theorems"]] ==
            ["B01-T062", "B01-T063", "B01-T064"], "theorem ids")
    examples = {row["name"]: row for row in result["named_examples"]}
    top = examples["top_binomial_is_not_a_pointwise_optimal_uniform_threshold"]
    require(top["uniform_certificate_rank"] == 6 and top["first_dominance_rank"] == 3,
            "top witness")
    require(top["at_first_rank"]["normalized_ratio"] == [1, 1] and
            top["at_next_rank"]["normalized_ratio"] == [3, 4], "top ratios")
    constant = examples["constant_two_marks_the_half_factor_boundary"]
    require(constant["uniform_certificate_rank"] == 3 and
            not constant["before_certificate"]["periodic_dominates"] and
            constant["at_certificate"]["periodic_strictly_dominates"], "constant witness")
    rational = examples["nonnegative_rational_coefficients"]
    require(rational["half_mass"] == [21, 8] and rational["uniform_certificate_rank"] == 8,
            "rational witness")

    audit = independent_audit()
    targeted = result["targeted_audit"]
    for key in ("exact_ratio_checks", "strict_ratio_monotonicity_checks",
                "half_mass_bound_checks", "threshold_and_strict_tail_checks", "violations"):
        require(targeted[key] == audit[key], ("targeted", key))
    contact = result["contact_path_replay"]
    for key in ("truncated_half_mass_identities", "shifted_path_value_checks",
                "truncated_threshold_dominance_checks", "truncated_certificate_law_checks",
                "violations"):
        require(contact[key] == audit[key], ("contact", key))
    require(contact["truncated_certificate_ranks"] == [2, 5, 9, 11, 14, 17, 20, 22],
            "truncated ranks witness")
    require([(row["offset"], row["first_uniform_core_count"], row["rank"])
             for row in contact["analytic_offset_rows"]] ==
            [(1, 4, 11), (2, 8, 22), (3, 12, 33)], "offset rows")
    base = contact["exact_m11_base"]
    require((base["periodic_value"], base["maximum_nonperiodic_value"],
             base["uniform_half_mass_certificate_rank"],
             base["truncated_half_mass_certificate_rank"]) ==
            (audit["m11_periodic"], audit["m11_nonperiodic"], 31, 31), "m11 witness")
    truncation = contact["minimal_truncation_counterexample"]
    require(truncation["truncated_half_mass"] == [2, 1] and
            truncation["two_full_G_at_half"] == [5, 2], "truncation witness")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    if args.verify:
        verify_witness()
        print(f"verified {WITNESS}", file=sys.stderr)
        return
    result = independent_audit()
    print("independent audit passed: "
          f"{result['exact_ratio_checks']} ratios, "
          f"{result['truncated_half_mass_identities']} contact half masses, "
          f"{result['violations']} violations")


if __name__ == "__main__":
    main()
