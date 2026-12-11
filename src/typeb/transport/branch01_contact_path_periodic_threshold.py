#!/usr/bin/env python3
"""Branch 01, Round 010: normalized path comparison and periodic thresholds.

The closed path coefficients and a normalized binomial ratio prove that
periodic dominance is upward closed. A half-evaluation bound gives arbitrary-m
thresholds; exact base identities extend the uniform offset laws. Finite scans
are audits only. No saved target or solver is used by the constructor.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys

from . import branch01_contact_path_cover_rank_law as path

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "branch01-contact-path-periodic-threshold.json"
VerificationError = path.VerificationError
require = path.require
canonical_bytes = path.canonical_bytes
safe_binomial = path.safe_binomial

BRANCH = "01"
ROUND = 10
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = path.PUBLIC_BASE_COMMIT
PREVIOUS_ROUND_COMMIT = "eea903e987fa11477ab23ef411a85f2045f5059d"
COEFFICIENT_AUDIT_MAX_D = 60
HALF_AUDIT_MAX_D = 80
NORMALIZED_AUDIT_MAX_M = 12
ANALYTIC_AUDIT_MAX_M = 60
FIRST_PERIODIC_AUDIT_MAX_M = 40
THRESHOLD_AUDIT_MAX_M = 60
REDUCED_LAW_AUDIT_MAX_M = 20
BASE_SPECS = (
    (1, 1), (1, 2), (1, 3),
    (2, 4), (2, 5), (2, 6), (2, 7),
    (3, 11),
)
COUNTEREXAMPLE_SPECS = (
    (2, 3, 1, True),
    (3, 9, 2, False),
    (3, 10, 2, False),
)


def fraction_data(value: Fraction) -> list[int]:
    require(type(value) is Fraction, value)
    return [value.numerator, value.denominator]


def path_coefficient(d: int, t: int) -> int:
    """The closed coefficient [x^t]G_d, with zero outside its support."""
    require(type(d) is int and d >= 0 and type(t) is int and t >= 0, (d, t))
    return math.comb(t + 1, 2 * t - d) if 0 <= 2 * t - d <= t + 1 else 0


def closed_form_g_polynomial(d: int) -> tuple[int, ...]:
    require(type(d) is int and d >= 0, d)
    return tuple(path_coefficient(d, t) for t in range(d + 2))


def direct_path_value(core_count: int, rank: int, d: int) -> int:
    """Evaluate the Round 009 formula through the closed path coefficients."""
    path.contact.validate_core_count(core_count)
    require(type(rank) is int and rank >= 1 and
            type(d) is int and 0 <= d <= 2 * core_count,
            (core_count, rank, d))
    if d == 0:
        return safe_binomial(rank, core_count)
    return sum(path_coefficient(d, t) * safe_binomial(rank - 1, core_count - t)
               for t in range(1, min(d + 1, core_count) + 1))


def direct_rank_values(core_count: int, rank: int) -> list[int]:
    require(type(rank) is int and rank >= 1, (core_count, rank))
    return [direct_path_value(core_count, rank, d)
            for d in range(2 * core_count + 1)]


def direct_rank_maximizers(core_count: int, rank: int) -> tuple[int, ...]:
    values = direct_rank_values(core_count, rank)
    maximum = max(values)
    return tuple(d for d, value in enumerate(values) if value == maximum)


def normalized_ratio(core_count: int, rank: int, t: int) -> Fraction:
    """C(r-1,m-t)/C(r-1,m-1) as a falling-factorial product."""
    m = core_count
    require(type(m) is int and m >= 1 and type(rank) is int and rank >= m and
            type(t) is int and 1 <= t <= m, (m, rank, t))
    value = Fraction(1)
    for ell in range(1, t):
        value *= Fraction(m - ell, rank - m + ell)
    return value


def normalized_path_value(core_count: int, rank: int, d: int) -> Fraction:
    """F_{m,d}(r)/C(r-1,m-1), including the periodic value r/m at d=0."""
    m = core_count
    path.contact.validate_core_count(m)
    require(type(rank) is int and rank >= m and type(d) is int and 0 <= d <= 2 * m,
            (m, rank, d))
    if d == 0:
        return Fraction(rank, m)
    return sum((path_coefficient(d, t) * normalized_ratio(m, rank, t)
                for t in range(1, min(d + 1, m) + 1)), Fraction(0))


def half_g_value(d: int) -> Fraction:
    require(type(d) is int and d >= 0, d)
    return sum((path_coefficient(d, t) * Fraction(1, 2 ** t)
                for t in range(d + 2)), Fraction(0))


def dominance_row(core_count: int, rank: int) -> dict:
    m = core_count
    path.contact.validate_core_count(m)
    require(type(rank) is int and rank >= m, (m, rank))
    values = direct_rank_values(m, rank)
    require(values == [path.path_cover_value(m, rank, d) for d in range(2 * m + 1)],
            (m, rank, "closed coefficient evaluation mismatch"))
    periodic = values[0]
    nonperiodic = max(values[1:])
    maximizers = [d for d in range(1, 2 * m + 1) if values[d] == nonperiodic]
    denominator = math.comb(rank - 1, m - 1)
    return {
        "core_count": m, "rank": rank,
        "periodic_value": periodic,
        "maximum_nonperiodic_value": nonperiodic,
        "nonperiodic_maximizing_d": maximizers,
        "periodic_dominates": periodic >= nonperiodic,
        "periodic_strictly_dominates": periodic > nonperiodic,
        "periodic_normalized": fraction_data(Fraction(rank, m)),
        "maximum_nonperiodic_normalized": fraction_data(Fraction(nonperiodic, denominator)),
        "all_closed_form_values_match_round009": True,
    }


def coefficient_audit() -> dict:
    checks = 0
    brute_checks = 0
    for d in range(COEFFICIENT_AUDIT_MAX_D + 1):
        closed = closed_form_g_polynomial(d)
        require(closed == path.g_polynomial(d), (d, closed, path.g_polynomial(d)))
        checks += len(closed)
        if 1 <= d <= 9:
            require(closed == path.brute_path_cover_polynomial(d), (d, "brute cover"))
            brute_checks += 1 << (d + 1)
    return {
        "maximum_d": COEFFICIENT_AUDIT_MAX_D,
        "closed_coefficients_checked": checks,
        "brute_cover_d_maximum": 9,
        "brute_cover_subsets_checked": brute_checks,
        "closed_formula": "N_{d,t}=C(t+1,2t-d)",
        "violations": 0,
        "finite_audit_not_the_pascal_induction_proof": True,
    }


def half_evaluation_audit() -> dict:
    maximum = Fraction(0)
    maximum_d = []
    recurrence_checks = 0
    for d in range(1, HALF_AUDIT_MAX_D + 1):
        value = half_g_value(d)
        require(value <= Fraction(11, 8), (d, value))
        if d >= 2:
            require(value == (half_g_value(d - 1) + half_g_value(d - 2)) / 2,
                    (d, value, "half recurrence"))
            recurrence_checks += 1
        if value > maximum:
            maximum = value
            maximum_d = [d]
        elif value == maximum:
            maximum_d.append(d)
    require(maximum == Fraction(11, 8) and maximum_d == [2], (maximum, maximum_d))
    return {
        "maximum_d": HALF_AUDIT_MAX_D,
        "G_1_at_half": fraction_data(half_g_value(1)),
        "G_2_at_half": fraction_data(half_g_value(2)),
        "maximum_G_at_half": fraction_data(maximum),
        "maximizing_d": maximum_d,
        "two_G_uniform_bound": [11, 4],
        "recurrence_checks": recurrence_checks,
        "violations": 0,
        "induction_statement": "a_1=5/4, a_2=11/8, a_d=(a_{d-1}+a_{d-2})/2 implies a_d<=11/8",
    }


def normalized_comparison_audit() -> dict:
    value_checks = ratio_checks = monotonicity_checks = 0
    for m in range(1, NORMALIZED_AUDIT_MAX_M + 1):
        for rank in range(m, 3 * m + 1):
            denominator = math.comb(rank - 1, m - 1)
            for d in range(2 * m + 1):
                normalized = normalized_path_value(m, rank, d)
                require(normalized * denominator == direct_path_value(m, rank, d),
                        (m, rank, d, normalized))
                value_checks += 1
                if d and rank < 3 * m:
                    require(normalized_path_value(m, rank + 1, d) <= normalized,
                            (m, rank, d, "normalized monotonicity"))
                    monotonicity_checks += 1
            for t in range(1, m + 1):
                direct = Fraction(math.comb(rank - 1, m - t), denominator)
                require(normalized_ratio(m, rank, t) == direct, (m, rank, t))
                ratio_checks += 1
    return {
        "maximum_core_count": NORMALIZED_AUDIT_MAX_M,
        "normalized_value_checks": value_checks,
        "falling_factorial_ratio_checks": ratio_checks,
        "nonperiodic_monotonicity_checks": monotonicity_checks,
        "violations": 0,
        "finite_audit_not_the_arbitrary_m_product_proof": True,
    }


def analytic_certificate(core_count: int, offset: int) -> dict:
    """The arbitrary-m half-evaluation certificate at r=3m-offset."""
    m = core_count
    require(type(m) is int and type(offset) is int and 1 <= offset <= 3 and m >= 4 * offset,
            (m, offset))
    rank = 3 * m - offset
    for ell in range(1, m + 1):
        require(2 * (m - ell) <= 2 * m - offset + ell,
                (m, offset, ell, "half-factor inequality"))
    maximum = Fraction(0)
    maximizers = []
    for d in range(1, 2 * m + 1):
        value = normalized_path_value(m, rank, d)
        require(value <= Fraction(11, 4), (m, offset, d, value))
        if value > maximum:
            maximum = value
            maximizers = [d]
        elif value == maximum:
            maximizers.append(d)
    require(maximum <= Fraction(11, 4) <= Fraction(rank, m),
            (m, offset, maximum, Fraction(rank, m)))
    row = dominance_row(m, rank)
    require(row["periodic_dominates"], (m, offset, row))
    return {
        "core_count": m, "offset": offset, "rank": rank,
        "proof_kind": "arbitrary_m_half_evaluation",
        "factor_inequality": "2(m-ell)<=2m-offset+ell for 1<=ell<=m",
        "nonperiodic_normalized_upper_bound": [11, 4],
        "periodic_normalized": [rank, m],
        "actual_maximum_nonperiodic_normalized": fraction_data(maximum),
        "actual_nonperiodic_maximizing_d": maximizers,
        "periodic_value": row["periodic_value"],
        "maximum_nonperiodic_value": row["maximum_nonperiodic_value"],
        "periodic_dominates": True,
    }


def analytic_audit() -> dict:
    rows = []
    path_checks = 0
    for offset in range(1, 4):
        for m in range(4 * offset, ANALYTIC_AUDIT_MAX_M + 1):
            rows.append(analytic_certificate(m, offset))
            path_checks += 2 * m
    return {
        "maximum_core_count": ANALYTIC_AUDIT_MAX_M,
        "offsets": [1, 2, 3],
        "certificates": rows,
        "certificate_count": len(rows),
        "nonperiodic_path_checks": path_checks,
        "violations": 0,
        "these_finite_rows_replay_but_do_not_replace_the_arbitrary_m_inequalities": True,
    }


def exact_base_rows() -> list[dict]:
    rows = []
    for offset, m in BASE_SPECS:
        rank = 3 * m - offset
        row = dominance_row(m, rank)
        require(row["periodic_dominates"], (offset, m, row))
        row.update({"offset": offset, "proof_kind": "exact_base_identity"})
        rows.append(row)
    require(not rows[0]["periodic_strictly_dominates"], "m=1 threshold is a tie")
    require(all(row["periodic_strictly_dominates"] for row in rows[1:]), rows)
    return rows


def proved_periodic_threshold(core_count: int) -> int:
    """The strongest of the three uniform thresholds proved in this round."""
    m = core_count
    path.contact.validate_core_count(m)
    offset = 3 if m >= 11 else 2 if m >= 4 else 1
    return 3 * m - offset


def threshold_proof_kind(core_count: int) -> str:
    m = core_count
    offset = 3 * m - proved_periodic_threshold(m)
    return "arbitrary_m_half_evaluation" if m >= 4 * offset else "exact_base_identity"


def threshold_certificate(core_count: int) -> dict:
    m = core_count
    rank = proved_periodic_threshold(m)
    offset = 3 * m - rank
    if m >= 4 * offset:
        return analytic_certificate(m, offset)
    require((offset, m) in BASE_SPECS, (m, offset, "missing exact base"))
    row = dominance_row(m, rank)
    require(row["periodic_dominates"], (m, offset, row))
    row.update({"offset": offset, "proof_kind": "exact_base_identity"})
    return row


def threshold_audit() -> dict:
    rows = [threshold_certificate(m) for m in range(1, THRESHOLD_AUDIT_MAX_M + 1)]
    later_rows = []
    for m in range(1, THRESHOLD_AUDIT_MAX_M + 1):
        rank = proved_periodic_threshold(m)
        later = dominance_row(m, rank + 1)
        require(later["periodic_strictly_dominates"], (m, rank + 1, later))
        later_rows.append(later)
    return {
        "maximum_core_count": THRESHOLD_AUDIT_MAX_M,
        "threshold_rows": rows,
        "one_rank_later_strict_count": len(later_rows),
        "violations": 0,
        "upward_closure_is_the_general_product_proof_not_these_rows": True,
    }


def reduced_exact_rank_maximum(core_count: int, rank: int) -> int:
    m = core_count
    path.contact.validate_core_count(m)
    require(type(rank) is int and rank >= 0, (m, rank))
    if rank and rank >= proved_periodic_threshold(m):
        return math.comb(rank, m)
    return path.exact_rank_maximum(m, rank)


def reduced_law_audit() -> dict:
    checks = periodic_checks = 0
    for m in range(1, REDUCED_LAW_AUDIT_MAX_M + 1):
        threshold = proved_periodic_threshold(m)
        for rank in range(3 * m + 5):
            reduced = reduced_exact_rank_maximum(m, rank)
            require(reduced == path.exact_rank_maximum(m, rank), (m, rank, reduced))
            checks += 1
            if rank >= threshold:
                require(reduced == math.comb(rank, m), (m, rank, reduced))
                periodic_checks += 1
    return {
        "maximum_core_count": REDUCED_LAW_AUDIT_MAX_M,
        "all_rank_values_checked": checks,
        "periodic_values_checked": periodic_checks,
        "violations": 0,
        "rank_zero_remains_the_round009_H_formula": True,
    }


def first_periodic_table() -> list[dict]:
    """Finite exact first-positive-periodic ranks; not an arbitrary-m formula."""
    rows = []
    for m in range(1, FIRST_PERIODIC_AUDIT_MAX_M + 1):
        first = None
        for rank in range(m, 3 * m):
            if dominance_row(m, rank)["periodic_dominates"]:
                first = rank
                break
        require(first is not None and first <= proved_periodic_threshold(m), (m, first))
        previous = dominance_row(m, first - 1) if first > m else None
        require(previous is None or not previous["periodic_dominates"], (m, first, previous))
        rows.append({
            "core_count": m, "first_periodic_rank_at_least_m": first,
            "three_m_minus_first": 3 * m - first,
            "previous_nonperiodic_maximizing_d": (
                previous["nonperiodic_maximizing_d"] if previous else None),
            "previous_periodic_value": previous["periodic_value"] if previous else None,
            "previous_maximum_nonperiodic_value": (
                previous["maximum_nonperiodic_value"] if previous else None),
            "proved_uniform_threshold": proved_periodic_threshold(m),
            "uniform_threshold_is_pointwise_optimal": first == proved_periodic_threshold(m),
        })
    return rows


def counterexample_rows() -> list[dict]:
    rows = []
    for offset, m, d, enumerate_fiber in COUNTEREXAMPLE_SPECS:
        rank = 3 * m - offset
        row = dominance_row(m, rank)
        require(row["maximum_nonperiodic_value"] > row["periodic_value"] and
                d in row["nonperiodic_maximizing_d"], (offset, m, d, row))
        replay = path.path_formula_replay(m, rank, d, enumerate_fiber)
        require(replay["is_maximizing_d"] and
                replay["complete_fiber_enumerated"] == enumerate_fiber,
                (offset, m, d, replay))
        rows.append({
            "offset": offset, "core_count": m, "rank": rank, "path_d": d,
            "periodic_value": row["periodic_value"],
            "actual_nonperiodic_path_value": direct_path_value(m, rank, d),
            "strict_excess": direct_path_value(m, rank, d) - row["periodic_value"],
            "complete_fiber_enumerated": enumerate_fiber,
            "representative_replay": replay,
        })
    return rows


def threshold_replays() -> list[dict]:
    rows = []
    for m in range(1, 13):
        rank = proved_periodic_threshold(m)
        replay = path.path_formula_replay(m, rank, 0, False)
        require(replay["is_maximizing_d"] and replay["path_cover_value"] == math.comb(rank, m),
                (m, rank, replay))
        rows.append(replay)
    return rows


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T050", "name": "closed path coefficients and normalized upward closure",
         "statement": "For G_d(x)=sum_t N_{d,t}x^t, N_{d,t}=C(t+1,2t-d), proved by Pascal's rule and the G recurrence. For r>=m and d>=1, F_{m,d}(r)/C(r-1,m-1) is the N-weighted sum of products_{ell=1}^{t-1}(m-ell)/(r-m+ell), while F_{m,0}(r)/C(r-1,m-1)=r/m. Every nonperiodic normalized value is nonincreasing in r and the periodic one strictly increases; hence periodic dominance at one r>=m implies strict dominance at every later rank."},
        {"id": "B01-T051", "name": "half-evaluation bound and arbitrary-m analytic certificate",
         "statement": "For d>=1, G_1(1/2)=5/4, G_2(1/2)=11/8 and G_d(1/2)=(G_{d-1}(1/2)+G_{d-2}(1/2))/2, so 2G_d(1/2)<=11/4. If 1<=j<=3, r=3m-j and m>=4j, every factor in the normalized product is at most 1/2. Therefore every d>=1 has normalized value at most 11/4<=r/m, and d=0 dominates at r and strictly thereafter."},
        {"id": "B01-T052", "name": "three uniform periodic thresholds and the reduced exact law",
         "statement": "The exact contact-subfamily maximum M_m^CH(r) is C(r,m) whenever r>=3m-1 for all m>=1; whenever r>=3m-2 for m>=4; and whenever r>=3m-3 for m>=11. The first assertion uses exact bases m=1,2,3 and the analytic certificate for m>=4; the second uses exact bases m=4,5,6,7 and analysis for m>=8; the third uses the exact base m=11 and analysis for m>=12. Below these thresholds the Round 009 finite maximum remains exact, and rank zero is unchanged."},
        {"id": "B01-T053", "name": "optimal uniform starts for the first three offsets",
         "statement": "Among statements 'for every m>=m0, d=0 dominates at r=3m-j', the least possible starts for j=1,2,3 are m0=1,4,11 respectively. The exact path fibers at (j,m,r,d)=(2,3,7,1) and (3,10,27,2) have sizes 36>35 and 8469175>8436285, excluding smaller uniform starts; the j=1 domain begins at m=1. These are optimal uniform-start statements for the three displayed offsets, not a claim that the proved threshold is pointwise optimal for every individual m."},
    ]


def build_analysis() -> dict:
    coefficients = coefficient_audit()
    half = half_evaluation_audit()
    normalized = normalized_comparison_audit()
    analytic = analytic_audit()
    bases = exact_base_rows()
    thresholds = threshold_audit()
    reduced = reduced_law_audit()
    first = first_periodic_table()
    counterexamples = counterexample_rows()
    replays = threshold_replays()
    require(all(row["periodic_dominates"] for row in bases), bases)
    require(counterexamples[0]["actual_nonperiodic_path_value"] == 36 and
            counterexamples[0]["periodic_value"] == 35 and
            counterexamples[0]["complete_fiber_enumerated"], counterexamples[0])
    require(counterexamples[-1]["actual_nonperiodic_path_value"] == 8469175 and
            counterexamples[-1]["periodic_value"] == 8436285 and
            not counterexamples[-1]["complete_fiber_enumerated"], counterexamples[-1])
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "contact path normalized comparison and uniform periodic thresholds",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "closed_path_coefficient_formula_proved": True,
            "normalized_periodic_upward_closure_proved": True,
            "half_evaluation_bound_proved": True,
            "uniform_three_m_minus_one_threshold_proved": True,
            "uniform_three_m_minus_two_threshold_for_m_at_least_four_proved": True,
            "uniform_three_m_minus_three_threshold_for_m_at_least_eleven_proved": True,
            "first_three_uniform_offset_starts_optimal": True,
            "pointwise_optimal_threshold_for_every_m_claimed": False,
            "unrestricted_gap_three_m_classified_for_m_at_least_three": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "definitions": {
            "F": "F_{m,d}(r)=[x^m](1+x)^(r-1)G_d(x), r>=1",
            "N": "N_{d,t}=C(t+1,2t-d)",
            "normalized_denominator": "C(r-1,m-1), r>=m",
            "normalized_ratio": "product_{ell=1}^{t-1}(m-ell)/(r-m+ell)",
            "periodic_normalized": "r/m",
            "half_bound": "2G_d(1/2)<=11/4 for d>=1",
            "proved_threshold": "3m-1 if 1<=m<=3; 3m-2 if 4<=m<=10; 3m-3 if m>=11",
        },
        "closed_coefficient_audit": coefficients,
        "half_evaluation_audit": half,
        "normalized_comparison_audit": normalized,
        "analytic_threshold_audit": analytic,
        "exact_base_rows": bases,
        "uniform_threshold_audit": thresholds,
        "reduced_exact_law_audit": reduced,
        "finite_first_periodic_table": first,
        "uniform_start_counterexamples": counterexamples,
        "threshold_actual_word_replays": replays,
        "evidence_summary": {
            "closed_coefficient_maximum_d": COEFFICIENT_AUDIT_MAX_D,
            "half_evaluation_maximum_d": HALF_AUDIT_MAX_D,
            "normalized_comparison_maximum_m": NORMALIZED_AUDIT_MAX_M,
            "analytic_certificate_maximum_m": ANALYTIC_AUDIT_MAX_M,
            "analytic_certificate_count": analytic["certificate_count"],
            "exact_base_count": len(bases),
            "uniform_threshold_maximum_m": THRESHOLD_AUDIT_MAX_M,
            "one_rank_later_strict_count": thresholds["one_rank_later_strict_count"],
            "reduced_law_maximum_m": REDUCED_LAW_AUDIT_MAX_M,
            "reduced_law_values_checked": reduced["all_rank_values_checked"],
            "finite_first_periodic_maximum_m": FIRST_PERIODIC_AUDIT_MAX_M,
            "counterexample_count": len(counterexamples),
            "small_counterexample_complete_fiber_enumerated": True,
            "large_counterexamples_do_not_enumerate_complete_fibers": True,
            "actual_threshold_word_replay_count": len(replays),
            "finite_audits_are_not_the_arbitrary_m_or_rank_proof": True,
        },
        "scope_boundary": "The periodic thresholds and reduced maximum concern complete fibers of the contact m-H subfamily only. They do not classify unrestricted gap-(3m) fibers for m>=3, arbitrary-gap multiplicities, arbitrary R-systems, a natural area partner, or the original problem. The starts 1,4,11 are optimal only for uniform statements at offsets 1,2,3; no pointwise-optimal threshold formula for every m is asserted.",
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
