#!/usr/bin/env python3
"""Round 165: interior-sensitive zero-return three-pattern coupling.

For every binary pattern abc of length three, occurrences are partitioned into
one-block, two-block (2+1 or 1+2), and three-block contributions.  Two-block
terms read pair counts inside a block, unlike the length-only pair interaction
of round 164.  Principal-band formulas and an explicit four-order pair show
that this information is genuine.

Only after the construction, an isolated necessary-endpoint audit studies
arbitrary local block scores plus fixed linear combinations of cross-block
three-pattern counts.  The two main-band conditions leave a six-dimensional
real coefficient subspace; -C_011 is its unique one-pattern survivor.  The
third endpoint factors as z_(n-2)1100 and excludes the whole class, even over
the reals, with a forced residual -2 at order four.  No saved target file or
solver is read.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
import sys
from collections import Counter
from pathlib import Path

from typeb.transport.astb_zero_return_inversion_pairing import (
    balanced_words,
    main_band_words,
    zero_return_blocks,
)

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-zero-return-three-pattern.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
PATTERNS = tuple("".join(bits) for bits in itertools.product("01", repeat=3))
PAIRS = ("00", "01", "10", "11")


class VerificationError(ValueError):
    """A decomposition, formula, endpoint audit, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def as_row(counts: dict[str, int]) -> list[int]:
    require(set(counts) == set(PATTERNS), counts)
    return [counts[pattern] for pattern in PATTERNS]


def pair_counts(word: str) -> dict[str, int]:
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    counts = {pair: 0 for pair in PAIRS}
    for left in range(len(word)):
        for right in range(left + 1, len(word)):
            counts[word[left] + word[right]] += 1
    require(sum(counts.values()) == math.comb(len(word), 2), word)
    return counts


def pattern_counts(word: str) -> dict[str, int]:
    """Definition replay: enumerate every position triple exactly once."""
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    counts = {pattern: 0 for pattern in PATTERNS}
    for i, j, k in itertools.combinations(range(len(word)), 3):
        counts[word[i] + word[j] + word[k]] += 1
    require(sum(counts.values()) == math.comb(len(word), 3), word)
    return counts


def pattern_decomposition(word: str) -> dict:
    """Reconstruct all eight counts by one-, two-, and three-block allocations."""
    blocks = zero_return_blocks(word)
    direct = pattern_counts(word)
    local = {pattern: 0 for pattern in PATTERNS}
    two_block = {pattern: 0 for pattern in PATTERNS}
    three_block = {pattern: 0 for pattern in PATTERNS}
    pairs = [pair_counts(block) for block in blocks]
    bits = [Counter(block) for block in blocks]
    for block in blocks:
        block_patterns = pattern_counts(block)
        for pattern in PATTERNS:
            local[pattern] += block_patterns[pattern]
    two_block_pairs_checked = 0
    three_block_triples_checked = 0
    for j, ell in itertools.combinations(range(len(blocks)), 2):
        two_block_pairs_checked += 1
        for a, b, c in PATTERNS:
            # Two positions in the left block and one in the right, or conversely.
            two_block[a + b + c] += (
                pairs[j][a + b] * bits[ell][c]
                + bits[j][a] * pairs[ell][b + c]
            )
    for j, ell, m in itertools.combinations(range(len(blocks)), 3):
        three_block_triples_checked += 1
        for a, b, c in PATTERNS:
            three_block[a + b + c] += (
                bits[j][a] * bits[ell][b] * bits[m][c]
            )
    reconstructed = {}
    cross = {}
    for pattern in PATTERNS:
        reconstructed[pattern] = (
            local[pattern] + two_block[pattern] + three_block[pattern]
        )
        cross[pattern] = two_block[pattern] + three_block[pattern]
        require(reconstructed[pattern] == direct[pattern],
                (word, pattern, reconstructed[pattern], direct[pattern]))
        require(cross[pattern] == direct[pattern] - local[pattern],
                (word, pattern, "cross"))
    n = len(word) // 2
    local_triple_total = sum(math.comb(len(block), 3) for block in blocks)
    require(sum(direct.values()) == math.comb(2 * n, 3), word)
    require(sum(local.values()) == local_triple_total, word)
    require(sum(cross.values()) == math.comb(2 * n, 3) - local_triple_total, word)
    return {
        "word": word,
        "blocks": list(blocks),
        "block_signs": "".join("+" if block[0] == "1" else "-" for block in blocks),
        "half_lengths": [len(block) // 2 for block in blocks],
        "patterns": list(PATTERNS),
        "global_counts": as_row(direct),
        "local_counts": as_row(local),
        "two_block_counts": as_row(two_block),
        "three_block_counts": as_row(three_block),
        "cross_counts": as_row(cross),
        "cross_total": sum(cross.values()),
        "two_block_pairs_checked": two_block_pairs_checked,
        "three_block_triples_checked": three_block_triples_checked,
    }


def cross_values(word: str) -> dict[str, int]:
    row = pattern_decomposition(word)
    return dict(zip(PATTERNS, row["cross_counts"]))


def cross_statistic(word: str, coefficients: dict[str, int]) -> int:
    require(set(coefficients) == set(PATTERNS) and
            all(type(value) is int for value in coefficients.values()), coefficients)
    values = cross_values(word)
    return sum(coefficients[pattern] * values[pattern] for pattern in PATTERNS)


def third_band_word(n: int) -> str:
    """Balanced AST_B image of H_n for n>=2, established in round 157."""
    require(type(n) is int and n >= 2, n)
    return "0" * (n - 2) + "1" * n + "00"


def binomial(n: int, k: int) -> int:
    return math.comb(n, k) if 0 <= k <= n else 0


def main_band_formulas(n: int) -> tuple[dict[str, int], dict[str, int], dict[str, int]]:
    require(type(n) is int and n >= 2, n)
    c2 = binomial(n, 2)
    c3 = binomial(n, 3)
    zero = {
        "000": c3, "001": n * c2, "010": 0, "011": n * c2,
        "100": 0, "101": 0, "110": 0, "111": c3,
    }
    full = {
        "000": c3, "001": n * binomial(n - 1, 2), "010": n * (n - 1),
        "011": (n - 1) * c2, "100": 0, "101": 0,
        "110": c2, "111": c3,
    }
    third = {
        "000": c3, "001": n * binomial(n - 2, 2), "010": 2 * n * (n - 2),
        "011": (n - 2) * c2, "100": n, "101": 0,
        "110": 2 * c2, "111": c3,
    }
    return zero, full, third


def full_cross_formulas(n: int) -> dict[str, int]:
    """C_pi(f_n), using f_n=z_(n-1)10 and n>=2; put m=n-1."""
    require(type(n) is int and n >= 2, n)
    m = n - 1
    return {
        "000": binomial(m, 2), "001": binomial(m, 2), "010": m * (m + 1),
        "011": m * m, "100": 0, "101": 0,
        "110": binomial(m + 1, 2), "111": binomial(m, 2),
    }


def third_cross_formulas(n: int) -> dict[str, int]:
    """C_pi(third_n), using third_n=z_(n-2)1100; put m=n-2>=0."""
    require(type(n) is int and n >= 2, n)
    m = n - 2
    return {
        "000": m * m, "001": m * (m - 1), "010": 2 * m * (m + 2),
        "011": m * (2 * m + 1), "100": m, "101": 0,
        "110": m * (m + 3), "111": m * m,
    }


def verify_main_band_order(n: int) -> dict:
    require(type(n) is int and n >= 2, n)
    zero, full = main_band_words(n)
    third = third_band_word(n)
    expected_zero, expected_full, expected_third = main_band_formulas(n)
    actual_zero = pattern_counts(zero)
    actual_full = pattern_counts(full)
    actual_third = pattern_counts(third)
    require((actual_zero, actual_full, actual_third) ==
            (expected_zero, expected_full, expected_third), n)
    require(zero_return_blocks(zero) == (zero,), n)
    expected_third_blocks = (("1100",) if n == 2 else
                             (main_band_words(n - 2)[0], "1100"))
    require(zero_return_blocks(third) == expected_third_blocks, n)
    require(zero_return_blocks(full) == (main_band_words(n - 1)[0], "10"), n)
    expected_cross = full_cross_formulas(n)
    actual_cross = cross_values(full)
    require(actual_cross == expected_cross, (n, actual_cross, expected_cross))
    expected_third_cross = third_cross_formulas(n)
    actual_third_cross = cross_values(third)
    require(actual_third_cross == expected_third_cross,
            (n, actual_third_cross, expected_third_cross))
    m = n - 1
    require(actual_cross["011"] == m * m, n)
    require(all(cross_values(zero)[pattern] == 0 for pattern in PATTERNS), n)
    residual_minus_c011 = m * m - actual_cross["011"]
    require(residual_minus_c011 == 0, n)
    third_m = n - 2
    minus_c011_third_residual = third_m * third_m - actual_third_cross["011"]
    require(minus_c011_third_residual == -third_m * (third_m + 1), n)
    return {
        "order": n,
        "m_for_full_equals_n_minus_1": m,
        "m_for_third_equals_n_minus_2": third_m,
        "zero_word": zero,
        "full_word": full,
        "third_word": third,
        "zero_counts": as_row(actual_zero),
        "full_counts": as_row(actual_full),
        "third_counts": as_row(actual_third),
        "full_cross_counts": as_row(actual_cross),
        "third_cross_counts": as_row(actual_third_cross),
        "third_factorization": "z_(n-2)1100",
        "minus_c011_full_residual": residual_minus_c011,
        "minus_c011_third_residual": minus_c011_third_residual,
    }


def verify_order(n: int) -> dict:
    words = balanced_words(n)
    digest = hashlib.sha256()
    blocks_checked = 0
    two_block_pairs_checked = 0
    three_block_triples_checked = 0
    cross_total = 0
    pattern_totals = Counter()
    for word in words:
        row = pattern_decomposition(word)
        digest_update(digest, row)
        blocks_checked += len(row["blocks"])
        two_block_pairs_checked += row["two_block_pairs_checked"]
        three_block_triples_checked += row["three_block_triples_checked"]
        cross_total += row["cross_total"]
        pattern_totals.update(dict(zip(PATTERNS, row["global_counts"])))
    return {
        "order": n,
        "balanced_words": len(words),
        "three_pattern_decompositions_checked": len(words),
        "eight_pattern_values_checked": 8 * len(words),
        "primitive_blocks_checked": blocks_checked,
        "two_block_pairs_checked": two_block_pairs_checked,
        "three_block_triples_checked": three_block_triples_checked,
        "cross_pattern_occurrences_checked": cross_total,
        "aggregate_pattern_counts": as_row(dict(pattern_totals)),
        "decomposition_sha256": digest.hexdigest(),
    }


def interior_sensitivity_certificate() -> dict:
    left = "00011101"
    right = "00101101"
    left_row = pattern_decomposition(left)
    right_row = pattern_decomposition(right)
    require(left_row["block_signs"] == right_row["block_signs"] == "--", "signs")
    require(left_row["half_lengths"] == right_row["half_lengths"] == [3, 1], "lengths")
    left_cross = cross_values(left)
    right_cross = cross_values(right)
    require((left_cross["011"], right_cross["011"]) == (9, 8),
            (left_cross, right_cross))
    require(pair_counts("000111")["01"] == 9, "left J")
    require(pair_counts("001011")["01"] == 8, "right J")
    # Before order 4, two blocks have half-length profile (1,1) or (2,1)/(1,2).
    # Every primitive block of half-length at most two is unique, so no such
    # interior-pair variation can occur; one block has zero cross contribution.
    return {
        "left_word": left,
        "right_word": right,
        "shared_sign_sequence": "--",
        "shared_half_lengths": [3, 1],
        "left_first_block_01_pairs": 9,
        "right_first_block_01_pairs": 8,
        "left_c011": left_cross["011"],
        "right_c011": right_cross["011"],
        "minimal_order": 4,
        "conclusion": "C_011 is not determined by the block signs and half-lengths.",
    }


def isolated_three_endpoint_obstruction() -> dict:
    """Post-construction audit only; no member is promoted to a candidate."""
    rows = [verify_main_band_order(n) for n in range(2, FORMULA_MAX_ORDER + 1)]
    free = ("a000", "a010", "a100", "a101", "a110", "a111")
    parametrization = {
        "free_parameters": list(free),
        "a001": "2*a010+a110-a000-a111",
        "a011": "-1-2*a010-a110",
        "real_coefficient_dimension": 6,
    }
    one_pattern_reasons = {
        "000": "the second main-band constraint is 1=0",
        "001": "the second main-band constraint is 1=0",
        "010": "the two constraints require a=0 and a=-1/2",
        "011": "a=-1 satisfies both main-band constraints",
        "100": "the second main-band constraint is 1=0",
        "101": "the second main-band constraint is 1=0",
        "110": "the two constraints require a=0 and a=-1",
        "111": "the second main-band constraint is 1=0",
    }
    single_pattern = [{
        "pattern": pattern,
        "nonzero_coefficient": -1 if pattern == "011" else None,
        "survives_two_main_band_endpoints": pattern == "011",
        "reason": one_pattern_reasons[pattern],
    } for pattern in PATTERNS]
    survivor = {pattern: 0 for pattern in PATTERNS}
    survivor["011"] = -1
    late_branch = {pattern: 0 for pattern in PATTERNS}
    late_branch["011"] = -1
    late_branch["100"] = 2
    for n in range(2, FORMULA_MAX_ORDER + 1):
        full = main_band_words(n)[1]
        m = n - 1
        require(m * m + cross_statistic(full, survivor) == 0, n)
        require(m * m + cross_statistic(full, late_branch) == 0, n)
        third = third_band_word(n)
        third_m = n - 2
        survivor_residual = third_m * third_m + cross_statistic(third, survivor)
        late_residual = third_m * third_m + cross_statistic(third, late_branch)
        require(survivor_residual == -third_m * (third_m + 1), n)
        require(late_residual == -third_m * (third_m - 1), n)
    third_three = third_band_word(3)
    third_four = third_band_word(4)
    require((third_three, third_four) == ("011100", "00111100"), "third examples")
    require(1 + cross_statistic(third_three, late_branch) == 0, "late branch at three")
    require(4 + cross_statistic(third_four, late_branch) == -2, "late branch at four")
    return {
        "audit_phase": "post-construction isolated necessary-endpoint audit",
        "saved_target_file_read": False,
        "candidate_constructed": False,
        "class": (
            "S(empty)=0; S(w)=sum_j phi(b_j)+sum_pi a_pi*C_pi(w), where "
            "C_pi=N_pi-sum_j N_pi(b_j); phi is a fixed integer function of a "
            "complete primitive block and the eight a_pi are fixed coefficients"
        ),
        "necessary_conditions": [
            "S(zero_n)=n^2 for every n>=1",
            "S(full_n)=0 for every n>=1",
            "S(third_n)=1 for every n>=2",
        ],
        "local_conditions": [
            "phi(zero_n)=n^2 for n>=1",
            "phi(10)=0",
            "phi(1100)=1",
            "phi is otherwise unconstrained by these endpoints",
        ],
        "general_full_residual": (
            "For m=n-1>=1, S(full_n)=m^2+(a000+a111+a001)*binom(m,2)"
            "+a011*m^2+a010*m*(m+1)+a110*binom(m+1,2)"
        ),
        "two_main_band_constraints": [
            "a000+a111+a001=2*a010+a110",
            "1+a011+2*a010+a110=0",
        ],
        "two_main_band_parametrization": parametrization,
        "unique_one_pattern_survivor_of_two_main_band_endpoints": "-C_011",
        "one_pattern_audit": single_pattern,
        "general_third_residual": (
            "For m=n-2>=0, S(third_n)-1=m^2+(a000+a111)*m^2"
            "+a001*m*(m-1)+2*a010*m*(m+2)+a011*m*(2*m+1)"
            "+a100*m+a110*m*(m+3)"
        ),
        "third_residual_after_two_main_band_constraints": (
            "-m^2+(K-1)*m, where K=a000+a111+a100+a110"
        ),
        "order_three_third_condition": "K=2",
        "forced_third_residual_after_order_three": "-m*(m-1)",
        "minimal_forced_failure": {
            "order": 4,
            "third_word": third_four,
            "m": 2,
            "residual": -2,
            "real_relaxation_also_fails": True,
            "why_not_order_three": (
                "The integer coefficient branch 2*C_100-C_011 satisfies all zero, "
                "full, and third endpoint equations through order 3"
            ),
        },
        "unique_one_pattern_survivor_third_failure": {
            "first_failure_order": 3,
            "third_word": third_three,
            "residual": -2,
        },
        "late_branch_certificate": {
            "nonzero_coefficients": {"100": 2, "011": -1},
            "all_full_residuals_zero": True,
            "third_residual": "-m*(m-1)",
            "third_residual_at_order_3": 0,
            "third_residual_at_order_4": -2,
        },
        "formula_rows": rows,
        "conclusion": (
            "Interior-sensitive cross-three-pattern coupling genuinely escapes the "
            "two-endpoint bilinear obstruction: its coefficient survivor has real "
            "dimension six and -C_011 cancels the full-band residual.  Nevertheless "
            "the third endpoint forces K=2 and then leaves residual -2 at order four. "
            "Thus no member of the stated arbitrary-local plus linear cross-pattern "
            "class, even with real coefficients, satisfies all three necessary values."
        ),
        "does_not_exclude": [
            "nonlinear functionals of three-pattern counts or longer subsequence patterns",
            "position weights, explicit ambient-order dependence, or general nonlocal statistics",
            "statistics outside balanced-word transport, including direct Type B path mechanisms",
        ],
    }


def build_analysis() -> dict:
    orders = [verify_order(n) for n in range(EXHAUSTIVE_MAX_ORDER + 1)]
    sensitivity = interior_sensitivity_certificate()
    # The necessary-endpoint audit is deliberately last and cannot feed back.
    audit = isolated_three_endpoint_obstruction()
    examples = [pattern_decomposition(word)
                for word in ("00011101", "00101101", "00011110", "101001")]
    require([row["cross_counts"][3] for row in examples] == [9, 8, 9, 1], examples)
    return {
        "metadata": {
            "round": 165,
            "section": 171,
            "title": "zero-return three-pattern interior coupling and three-endpoint obstruction",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Ordinary binary-word subsequence-pattern counts and Dyck pattern "
                "decompositions are classical objects.  Public searches did not locate "
                "the present all-eight zero-return allocation table together with the "
                "three-endpoint coefficient audit; this is only a search boundary, not "
                "an external first-discovery claim."
            ),
        },
        "definitions": {
            "N_pi": "number of position triples i<j<k whose letters form pi",
            "C_pi": "N_pi(w)-sum_j N_pi(b_j), the cross-block three-pattern count",
            "one_block": "sum_j N_pi(b_j)",
            "two_block_abc": (
                "for j<l, N_ab(b_j)*#_c(b_l)+#_a(b_j)*N_bc(b_l)"
            ),
            "three_block_abc": (
                "for j<l<m, #_a(b_j)*#_b(b_l)*#_c(b_m)"
            ),
            "balanced_block_letters": "each block has k_j zeros and k_j ones",
            "conservation": (
                "sum_pi C_pi(w)=binom(2n,3)-sum_j binom(2*k_j,3)"
            ),
            "third_band_word": (
                "third_n=0^(n-2)1^n00=z_(n-2)1100 for n>=2, with z_0 empty"
            ),
            "audited_class": (
                "sum_j phi(b_j)+sum_pi a_pi*C_pi(w), with arbitrary fixed local phi"
            ),
        },
        "exhaustive_orders": orders,
        "interior_sensitivity_certificate": sensitivity,
        "examples": examples,
        "isolated_three_endpoint_obstruction": audit,
        "summary": {
            "exhaustive_order_range": [0, EXHAUSTIVE_MAX_ORDER],
            "balanced_words_checked": sum(row["balanced_words"] for row in orders),
            "three_pattern_decompositions_checked": sum(
                row["three_pattern_decompositions_checked"] for row in orders),
            "eight_pattern_values_checked": sum(
                row["eight_pattern_values_checked"] for row in orders),
            "primitive_blocks_checked": sum(row["primitive_blocks_checked"] for row in orders),
            "two_block_pairs_checked": sum(row["two_block_pairs_checked"] for row in orders),
            "three_block_triples_checked": sum(
                row["three_block_triples_checked"] for row in orders),
            "cross_pattern_occurrences_checked": sum(
                row["cross_pattern_occurrences_checked"] for row in orders),
            "main_band_orders_checked": len(audit["formula_rows"]),
            "main_band_pattern_values_checked": 24 * len(audit["formula_rows"]),
            "two_main_endpoint_survivor_real_dimension": 6,
            "three_endpoint_survivor_coefficient_space": "empty_even_over_reals",
            "minimal_forced_failure_order": 4,
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "exact one-, two-, and three-block decomposition of every N_pi",
                "two-block terms read internal pair counts and are interior-sensitive",
                "closed zero, full, and third main-band pattern formulas",
                "two independent coefficient constraints and a six-dimensional two-endpoint survivor",
                "unique one-pattern two-endpoint survivor -C_011",
                "third-endpoint exclusion of the whole class, even over the reals",
                "forced residual -2 at order four after the order-three third condition",
            ],
            "finite_computation": (
                "Orders 0 through 8 and principal-band replay through order 50 are "
                "checks, not upper bounds on the proved results."
            ),
            "two_endpoint_compatibility_is_not_target_match": True,
            "natural_local_score_identified": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        print("optimized mode is refused by the main witness entry point", file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written", "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok", "round": 165, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
