#!/usr/bin/env python3
"""Independent standard-library replay for round 163.

No typeb import, saved-target read, file write, solver, or floating point is
used.  Balanced words come from combinations; zero-return blocks are cut in one
running-height pass.  Sign polynomials use last-sign dynamic programming and
Catalan compositions use an iterative table, independently of the main module.
The complete witness is rebuilt and compared field by field and byte by byte.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-zero-return-major-boundary.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
EXPECTED_HASH = "70867b673df85e4724eccccc9f8f9f0f8b99781635cfb0409df5442b6120c39f"
Block = tuple[str, str]


class VerificationError(ValueError):
    """An independent decomposition, formula, audit, or replay failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 0, n)


def complement(word: str) -> str:
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    return "".join("1" if bit == "0" else "0" for bit in word)


def height_profile(word: str) -> tuple[int, ...]:
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    result = [0]
    for bit in word:
        result.append(result[-1] + (1 if bit == "1" else -1))
    return tuple(result)


def validate_balanced(word: str) -> None:
    require(type(word) is str and not len(word) % 2 and
            set(word) <= {"0", "1"}, word)
    require(2 * word.count("1") == len(word), (word, "unbalanced"))


def is_dyck(word: str) -> bool:
    validate_balanced(word)
    height = 0
    for bit in word:
        height += 1 if bit == "1" else -1
        if height < 0:
            return False
    return height == 0


def validate_dyck(word: str) -> None:
    require(is_dyck(word), (word, "not Dyck"))


def zero_return_positions(word: str) -> tuple[int, ...]:
    validate_balanced(word)
    positions = [0]
    height = 0
    for i, bit in enumerate(word, 1):
        height += 1 if bit == "1" else -1
        if height == 0:
            positions.append(i)
    require(positions[-1] == len(word), (word, positions))
    return tuple(positions)


def make_block(sign: str, dyck: str) -> str:
    require(sign in {"+", "-"}, sign)
    validate_dyck(dyck)
    return ("1" + dyck + "0") if sign == "+" else ("0" + complement(dyck) + "1")


def block_word(block: Block) -> str:
    return make_block(block[0], block[1])


def block_half_length(block: Block) -> int:
    sign, dyck = block
    require(sign in {"+", "-"}, block)
    validate_dyck(dyck)
    return len(dyck) // 2 + 1


def decode_primitive_block(word: str) -> Block:
    validate_balanced(word)
    require(word != "", "the empty word is not a primitive block")
    height = 0
    interior_heights = []
    for i, bit in enumerate(word, 1):
        height += 1 if bit == "1" else -1
        if i < len(word):
            require(height != 0, (word, "not zero-return primitive"))
            interior_heights.append(height)
    require(height == 0 and word[-1] != word[0], (word, "bad endpoints"))
    if word[0] == "1":
        require(min(interior_heights) >= 1, (word, "not positive primitive"))
        answer = ("+", word[1:-1])
    else:
        require(max(interior_heights) <= -1, (word, "not negative primitive"))
        answer = ("-", complement(word[1:-1]))
    require(is_dyck(answer[1]) and make_block(*answer) == word,
            (word, answer))
    return answer


def recompose(blocks: tuple[Block, ...] | list[Block]) -> str:
    require(type(blocks) in {tuple, list}, blocks)
    return "".join(make_block(sign, dyck) for sign, dyck in blocks)


def signed_zero_return_decomposition(word: str) -> tuple[Block, ...]:
    validate_balanced(word)
    answer = []
    height = 0
    start = 0
    for i, bit in enumerate(word, 1):
        height += 1 if bit == "1" else -1
        if height == 0:
            answer.append(decode_primitive_block(word[start:i]))
            start = i
    require(start == len(word) and recompose(answer) == word, (word, answer))
    require(sum(len(dyck) // 2 + 1 for _, dyck in answer) == len(word) // 2,
            (word, answer))
    return tuple(answer)


def balanced_words(n: int) -> list[str]:
    validate_order(n)
    answer = []
    for ones in itertools.combinations(range(2 * n), n):
        bits = ["0"] * (2 * n)
        for position in ones:
            bits[position] = "1"
        answer.append("".join(bits))
    answer.sort()
    require(len(answer) == math.comb(2 * n, n), n)
    return answer


def catalan(n: int) -> int:
    validate_order(n)
    return math.comb(2 * n, n) // (n + 1)


def descent_positions(word: str) -> tuple[int, ...]:
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    positions = []
    for index in range(len(word) - 1):
        if word[index:index + 2] == "10":
            positions.append(index + 1)
    return tuple(positions)


def des(word: str) -> int:
    return len(descent_positions(word))


def maj(word: str) -> int:
    return sum(descent_positions(word))


def cyclic_descent_positions(word: str) -> tuple[int, ...]:
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    if not word:
        return ()
    ordinary = list(descent_positions(word))
    if word[-1] + word[0] == "10":
        ordinary.append(len(word))
    return tuple(ordinary)


def block_layout(word: str) -> tuple[tuple[Block, ...], tuple[int, ...]]:
    blocks = signed_zero_return_decomposition(word)
    cuts = zero_return_positions(word)
    require(len(blocks) + 1 == len(cuts), (word, blocks, cuts))
    return blocks, cuts


def negative_negative_boundary_positions(blocks: tuple[Block, ...],
                                         cuts: tuple[int, ...]) -> tuple[int, ...]:
    require(len(blocks) + 1 == len(cuts), (blocks, cuts))
    positions = []
    for index in range(len(blocks) - 1):
        if blocks[index][0] == "-" and blocks[index + 1][0] == "-":
            positions.append(cuts[index + 1])
    return tuple(positions)


def major_decomposition(word: str) -> dict:
    validate_balanced(word)
    blocks, cuts = block_layout(word)
    primitives = [make_block(*block) for block in blocks]
    internal_des = 0
    internal_major = 0
    start_major = 0
    shifted_positions = []
    for index, primitive in enumerate(primitives):
        local = descent_positions(primitive)
        internal_des += len(local)
        internal_major += sum(local)
        start_major += cuts[index] * len(local)
        shifted_positions.extend(cuts[index] + position for position in local)
    boundaries = negative_negative_boundary_positions(blocks, cuts)
    boundary_des = len(boundaries)
    boundary_major = sum(boundaries)
    reconstructed_des = internal_des + boundary_des
    reconstructed_major = internal_major + start_major + boundary_major
    direct_positions = descent_positions(word)
    require(sorted(shifted_positions + list(boundaries)) == list(direct_positions),
            (word, shifted_positions, boundaries, direct_positions))
    require(reconstructed_des == len(direct_positions), (word, reconstructed_des))
    require(reconstructed_major == sum(direct_positions), (word, reconstructed_major))
    wrap_expected = bool(blocks) and blocks[0][0] == "-" and blocks[-1][0] == "-"
    direct_wrap = bool(word) and word[-1] + word[0] == "10"
    require(wrap_expected == direct_wrap, (word, wrap_expected, direct_wrap))
    cyclic = cyclic_descent_positions(word)
    require(len(cyclic) == reconstructed_des + int(wrap_expected),
            (word, cyclic, reconstructed_des, wrap_expected))
    return {
        "word": word,
        "block_count": len(blocks),
        "block_signs": "".join(block[0] for block in blocks),
        "zero_return_cuts": list(cuts),
        "internal_des": internal_des,
        "internal_major": internal_major,
        "affine_start_major": start_major,
        "negative_negative_boundary_positions": list(boundaries),
        "boundary_des": boundary_des,
        "boundary_major": boundary_major,
        "des": reconstructed_des,
        "maj": reconstructed_major,
        "cdes": len(cyclic),
        "wrap_descent": wrap_expected,
    }


def normalized(values: list[int]) -> list[int]:
    answer = list(values)
    while len(answer) > 1 and answer[-1] == 0:
        answer.pop()
    return answer


def poly_sum(left: list[int], right: list[int]) -> list[int]:
    answer = [0] * max(len(left), len(right))
    for index, value in enumerate(left):
        answer[index] += value
    for index, value in enumerate(right):
        answer[index] += value
    return normalized(answer)


def sign_adjacency_polynomial(blocks: int) -> tuple[int, ...]:
    """Last-sign DP: appending '-' after a negative ending contributes y."""
    require(type(blocks) is int and blocks >= 1, blocks)
    ending_positive = [1]
    ending_negative = [1]
    for _length in range(2, blocks + 1):
        new_positive = poly_sum(ending_positive, ending_negative)
        new_negative = poly_sum(ending_positive, [0] + ending_negative)
        ending_positive, ending_negative = new_positive, new_negative
    answer = poly_sum(ending_positive, ending_negative)
    require(len(answer) == blocks and sum(answer) == 2 ** blocks,
            (blocks, answer))
    return tuple(answer)


def catalan_composition(n: int, blocks: int) -> int:
    """Iterative two-dimensional convolution, without recursive composition."""
    validate_order(n)
    validate_order(blocks)
    if n == 0:
        return int(blocks == 0)
    if not 1 <= blocks <= n:
        return 0
    previous = [0] * (n + 1)
    previous[0] = 1
    for _row in range(1, blocks + 1):
        current = [0] * (n + 1)
        for total in range(1, n + 1):
            for first_size in range(1, total + 1):
                current[total] += (catalan(first_size - 1) *
                                   previous[total - first_size])
        previous = current
    return previous[n]


def fibonacci(n: int) -> int:
    validate_order(n)
    if n < 2:
        return n
    previous, current = 0, 1
    for _ in range(2, n + 1):
        previous, current = current, previous + current
    return current


def distribution_rows(distribution: Counter[tuple[int, int]]) -> list[dict]:
    return [{"blocks": blocks, "negative_negative_adjacencies": adjacencies,
             "count": count}
            for (blocks, adjacencies), count in sorted(distribution.items())]


def verify_order(n: int) -> dict:
    words = balanced_words(n)
    direct_distribution: Counter[tuple[int, int]] = Counter()
    major_records = hashlib.sha256()
    total_des = total_major = total_cdes = 0
    total_boundaries = 0
    for word in words:
        row = major_decomposition(word)
        blocks = signed_zero_return_decomposition(word)
        adjacencies = row["boundary_des"]
        direct_distribution[(len(blocks), adjacencies)] += 1
        total_des += row["des"]
        total_major += row["maj"]
        total_cdes += row["cdes"]
        total_boundaries += adjacencies
        digest_update(major_records, row)
    formula_distribution: Counter[tuple[int, int]] = Counter()
    if n == 0:
        formula_distribution[(0, 0)] = 1
    else:
        for blocks in range(1, n + 1):
            composition = catalan_composition(n, blocks)
            require(composition > 0, (n, blocks, composition))
            sign_polynomial = sign_adjacency_polynomial(blocks)
            for adjacencies, signs in enumerate(sign_polynomial):
                if signs:
                    formula_distribution[(blocks, adjacencies)] = signs * composition
    require(direct_distribution == formula_distribution,
            (n, direct_distribution, formula_distribution))
    require(sum(direct_distribution.values()) == math.comb(2 * n, n), n)
    return {
        "order": n,
        "balanced_words_checked": len(words),
        "major_decompositions_checked": len(words),
        "des_maj_cdes_reconstructions_checked": len(words),
        "negative_negative_boundaries_checked": total_boundaries,
        "des_sum": total_des,
        "maj_sum": total_major,
        "cdes_sum": total_cdes,
        "joint_distribution": distribution_rows(direct_distribution),
        "joint_distribution_cells": len(direct_distribution),
        "sign_times_catalan_convolution_matches": True,
        "coefficient_sum": sum(direct_distribution.values()),
        "central_binomial_coefficient": math.comb(2 * n, n),
        "major_records_sha256": major_records.hexdigest(),
    }


def main_band_words(n: int) -> tuple[str, str]:
    validate_order(n)
    require(n >= 1, n)
    return "0" * n + "1" * n, "0" * (n - 1) + "1" * n + "0"


def verify_main_band_major(n: int) -> dict:
    zero, full = main_band_words(n)
    zero_row = major_decomposition(zero)
    full_row = major_decomposition(full)
    previous_zero = "" if n == 1 else main_band_words(n - 1)[0]
    require(full == previous_zero + "10", (n, full, previous_zero))
    require((zero_row["des"], zero_row["maj"], zero_row["cdes"]) == (0, 0, 1),
            (n, zero_row))
    require((full_row["des"], full_row["maj"], full_row["cdes"]) ==
            (1, 2 * n - 1, 1), (n, full_row))
    require(full_row["boundary_des"] == 0, (n, full_row))
    return {
        "order": n,
        "zero_word": zero,
        "full_word": full,
        "zero_des_maj_cdes": [zero_row["des"], zero_row["maj"], zero_row["cdes"]],
        "full_des_maj_cdes": [full_row["des"], full_row["maj"], full_row["cdes"]],
        "full_block_signs": full_row["block_signs"],
        "full_affine_start_major": full_row["affine_start_major"],
        "full_boundary_major": full_row["boundary_major"],
        "full_equals_previous_zero_then_positive_10": True,
    }


def sign_formula_certificate(blocks: int) -> dict:
    polynomial = sign_adjacency_polynomial(blocks)
    require(len(polynomial) == blocks, (blocks, polynomial))
    if blocks == 1:
        require(polynomial == (2,), polynomial)
    else:
        require(polynomial[-1] == 1, (blocks, polynomial))
    require(polynomial[0] == fibonacci(blocks + 2), (blocks, polynomial[0]))
    if blocks >= 3:
        require(polynomial[-2] == 2, (blocks, polynomial))
        previous = sign_adjacency_polynomial(blocks - 1)
        earlier = sign_adjacency_polynomial(blocks - 2)
        recurrence = []
        for degree in range(blocks):
            value = 0
            if degree < len(previous):
                value += previous[degree]
            if 0 <= degree - 1 < len(previous):
                value += previous[degree - 1]
            if degree < len(earlier):
                value += earlier[degree]
            if 0 <= degree - 1 < len(earlier):
                value -= earlier[degree - 1]
            recurrence.append(value)
        require(normalized(recurrence) == list(polynomial),
                (blocks, recurrence, polynomial))
    return {
        "blocks": blocks,
        "coefficients": list(polynomial),
        "coefficient_sum": sum(polynomial),
        "signed_sequences": 2 ** blocks,
        "zero_negative_negative_adjacencies": polynomial[0],
        "fibonacci_value_F_r_plus_2": fibonacci(blocks + 2),
        "leading_and_zero_adjacency_patterns_checked": True,
        "rational_recurrence_replayed": True,
    }


def isolated_affine_sign_boundary_obstruction() -> dict:
    """Independent post-construction endpoint audit, never a candidate rule."""
    rows = []
    for n in range(1, FORMULA_MAX_ORDER + 1):
        band = verify_main_band_major(n)
        m = n - 1
        rows.append({
            "order": n,
            "m_equals_n_minus_1": m,
            "required_zero_value": n * n,
            "required_full_value": 0,
            "full_block_signs": band["full_block_signs"],
            "full_expression": (
                "phi(10)" if n == 1 else
                "m^2+theta(-,+)+2*m*(psi(10)+eta(-,+)), m=n-1"
            ),
        })
    # Integer elimination uses twice B, so no fractional or floating value occurs.
    A_after_two = 4 - 2 * 1
    twice_B_after_two = -(4 - 1)
    residual_at_three = 9 + A_after_two + 3 * twice_B_after_two
    require((A_after_two, twice_B_after_two, residual_at_three) == (2, -3, 2),
            (A_after_two, twice_B_after_two, residual_at_three))
    zero_1, full_1 = main_band_words(1)
    _, full_2 = main_band_words(2)
    _, full_3 = main_band_words(3)
    require((zero_1, full_1, full_2, full_3) ==
            ("01", "10", "0110", "001110"), (zero_1, full_1, full_2, full_3))
    return {
        "audit_phase": "post-construction isolated necessary-endpoint audit",
        "saved_target_file_read": False,
        "candidate_constructed": False,
        "class": (
            "S(empty)=0; S(w)=sum_j(phi(b_j)+c_(j-1)psi(b_j)) + "
            "sum_(j<r)(theta(sigma_j,sigma_(j+1))+c_j eta(sigma_j,sigma_(j+1))); "
            "phi and psi are fixed integer functions of complete blocks, theta "
            "and eta are fixed integer functions of adjacent signs only"
        ),
        "ordinary_major_membership": (
            "phi(b)=maj(b), psi(b)=des(b), theta=0, eta(--)=1 and eta=0 otherwise"
        ),
        "necessary_conditions": [
            "S(zero_n)=n^2 for every n>=1",
            "S(full_n)=0 for every n>=1",
        ],
        "general_identity": (
            "With A=theta(-,+) and B=psi(10)+eta(-,+), order 1 forces phi(10)=0 "
            "and every m=n-1>=1 forces m^2+A+2*m*B=0"
        ),
        "minimal_conflict": {
            "zero_1": zero_1,
            "full_1": full_1,
            "full_2": full_2,
            "full_3": full_3,
            "integer_elimination": (
                "m=1,2 give 1+A+2B=0 and 4+A+4B=0, hence 2B=-3, "
                "contradicting integrality"
            ),
            "twice_B_required_by_first_two_equations": twice_B_after_two,
            "A_required_by_first_two_equations_over_reals": A_after_two,
            "real_relaxation_residual_at_m_3": residual_at_three,
        },
        "rows": rows,
        "conclusion": (
            "No statistic in this affine block-position/sign-boundary class, "
            "transported through the balanced-word bijection, can be an area partner."
        ),
        "does_not_exclude": [
            "nonlinear block-position weights or explicit ambient-order dependence",
            "adjacent-pair scores reading full block interiors or block lengths",
            "other non-affine or non-additive statistics on the original balanced word",
            "statistics defined directly on Type B paths without balanced-word transport",
        ],
    }


def build_analysis() -> dict:
    orders = [verify_order(n) for n in range(EXHAUSTIVE_MAX_ORDER + 1)]
    sign_rows = [sign_formula_certificate(r)
                 for r in range(1, FORMULA_MAX_ORDER + 1)]
    band = [verify_main_band_major(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    audit = isolated_affine_sign_boundary_obstruction()
    examples = [major_decomposition(word)
                for word in ("101001", "0101", "0110")]
    require(examples[0]["maj"] == 4 and examples[0]["boundary_major"] == 0,
            examples[0])
    require(examples[1]["negative_negative_boundary_positions"] == [2] and
            examples[1]["maj"] == 2, examples[1])
    require(examples[2]["block_signs"] == "-+" and examples[2]["maj"] == 3,
            examples[2])
    return {
        "metadata": {
            "round": 163,
            "section": 169,
            "title": "zero-return major boundaries and affine positional obstruction",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Ordinary balanced-word des/maj/cdes and their cyclic refinement "
                "are classical/reproduced inputs; see arXiv:2010.11157 Section "
                "6.2.  Transfer matrices and Catalan convolutions are classical. "
                "No external first-discovery claim is made for this block "
                "decomposition or for the obstruction."
            ),
        },
        "definitions": {
            "descent": "one-based position i with w_i=1 and w_(i+1)=0",
            "major": "sum of ordinary descent positions",
            "zero_return_cuts": "0=c_0<...<c_r=2n at all zero heights",
            "negative_negative_boundary": (
                "a block boundary is a descent iff both adjacent blocks are negative"
            ),
            "des_decomposition": (
                "des(w)=sum_j des(b_j)+sum_(j<r)[sigma_j=sigma_(j+1)=-]"
            ),
            "major_decomposition": (
                "maj(w)=sum_j(maj(b_j)+c_(j-1)des(b_j)) + "
                "sum_(j<r)c_j[sigma_j=sigma_(j+1)=-]"
            ),
            "cyclic_descent_addition": (
                "cdes(w)=des(w)+[sigma_1=sigma_r=-] for nonempty w"
            ),
            "sign_series": (
                "S(u,y)=sum_(r>=1)N_r(y)u^r="
                "u*(2+u*(1-y))/(1-u*(1+y)-u^2*(1-y))"
            ),
            "joint_generating_function": "F(x,z,y)=1+S(z*x*C(x),y)",
            "coefficient_factorization": (
                "[x^n z^r y^a]F=[y^a]N_r(y)*[x^n](x*C(x))^r"
            ),
            "at_y_1": "F(x,z,1)=1/(1-2*z*x*C(x))",
        },
        "exhaustive_orders": orders,
        "sign_adjacency_formula": {
            "formula_range": [1, FORMULA_MAX_ORDER],
            "orders_checked": len(sign_rows),
            "recurrence": "N_r=(1+y)N_(r-1)+(1-y)N_(r-2) for r>=3",
            "initial_conditions": ["N_1=2", "N_2=3+y"],
            "zero_adjacency_census": "N_r(0)=Fibonacci(r+2)",
            "rows": sign_rows,
        },
        "main_band_major": {
            "formula_range": [1, FORMULA_MAX_ORDER],
            "orders_checked": len(band),
            "zero_values": "des=0, maj=0, cdes=1",
            "full_values": "des=1, maj=2*n-1, cdes=1",
            "rows": band,
        },
        "examples": examples,
        "isolated_affine_sign_boundary_obstruction": audit,
        "summary": {
            "exhaustive_order_range": [0, EXHAUSTIVE_MAX_ORDER],
            "balanced_words_checked": sum(row["balanced_words_checked"] for row in orders),
            "major_decompositions_checked": sum(
                row["major_decompositions_checked"] for row in orders),
            "des_maj_cdes_reconstructions_checked": sum(
                row["des_maj_cdes_reconstructions_checked"] for row in orders),
            "negative_negative_boundaries_checked": sum(
                row["negative_negative_boundaries_checked"] for row in orders),
            "joint_distribution_cells_checked": sum(
                row["joint_distribution_cells"] for row in orders),
            "sign_polynomials_checked": len(sign_rows),
            "main_band_orders_checked": len(band),
            "affine_sign_boundary_obstruction_orders_audited": len(audit["rows"]),
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "exact des/maj/cdes zero-return block decomposition",
                "rational sign-adjacency series and Catalan length factorization",
                "principal-band des/maj/cdes formulas",
                "nonexistence of an affine block-position/sign-boundary transported partner",
            ],
            "finite_computation": (
                "Orders 0 through 8 and formula replay through order 50 are "
                "checks, not upper bounds on the proved results."
            ),
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
            "novelty_claim": (
                "Classical major, transfer-matrix and Catalan-convolution inputs "
                "are not claimed as external first discoveries; no such claim "
                "is made for their present combination or for the obstruction."
            ),
        },
    }


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    actual_hash = hashlib.sha256(raw).hexdigest()
    require(actual_hash == EXPECTED_HASH,
            ("sha256 mismatch", actual_hash, EXPECTED_HASH))
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("witness", nargs="?", type=Path, default=DEFAULT_WITNESS)
    args = parser.parse_args()
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok",
        "independent": True,
        "round": 163,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
