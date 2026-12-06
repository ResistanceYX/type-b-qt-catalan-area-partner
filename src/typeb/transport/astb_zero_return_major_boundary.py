#!/usr/bin/env python3
"""Round 163: zero-return major boundaries and affine positional obstruction.

The target-free construction refines the signed zero-return decomposition of
round 162.  Ordinary des/maj split into internal block terms, affine block-start
translations, and boundary terms supported exactly on negative--negative block
adjacencies.  A sign transfer series and the Catalan length convolution give
the joint block-count/negative-negative-adjacency enumeration.

Only after those constructions does an isolated audit use the established
necessary endpoint values n^2 and 0.  It excludes every transported statistic
consisting of arbitrary local block scores, affine start-position weights, and
sign-only adjacent-pair scores affine in the boundary position.  No saved target
file or solver is read.  Nonlinear positions, pair scores reading full block
interiors, and direct Type B path constructions are outside the obstruction.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-zero-return-major-boundary.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
Block = tuple[str, str]  # sign in {+,-}, ordinary Dyck interior


class VerificationError(ValueError):
    """A decomposition, enumeration, audit, or witness check failed."""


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
    return word.translate(str.maketrans("01", "10"))


def height_profile(word: str) -> tuple[int, ...]:
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    height = 0
    result = [0]
    for bit in word:
        height += 1 if bit == "1" else -1
        result.append(height)
    return tuple(result)


def validate_balanced(word: str) -> None:
    require(type(word) is str and len(word) % 2 == 0 and
            set(word) <= {"0", "1"}, word)
    require(word.count("1") == len(word) // 2, (word, "unbalanced"))
    require(height_profile(word)[-1] == 0, (word, "nonzero endpoint"))


def validate_dyck(word: str) -> None:
    validate_balanced(word)
    require(min(height_profile(word)) >= 0, (word, "not Dyck"))


def zero_return_positions(word: str) -> tuple[int, ...]:
    validate_balanced(word)
    return tuple(i for i, height in enumerate(height_profile(word)) if height == 0)


def make_block(sign: str, dyck: str) -> str:
    require(sign in {"+", "-"}, sign)
    validate_dyck(dyck)
    return "1" + dyck + "0" if sign == "+" else "0" + complement(dyck) + "1"


def block_word(block: Block) -> str:
    return make_block(*block)


def block_half_length(block: Block) -> int:
    sign, dyck = block
    require(sign in {"+", "-"}, block)
    validate_dyck(dyck)
    return len(dyck) // 2 + 1


def decode_primitive_block(word: str) -> Block:
    validate_balanced(word)
    require(bool(word), "the empty word is not a primitive block")
    require(zero_return_positions(word) == (0, len(word)),
            (word, "not zero-return primitive"))
    if word[0] == "1":
        require(word[-1] == "0" and min(height_profile(word)[1:-1]) > 0,
                (word, "not positive primitive"))
        block = ("+", word[1:-1])
    else:
        require(word[-1] == "1" and max(height_profile(word)[1:-1]) < 0,
                (word, "not negative primitive"))
        block = ("-", complement(word[1:-1]))
    validate_dyck(block[1])
    require(make_block(*block) == word, (word, block))
    return block


def recompose(blocks: tuple[Block, ...] | list[Block]) -> str:
    require(type(blocks) in {tuple, list}, blocks)
    return "".join(block_word(block) for block in blocks)


def signed_zero_return_decomposition(word: str) -> tuple[Block, ...]:
    validate_balanced(word)
    cuts = zero_return_positions(word)
    blocks = tuple(decode_primitive_block(word[left:right])
                   for left, right in zip(cuts, cuts[1:]))
    require(recompose(blocks) == word, (word, blocks))
    require(sum(block_half_length(block) for block in blocks) == len(word) // 2,
            (word, blocks))
    return blocks


def balanced_words(n: int) -> list[str]:
    """Count-pruned recursive enumeration; no Dyck legality is imposed."""
    validate_order(n)
    answer: list[str] = []

    def visit(prefix: str, ones: int, zeros: int) -> None:
        if len(prefix) == 2 * n:
            require(ones == zeros == n, (n, prefix))
            answer.append(prefix)
            return
        if ones < n:
            visit(prefix + "1", ones + 1, zeros)
        if zeros < n:
            visit(prefix + "0", ones, zeros + 1)

    visit("", 0, 0)
    answer.sort()
    require(len(answer) == math.comb(2 * n, n), n)
    return answer


def catalan(n: int) -> int:
    validate_order(n)
    return math.comb(2 * n, n) // (n + 1)


def descent_positions(word: str) -> tuple[int, ...]:
    """One-based positions i with w_i=1 and w_(i+1)=0."""
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    return tuple(i + 1 for i, (left, right) in enumerate(zip(word, word[1:]))
                 if left == "1" and right == "0")


def des(word: str) -> int:
    return len(descent_positions(word))


def maj(word: str) -> int:
    return sum(descent_positions(word))


def cyclic_descent_positions(word: str) -> tuple[int, ...]:
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    if not word:
        return ()
    wrap = (len(word),) if word[-1] == "1" and word[0] == "0" else ()
    return descent_positions(word) + wrap


def block_layout(word: str) -> tuple[tuple[Block, ...], tuple[int, ...]]:
    blocks = signed_zero_return_decomposition(word)
    cuts = zero_return_positions(word)
    require(len(cuts) == len(blocks) + 1, (word, blocks, cuts))
    return blocks, cuts


def negative_negative_boundary_positions(blocks: tuple[Block, ...],
                                         cuts: tuple[int, ...]) -> tuple[int, ...]:
    require(len(cuts) == len(blocks) + 1, (blocks, cuts))
    return tuple(cuts[j + 1] for j in range(len(blocks) - 1)
                 if blocks[j][0] == blocks[j + 1][0] == "-")


def major_decomposition(word: str) -> dict:
    """Direct and block-reconstructed des/maj/cdes for one balanced word."""
    validate_balanced(word)
    blocks, cuts = block_layout(word)
    primitives = [block_word(block) for block in blocks]
    internal_des = sum(des(block) for block in primitives)
    internal_major = sum(maj(block) for block in primitives)
    start_major = sum(cuts[j] * des(block)
                      for j, block in enumerate(primitives))
    boundaries = negative_negative_boundary_positions(blocks, cuts)
    boundary_des = len(boundaries)
    boundary_major = sum(boundaries)
    reconstructed_des = internal_des + boundary_des
    reconstructed_major = internal_major + start_major + boundary_major
    direct_positions = descent_positions(word)
    require(reconstructed_des == len(direct_positions),
            (word, reconstructed_des, direct_positions))
    require(reconstructed_major == sum(direct_positions),
            (word, reconstructed_major, direct_positions))
    # A wrap descent occurs exactly when the first and last blocks are negative.
    wrap_expected = bool(blocks) and blocks[0][0] == blocks[-1][0] == "-"
    direct_wrap = bool(word) and word[-1] == "1" and word[0] == "0"
    require(wrap_expected == direct_wrap, (word, blocks, wrap_expected, direct_wrap))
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


def poly_add(left: list[int], right: list[int], scale: int = 1) -> list[int]:
    size = max(len(left), len(right))
    answer = [0] * size
    for i, value in enumerate(left):
        answer[i] += value
    for i, value in enumerate(right):
        answer[i] += scale * value
    while len(answer) > 1 and answer[-1] == 0:
        answer.pop()
    return answer


def poly_linear_combination(a: int, left: list[int], b: int,
                            right: list[int]) -> list[int]:
    size = max(len(left), len(right))
    answer = [0] * size
    for i, value in enumerate(left):
        answer[i] += a * value
    for i, value in enumerate(right):
        answer[i] += b * value
    while len(answer) > 1 and answer[-1] == 0:
        answer.pop()
    return answer


@lru_cache(maxsize=None, typed=True)
def sign_adjacency_polynomial(blocks: int) -> tuple[int, ...]:
    """N_r(y) from the cross-multiplied rational sign series.

    If S=sum_(r>=1)N_r(y)u^r, then
    (1-(1+y)u-(1-y)u^2)S=2u+(1-y)u^2.
    """
    require(type(blocks) is int and blocks >= 1, blocks)
    if blocks == 1:
        return (2,)
    if blocks == 2:
        return (3, 1)
    # N_r=(1+y)N_(r-1)+(1-y)N_(r-2).
    # Multiplication by y shifts the coefficient array by one.
    previous_previous = sign_adjacency_polynomial(blocks - 2)
    previous = sign_adjacency_polynomial(blocks - 1)
    size = max(len(previous) + 1, len(previous_previous) + 1)
    answer = [0] * size
    for a in range(size):
        value = 0
        if a < len(previous):
            value += previous[a]
        if 0 <= a - 1 < len(previous):
            value += previous[a - 1]
        if a < len(previous_previous):
            value += previous_previous[a]
        if 0 <= a - 1 < len(previous_previous):
            value -= previous_previous[a - 1]
        answer[a] = value
    while len(answer) > 1 and answer[-1] == 0:
        answer.pop()
    require(len(answer) == blocks and sum(answer) == 2 ** blocks,
            (blocks, answer))
    return tuple(answer)


@lru_cache(maxsize=None, typed=True)
def catalan_composition(n: int, blocks: int) -> int:
    """[x^n](x*C(x))^r, without the sign-sequence multiplicity."""
    validate_order(n)
    validate_order(blocks)
    if n == 0:
        return int(blocks == 0)
    if not 1 <= blocks <= n:
        return 0
    if blocks == 1:
        return catalan(n - 1)
    return sum(catalan(k - 1) * catalan_composition(n - k, blocks - 1)
               for k in range(1, n - blocks + 2))


def fibonacci(n: int) -> int:
    validate_order(n)
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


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
    """Post-construction necessary-endpoint audit; not a candidate definition.

    c_0<...<c_r are zero-return cuts and sigma_j are block signs.  The class is
      sum_j(phi(b_j)+c_(j-1)psi(b_j))
      + sum_(j<r)(theta(sigma_j,sigma_(j+1))
                  +c_j eta(sigma_j,sigma_(j+1))).
    phi,psi,theta,eta are fixed integer-valued functions; theta,eta read signs
    only.  Ordinary major belongs with phi=maj, psi=des, theta=0 and eta(--)=1.
    """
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
    # Order 1 gives phi(10)=0.  Put A=theta(-,+) and
    # B=psi(10)+eta(-,+).  The first two n>=2 equations are
    # 1+A+2B=0 and 4+A+4B=0, forcing the noninteger B=-3/2.
    # Over real coefficients they give A=2; at m=3 the required polynomial is 2,
    # not zero, so even real-valued relaxation cannot repair the class.
    A_after_two = 2
    twice_B_after_two = -3
    residual_at_three = 9 + A_after_two + 3 * twice_B_after_two
    require(residual_at_three == 2, residual_at_three)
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
    # The necessary-endpoint audit is deliberately last and cannot feed back.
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
        print("optimized mode is refused by the main witness entry point",
              file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written",
            "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok",
        "round": 163,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
