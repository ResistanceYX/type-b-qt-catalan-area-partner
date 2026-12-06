#!/usr/bin/env python3
"""Round 164: zero-return inversion pairing and bilinear length obstruction.

The target-free construction starts with ordinary 10-inversions I and
01-coinversions J on balanced binary words.  Across two zero-return blocks of
half-lengths k and ell, every ordered letter pair 00, 01, 10, 11 occurs exactly
k*ell times.  Hence I and J have the same nonlocal pair term X, while I-J is
block-additive.  Right rotation and principal-band formulas are proved from the
same pair census.

Only after those constructions does an isolated necessary-endpoint audit exclude
arbitrary local block scores plus every all-pairs interaction bilinear in the two
block half-lengths, with fixed coefficients depending on the two block signs.
No saved target file or solver is read.  Higher-degree, interior-reading,
triple-or-higher, ambient-order, and direct Type B path mechanisms are outside
the obstruction.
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
from typing import Callable

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-zero-return-inversion-pairing.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
SIGNS = ("+", "-")
PAIR_KEYS = tuple((left, right) for left in SIGNS for right in SIGNS)
Coefficients = dict[tuple[str, str], tuple[int, int, int, int]]
LocalScore = Callable[[str], int]


class VerificationError(ValueError):
    """A pair decomposition, formula, audit, or witness check failed."""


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


def validate_balanced(word: str) -> None:
    require(type(word) is str and len(word) % 2 == 0 and
            set(word) <= {"0", "1"}, word)
    require(word.count("1") == len(word) // 2, (word, "unbalanced"))


def height_profile(word: str) -> tuple[int, ...]:
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    heights = [0]
    for bit in word:
        heights.append(heights[-1] + (1 if bit == "1" else -1))
    return tuple(heights)


def zero_return_blocks(word: str) -> tuple[str, ...]:
    """Return primitive words, not Dyck interiors or rotational period blocks."""
    validate_balanced(word)
    cuts = tuple(i for i, height in enumerate(height_profile(word)) if height == 0)
    require(cuts[0] == 0 and cuts[-1] == len(word), (word, cuts))
    blocks = tuple(word[left:right] for left, right in zip(cuts, cuts[1:]))
    require("".join(blocks) == word, (word, blocks))
    for block in blocks:
        require(block and block[0] != block[-1], (word, block))
        interior = height_profile(block)[1:-1]
        if block[0] == "1":
            require(min(interior) > 0, (word, block))
        else:
            require(max(interior) < 0, (word, block))
    return blocks


def block_sign(block: str) -> str:
    require(type(block) is str and block and set(block) <= {"0", "1"}, block)
    require(zero_return_blocks(block) == (block,), (block, "not primitive"))
    return "+" if block[0] == "1" else "-"


def balanced_words(n: int) -> list[str]:
    """Position-combination enumeration; no Dyck legality is imposed."""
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


def right_rotate(word: str) -> str:
    validate_balanced(word)
    return word[-1:] + word[:-1] if word else word


def main_band_words(n: int) -> tuple[str, str]:
    require(type(n) is int and n >= 1, n)
    return "0" * n + "1" * n, "0" * (n - 1) + "1" * n + "0"


def inversion_pair(word: str) -> tuple[int, int]:
    """Definition replay: count all 10 and 01 pairs by their two positions."""
    validate_balanced(word)
    inversions = 0
    coinversions = 0
    for left in range(len(word)):
        for right in range(left + 1, len(word)):
            pair = word[left] + word[right]
            if pair == "10":
                inversions += 1
            elif pair == "01":
                coinversions += 1
    n = len(word) // 2
    require(inversions + coinversions == n * n, (word, inversions, coinversions))
    return inversions, coinversions


def local_inversion(block: str) -> int:
    return inversion_pair(block)[0]


def local_coinversion(block: str) -> int:
    return inversion_pair(block)[1]


def ordered_cross_pair_census(left: str, right: str) -> tuple[int, int, int, int]:
    """Enumerate 00, 01, 10, 11 with the first letter in left and second in right."""
    for block in (left, right):
        require(type(block) is str and set(block) <= {"0", "1"}, block)
    counts = Counter(a + b for a in left for b in right)
    return tuple(counts[pair] for pair in ("00", "01", "10", "11"))


def block_layout(word: str) -> tuple[tuple[str, ...], tuple[str, ...], tuple[int, ...]]:
    blocks = zero_return_blocks(word)
    signs = tuple("+" if block[0] == "1" else "-" for block in blocks)
    half_lengths = tuple(len(block) // 2 for block in blocks)
    require(sum(half_lengths) == len(word) // 2, (word, half_lengths))
    return blocks, signs, half_lengths


def inversion_decomposition(word: str) -> dict:
    """Direct and zero-return-reconstructed I, J, X and their exact identities."""
    blocks, signs, half_lengths = block_layout(word)
    direct_I, direct_J = inversion_pair(word)
    internal_I = sum(local_inversion(block) for block in blocks)
    internal_J = sum(local_coinversion(block) for block in blocks)
    pair_product = 0
    cross_letter_pairs = 0
    cross_block_pairs = 0
    for j in range(len(blocks)):
        for ell in range(j + 1, len(blocks)):
            product = half_lengths[j] * half_lengths[ell]
            census = ordered_cross_pair_census(blocks[j], blocks[ell])
            require(census == (product, product, product, product),
                    (word, j, ell, census, product))
            pair_product += product
            cross_letter_pairs += sum(census)
            cross_block_pairs += 1
    reconstructed_I = internal_I + pair_product
    reconstructed_J = internal_J + pair_product
    require(reconstructed_I == direct_I, (word, reconstructed_I, direct_I))
    require(reconstructed_J == direct_J, (word, reconstructed_J, direct_J))
    n = len(word) // 2
    squared_lengths = sum(k * k for k in half_lengths)
    require(2 * pair_product == n * n - squared_lengths,
            (word, pair_product, squared_lengths))
    require(direct_I - direct_J == internal_I - internal_J,
            (word, direct_I, direct_J, internal_I, internal_J))
    require(direct_I + direct_J == n * n, (word, direct_I, direct_J))
    return {
        "word": word,
        "blocks": list(blocks),
        "block_signs": "".join(signs),
        "half_lengths": list(half_lengths),
        "internal_I": internal_I,
        "internal_J": internal_J,
        "cross_length_product_X": pair_product,
        "squared_half_lengths_Q": squared_lengths,
        "I": direct_I,
        "J": direct_J,
        "I_minus_J": direct_I - direct_J,
        "internal_I_minus_internal_J": internal_I - internal_J,
        "cross_block_pairs_checked": cross_block_pairs,
        "cross_letter_pairs_checked": cross_letter_pairs,
    }


def validate_coefficients(coefficients: Coefficients) -> None:
    require(type(coefficients) is dict and set(coefficients) == set(PAIR_KEYS),
            coefficients)
    for key in PAIR_KEYS:
        values = coefficients[key]
        require(type(values) is tuple and len(values) == 4 and
                all(type(value) is int for value in values), (key, values))


def bilinear_statistic(word: str, local_score: LocalScore,
                       coefficients: Coefficients) -> int:
    """Arbitrary local block score plus sign-indexed bilinear all-pairs terms."""
    validate_coefficients(coefficients)
    blocks, signs, half_lengths = block_layout(word)
    value = 0
    for block in blocks:
        local = local_score(block)
        require(type(local) is int, (block, local))
        value += local
    for j in range(len(blocks)):
        for ell in range(j + 1, len(blocks)):
            A, B, C, D = coefficients[(signs[j], signs[ell])]
            kj, kl = half_lengths[j], half_lengths[ell]
            value += A + B * kj + C * kl + D * kj * kl
    return value


def product_coefficients() -> Coefficients:
    return {key: (0, 0, 0, 1) for key in PAIR_KEYS}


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


def poly_shift(poly: list[int], degree: int) -> list[int]:
    require(type(degree) is int and degree >= 0, degree)
    if poly == [0]:
        return [0]
    return [0] * degree + poly


def gaussian_binomial(total: int, ones: int) -> list[int]:
    """Integer q-Pascal DP for the ordinary binary-word inversion distribution."""
    validate_order(total)
    validate_order(ones)
    require(ones <= total, (total, ones))
    table: list[list[list[int]]] = [[[] for _ in range(ones + 1)]
                                   for _ in range(total + 1)]
    table[0][0] = [1]
    for m in range(1, total + 1):
        for k in range(min(m, ones) + 1):
            value = [0]
            if k:
                value = poly_add(value, table[m - 1][k - 1])
            if k <= m - 1:
                value = poly_add(value, poly_shift(table[m - 1][k], k))
            table[m][k] = value
    answer = table[total][ones]
    require(sum(answer) == math.comb(total, ones), (total, ones, answer))
    return answer


def verify_rotation_law(word: str) -> dict:
    validate_balanced(word)
    n = len(word) // 2
    rotated = right_rotate(word)
    if not word:
        require(rotated == "", word)
        return {"word": word, "rotated": rotated, "empty": True}
    before_I, before_J = inversion_pair(word)
    after_I, after_J = inversion_pair(rotated)
    increment = n * (2 * int(word[-1]) - 1)
    require(after_I - before_I == increment, (word, before_I, after_I, increment))
    require(after_J - before_J == -increment, (word, before_J, after_J, increment))
    require((after_I - after_J) - (before_I - before_J) == 2 * increment, word)
    return {
        "word": word,
        "rotated": rotated,
        "last_bit": word[-1],
        "I_increment": increment,
        "J_increment": -increment,
        "empty": False,
    }


def verify_order(n: int) -> dict:
    words = balanced_words(n)
    digest = hashlib.sha256()
    inversion_counts: Counter[int] = Counter()
    coinversion_counts: Counter[int] = Counter()
    blocks_checked = 0
    cross_block_pairs = 0
    cross_letter_pairs = 0
    rotation_checks = 0
    bilinear_membership_words = 0
    coefficients = product_coefficients()
    for word in words:
        row = inversion_decomposition(word)
        digest_update(digest, row)
        blocks_checked += len(row["blocks"])
        cross_block_pairs += row["cross_block_pairs_checked"]
        cross_letter_pairs += row["cross_letter_pairs_checked"]
        inversion_counts[row["I"]] += 1
        coinversion_counts[row["J"]] += 1
        verify_rotation_law(word)
        rotation_checks += 1
        require(bilinear_statistic(word, local_inversion, coefficients) == row["I"],
                (word, "inversion class membership"))
        require(bilinear_statistic(word, local_coinversion, coefficients) == row["J"],
                (word, "coinversion class membership"))
        bilinear_membership_words += 1
    size = n * n
    inversion_polynomial = [inversion_counts[d] for d in range(size + 1)]
    coinversion_polynomial = [coinversion_counts[d] for d in range(size + 1)]
    gaussian = gaussian_binomial(2 * n, n)
    require(inversion_polynomial == gaussian,
            (n, inversion_polynomial, gaussian))
    require(coinversion_polynomial == list(reversed(gaussian)),
            (n, coinversion_polynomial, gaussian))
    return {
        "order": n,
        "balanced_words": len(words),
        "primitive_blocks_checked": blocks_checked,
        "inversion_decompositions_checked": len(words),
        "cross_block_pairs_checked": cross_block_pairs,
        "ordered_cross_letter_pairs_checked": cross_letter_pairs,
        "rotation_law_checks": rotation_checks,
        "bilinear_membership_words_checked": bilinear_membership_words,
        "inversion_polynomial": inversion_polynomial,
        "coinversion_polynomial": coinversion_polynomial,
        "central_gaussian_polynomial_checked": True,
        "decomposition_sha256": digest.hexdigest(),
    }


def verify_main_band_order(n: int) -> dict:
    require(type(n) is int and n >= 1, n)
    zero, full = main_band_words(n)
    word = zero
    digest = hashlib.sha256()
    rows = []
    rotation_checks = 0
    for r in range(2 * n + 1):
        direct_I, direct_J = inversion_pair(word)
        formula_I = n * min(r, 2 * n - r)
        formula_J = n * n - formula_I
        require((direct_I, direct_J) == (formula_I, formula_J),
                (n, r, word, direct_I, direct_J, formula_I, formula_J))
        row = [r, direct_I, direct_J]
        rows.append(row)
        digest_update(digest, row)
        if r < 2 * n:
            nxt = right_rotate(word)
            next_I, next_J = inversion_pair(nxt)
            increment = n * (2 * int(word[-1]) - 1)
            require((next_I - direct_I, next_J - direct_J) ==
                    (increment, -increment), (n, r, word))
            rotation_checks += 1
            word = nxt
    require(word == zero, (n, word, zero))
    require(rows[0][:2] == [0, 0] and rows[0][2] == n * n, rows[0])
    require(full == main_band_words(n)[1], n)
    full_I, full_J = inversion_pair(full)
    require((full_I, full_J) == (n, n * (n - 1)), (n, full_I, full_J))
    require(full == ("0" * (n - 1) + "1" * (n - 1)) + "10", n)
    return {
        "order": n,
        "zero_word": zero,
        "full_word": full,
        "zero_I_J": [0, n * n],
        "full_I_J": [full_I, full_J],
        "zero_I_minus_J": -n * n,
        "full_I_minus_J": full_I - full_J,
        "full_rotation_index": 2 * n - 1,
        "full_equals_previous_zero_then_positive_10": True,
        "orbit_terms_checked": len(rows),
        "rotation_steps_checked": rotation_checks,
        "orbit_sha256": digest.hexdigest(),
    }


def isolated_bilinear_length_obstruction() -> dict:
    """Post-construction endpoint audit; this function does not define a candidate.

    For signs eps,eta, fixed integers A,B,C,D give the all-pairs interaction
      A_(eps,eta)+B_(eps,eta)k_j+C_(eps,eta)k_l+D_(eps,eta)k_j*k_l.
    The local score phi may read each complete primitive block.  The audit uses
    only the previously established necessary values n^2 at zero_n and 0 at full_n.
    """
    rows = []
    for n in range(1, FORMULA_MAX_ORDER + 1):
        zero, full = main_band_words(n)
        blocks, signs, lengths = block_layout(full)
        m = n - 1
        if n == 1:
            require((blocks, signs, lengths) == (("10",), ("+",), (1,)), n)
            expression = "phi(10)"
        else:
            require(signs == ("-", "+") and lengths == (m, 1) and
                    blocks == (main_band_words(m)[0], "10"), (n, blocks, signs))
            expression = "m^2+U+V*m, where m=n-1"
        rows.append({
            "order": n,
            "m_equals_n_minus_1": m,
            "zero_word": zero,
            "full_word": full,
            "required_zero_value": n * n,
            "required_full_value": 0,
            "full_block_signs": "".join(signs),
            "full_expression": expression,
        })
    # S(zero_n)=n^2 forces phi(zero_n)=n^2.  S(full_1)=0 forces phi(10)=0.
    # Put U=A_(-,+)+C_(-,+) and V=B_(-,+)+D_(-,+).  For every m>=1,
    # 0=S(full_(m+1))=m^2+U+V*m.  The first two equations force U=2,V=-3;
    # the next left side is 2.  The second difference at m=2 is also exactly 2.
    required_U = 2
    required_V = -3
    residual_at_three = 9 + required_U + required_V * 3
    second_difference = residual_at_three - 2 * (4 + required_U + required_V * 2) + \
        (1 + required_U + required_V)
    require(residual_at_three == 2 and second_difference == 2,
            (residual_at_three, second_difference))
    zero_1, full_1 = main_band_words(1)
    zero_2, full_2 = main_band_words(2)
    zero_3, full_3 = main_band_words(3)
    zero_4, full_4 = main_band_words(4)
    require((zero_1, full_1, full_2, full_3, full_4) ==
            ("01", "10", "0110", "001110", "00011110"),
            (zero_1, full_1, full_2, full_3, full_4))
    return {
        "audit_phase": "post-construction isolated necessary-endpoint audit",
        "saved_target_file_read": False,
        "candidate_constructed": False,
        "class": (
            "S(empty)=0; S(w)=sum_j phi(b_j)+sum_(j<l)("
            "A_(sigma_j,sigma_l)+B_(sigma_j,sigma_l)k_j+"
            "C_(sigma_j,sigma_l)k_l+D_(sigma_j,sigma_l)k_j*k_l); "
            "phi is a fixed integer function of each complete primitive block; "
            "A,B,C,D are fixed integer functions of the ordered pair of signs"
        ),
        "ordinary_inversion_membership": (
            "phi(b)=I(b), A=B=C=0 and D=1 for every ordered sign pair"
        ),
        "ordinary_coinversion_membership": (
            "phi(b)=J(b), A=B=C=0 and D=1 for every ordered sign pair"
        ),
        "necessary_conditions": [
            "S(zero_n)=n^2 for every n>=1",
            "S(full_n)=0 for every n>=1",
        ],
        "general_identity": (
            "Order 1 forces phi(10)=0.  With U=A_(-,+)+C_(-,+) and "
            "V=B_(-,+)+D_(-,+), every m=n-1>=1 forces m^2+U+V*m=0"
        ),
        "minimal_conflict": {
            "zero_1": zero_1,
            "zero_2": zero_2,
            "zero_3": zero_3,
            "zero_4": zero_4,
            "full_1": full_1,
            "full_2": full_2,
            "full_3": full_3,
            "full_4": full_4,
            "first_two_equations": ["1+U+V=0", "4+U+2*V=0"],
            "U_required_by_first_two_equations": required_U,
            "V_required_by_first_two_equations": required_V,
            "residual_at_m_3": residual_at_three,
            "second_difference_at_m_2": second_difference,
            "minimal_explicit_failure_order": 4,
            "real_relaxation_also_fails": True,
        },
        "rows": rows,
        "conclusion": (
            "No statistic in this all-pairs sign-indexed bilinear block-half-length "
            "class, transported through the balanced-word bijection, can be an area partner."
        ),
        "does_not_exclude": [
            "pair interactions reading full block interiors or using higher-degree length terms",
            "triple-or-higher interactions, block-position weights, or explicit ambient-order dependence",
            "other non-additive statistics on the original balanced word outside this class",
            "statistics defined directly on Type B paths without balanced-word transport",
        ],
    }


def build_analysis() -> dict:
    orders = [verify_order(n) for n in range(EXHAUSTIVE_MAX_ORDER + 1)]
    band = [verify_main_band_order(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    # The necessary-endpoint audit is deliberately last and cannot feed back.
    audit = isolated_bilinear_length_obstruction()
    examples = [inversion_decomposition(word)
                for word in ("101001", "0101", "0110", "00011110")]
    require([(row["I"], row["J"], row["cross_length_product_X"])
             for row in examples] == [(5, 4, 3), (1, 3, 1), (2, 2, 1), (4, 12, 3)],
            examples)
    require([row["block_signs"] for row in examples] == ["++-", "--", "-+", "-+"],
            examples)
    return {
        "metadata": {
            "round": 164,
            "section": 170,
            "title": "zero-return inversion pairing and bilinear length obstruction",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Ordinary binary-word inversions and their Gaussian binomial "
                "distribution are classical; one explicit reference is Guo-Niu Han, "
                "The q-Series in Combinatorics; Permutation Statistics, Proposition "
                "4.2, https://irma.math.unistra.fr/~guoniu/papers/p56lectnotes2.pdf. "
                "No external first-discovery claim is made for the zero-return pair "
                "decomposition, its rotation consequences, or the obstruction."
            ),
        },
        "definitions": {
            "I": "number of position pairs i<j with w_i*w_j=10",
            "J": "number of position pairs i<j with w_i*w_j=01",
            "zero_return_blocks": "primitive blocks cut at every return of height to zero",
            "half_length": "k_j=|b_j|/2; each block has k_j zeros and k_j ones",
            "cross_pair_census": (
                "for j<l, each of 00,01,10,11 with the first letter in block j "
                "and second in block l occurs k_j*k_l times"
            ),
            "X": "X(w)=sum_(j<l)k_j*k_l",
            "I_decomposition": "I(w)=sum_j I(b_j)+X(w)",
            "J_decomposition": "J(w)=sum_j J(b_j)+X(w)",
            "sum_identity": "I(w)+J(w)=n^2",
            "difference_additivity": "I(w)-J(w)=sum_j (I(b_j)-J(b_j))",
            "quadratic_length_identity": (
                "2*X(w)=n^2-sum_j k_j^2 and I(w)+J(w)=sum_j k_j^2+2*X(w)"
            ),
            "right_rotation_law": (
                "I(Rw)=I(w)+n*(2*w_last-1); J(Rw)=J(w)-n*(2*w_last-1)"
            ),
            "main_band": (
                "for z_r=R^r(0^n*1^n), 0<=r<=2n, I(z_r)=n*min(r,2*n-r) "
                "and J(z_r)=n^2-I(z_r)"
            ),
            "bilinear_pair_class": (
                "sum_j phi(b_j)+sum_(j<l)(A_(signs)+B_(signs)k_j+"
                "C_(signs)k_l+D_(signs)k_j*k_l), with fixed coefficients"
            ),
        },
        "exhaustive_orders": orders,
        "main_band_inversion": {
            "formula_range": [1, FORMULA_MAX_ORDER],
            "orders_checked": len(band),
            "zero_values": "I=0, J=n^2, I-J=-n^2",
            "full_values": "I=n, J=n*(n-1), I-J=2*n-n^2",
            "rows": band,
        },
        "examples": examples,
        "isolated_bilinear_length_obstruction": audit,
        "summary": {
            "exhaustive_order_range": [0, EXHAUSTIVE_MAX_ORDER],
            "balanced_words_checked": sum(row["balanced_words"] for row in orders),
            "inversion_decompositions_checked": sum(
                row["inversion_decompositions_checked"] for row in orders),
            "primitive_blocks_checked": sum(
                row["primitive_blocks_checked"] for row in orders),
            "cross_block_pairs_checked": sum(
                row["cross_block_pairs_checked"] for row in orders),
            "ordered_cross_letter_pairs_checked": sum(
                row["ordered_cross_letter_pairs_checked"] for row in orders),
            "rotation_law_checks": sum(row["rotation_law_checks"] for row in orders),
            "bilinear_membership_words_checked": sum(
                row["bilinear_membership_words_checked"] for row in orders),
            "central_gaussian_polynomials_checked": len(orders),
            "main_band_orders_checked": len(band),
            "main_band_orbit_terms_checked": sum(
                row["orbit_terms_checked"] for row in band),
            "bilinear_obstruction_orders_audited": len(audit["rows"]),
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "exact zero-return pair decompositions of I and J",
                "block-additivity of I-J and the identities I+J=n^2 and 2X=n^2-Q",
                "right-rotation law and principal-band I,J formulas",
                "nonexistence of an all-pairs sign-indexed bilinear half-length partner",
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
                "Classical inversions, coinversions, and Gaussian binomial inputs "
                "are not claimed as external first discoveries; no such claim is "
                "made for their present zero-return refinement or the obstruction."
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
        "round": 164,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
