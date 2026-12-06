#!/usr/bin/env python3
"""Round 162: signed zero-return blocks and an additive-statistic obstruction.

The target-free construction uniquely splits a balanced binary word at every
return of its origin-anchored height to zero.  A positive primitive block is
1d0 and a negative primitive block is 0*complement(d)*1, where d is Dyck.
Consequently the block-count generating function is 1/(1-2*z*x*C(x)).

The isolated post-construction audit uses only the established necessary
endpoint values n^2 and 0.  It proves that no position-independent,
ambient-order-independent sum of arbitrary local block scores can be a
transported area partner.  No saved target file or solver is read.  Positional,
interblock-coupled, ambient-order-dependent, and non-additive statistics are
outside the obstruction.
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-zero-return-block-obstruction.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
Block = tuple[str, str]  # sign in {+,-}, ordinary Dyck interior


class VerificationError(ValueError):
    """A block decomposition, formula, audit, or witness check failed."""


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
    heights = height_profile(word)
    return tuple(i for i, height in enumerate(heights) if height == 0)


def block_half_length(block: Block) -> int:
    sign, dyck = block
    require(sign in {"+", "-"}, block)
    validate_dyck(dyck)
    return len(dyck) // 2 + 1


def make_block(sign: str, dyck: str) -> str:
    require(sign in {"+", "-"}, sign)
    validate_dyck(dyck)
    if sign == "+":
        return "1" + dyck + "0"
    return "0" + complement(dyck) + "1"


def block_word(block: Block) -> str:
    return make_block(*block)


def decode_primitive_block(word: str) -> Block:
    validate_balanced(word)
    require(bool(word), "the empty word is not a primitive block")
    returns = zero_return_positions(word)
    require(returns == (0, len(word)), (word, "not zero-return primitive"))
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


def signed_zero_return_decomposition(word: str) -> tuple[Block, ...]:
    validate_balanced(word)
    returns = zero_return_positions(word)
    answer = []
    for left, right in zip(returns, returns[1:]):
        answer.append(decode_primitive_block(word[left:right]))
    require(recompose(answer) == word, (word, answer))
    require(sum(block_half_length(block) for block in answer) == len(word) // 2,
            (word, answer))
    return tuple(answer)


def recompose(blocks: tuple[Block, ...] | list[Block]) -> str:
    require(type(blocks) in {tuple, list}, blocks)
    return "".join(block_word(block) for block in blocks)


def block_json(block: Block) -> list[object]:
    sign, dyck = block
    return [sign, block_half_length(block), dyck, make_block(sign, dyck)]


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


@lru_cache(maxsize=None)
def block_count_polynomial(n: int) -> tuple[int, ...]:
    """Coefficients of [z^r] in 1/(1-2*z*x*C(x)) through order n."""
    validate_order(n)
    if n == 0:
        return (1,)
    answer = [0] * (n + 1)
    for k in range(1, n + 1):
        weight = 2 * catalan(k - 1)
        for blocks, coefficient in enumerate(block_count_polynomial(n - k)):
            if coefficient:
                answer[blocks + 1] += weight * coefficient
    return tuple(answer)


def composition_coefficient(n: int, blocks: int) -> int:
    """2^r times the Catalan convolution over compositions of n into r parts."""
    validate_order(n)
    validate_order(blocks)
    if n == 0:
        return int(blocks == 0)
    if not 1 <= blocks <= n:
        return 0

    @lru_cache(maxsize=None)
    def convolution(remaining: int, parts: int) -> int:
        if parts == 1:
            return catalan(remaining - 1) if remaining >= 1 else 0
        return sum(catalan(k - 1) * convolution(remaining - k, parts - 1)
                   for k in range(1, remaining - parts + 2))

    return 2 ** blocks * convolution(n, blocks)


def polynomial_digest(coefficients: tuple[int, ...]) -> str:
    return hashlib.sha256(",".join(map(str, coefficients)).encode("ascii")).hexdigest()


def verify_order(n: int) -> dict:
    words = balanced_words(n)
    distribution: Counter[int] = Counter()
    records = hashlib.sha256()
    block_records = hashlib.sha256()
    positive = negative = total_blocks = 0
    for word in words:
        decomposition = signed_zero_return_decomposition(word)
        require(recompose(decomposition) == word, (n, word))
        require(zero_return_positions(word)[-1] == 2 * n, (n, word))
        distribution[len(decomposition)] += 1
        total_blocks += len(decomposition)
        digest_update(records, [word, [block_json(block)[:3]
                                       for block in decomposition]])
        for index, block in enumerate(decomposition):
            primitive = make_block(*block)
            require(decode_primitive_block(primitive) == block,
                    (n, word, index, block))
            require(zero_return_positions(primitive) == (0, len(primitive)),
                    (n, word, index, primitive))
            if block[0] == "+":
                positive += 1
            else:
                negative += 1
            digest_update(block_records, [word, index, block_json(block)])
    direct = tuple(distribution[r] for r in range(n + 1))
    recursive = block_count_polynomial(n)
    require(direct == recursive, (n, direct, recursive))
    composition = tuple(composition_coefficient(n, r) for r in range(n + 1))
    require(composition == direct, (n, composition, direct))
    require(sum(direct) == math.comb(2 * n, n), (n, direct))
    if n:
        require(direct[1] == 2 * catalan(n - 1) and direct[n] == 2 ** n,
                (n, direct))
    return {
        "order": n,
        "balanced_words_checked": len(words),
        "decomposition_roundtrips": len(words),
        "signed_primitive_blocks_checked": total_blocks,
        "positive_blocks_checked": positive,
        "negative_blocks_checked": negative,
        "encode_decode_roundtrips": total_blocks,
        "block_count_distribution": list(direct),
        "recursive_block_count_polynomial_matches": True,
        "catalan_composition_convolution_matches": True,
        "coefficient_sum_at_z_1": sum(direct),
        "central_binomial_coefficient": math.comb(2 * n, n),
        "block_count_polynomial_sha256": polynomial_digest(direct),
        "records_sha256": records.hexdigest(),
        "block_records_sha256": block_records.hexdigest(),
    }


def main_band_words(n: int) -> tuple[str, str]:
    validate_order(n)
    require(n >= 1, n)
    return "0" * n + "1" * n, "0" * (n - 1) + "1" * n + "0"


def verify_main_band_order(n: int) -> dict:
    zero, full = main_band_words(n)
    zero_blocks = signed_zero_return_decomposition(zero)
    full_blocks = signed_zero_return_decomposition(full)
    expected_zero = (("-", "1" * (n - 1) + "0" * (n - 1)),)
    previous_zero = "" if n == 1 else main_band_words(n - 1)[0]
    require(full == previous_zero + "10", (n, full, previous_zero))
    require(zero_blocks == expected_zero, (n, zero_blocks, expected_zero))
    expected_full = ((("+", ""),) if n == 1 else
                     signed_zero_return_decomposition(previous_zero) + (("+", ""),))
    require(full_blocks == expected_full, (n, full_blocks, expected_full))
    return {
        "order": n,
        "zero_balanced_word": zero,
        "full_balanced_word": full,
        "zero_blocks": [block_json(block) for block in zero_blocks],
        "full_blocks": [block_json(block) for block in full_blocks],
        "full_equals_previous_zero_then_positive_10": True,
    }


def isolated_endpoint_obstruction() -> dict:
    """Post-construction audit; this function does not define a candidate.

    The inputs are the previously proved necessary endpoint values, not a saved
    target file.  If S is a sum of fixed local block scores phi, then
    S(full_n)=S(zero_(n-1))+phi(10)=(n-1)^2+phi(10) for n>=2.
    """
    rows = []
    for n in range(1, FORMULA_MAX_ORDER + 1):
        band = verify_main_band_order(n)
        implied_phi_10 = 0 if n == 1 else -(n - 1) ** 2
        rows.append({
            "order": n,
            "required_zero_value": n * n,
            "required_full_value": 0,
            "zero_block_count": len(band["zero_blocks"]),
            "full_block_count": len(band["full_blocks"]),
            "full_additive_expression": (
                "phi(10)" if n == 1 else f"S(zero_{n - 1})+phi(10)"
            ),
            "implied_phi_10_from_full_endpoint": implied_phi_10,
        })
    zero_1, full_1 = main_band_words(1)
    _, full_2 = main_band_words(2)
    require((zero_1, full_1, full_2) == ("01", "10", "0110"),
            (zero_1, full_1, full_2))
    # Order 1 fixes phi(10)=0; order 2 would then force S(0110)=1, not 0.
    require(rows[0]["implied_phi_10_from_full_endpoint"] == 0 and
            rows[1]["implied_phi_10_from_full_endpoint"] == -1, rows[:2])
    return {
        "audit_phase": "post-construction isolated necessary-endpoint audit",
        "saved_target_file_read": False,
        "candidate_constructed": False,
        "class": (
            "S(empty)=0 and S(w)=sum_j phi(b_j), where phi is one fixed integer "
            "function of the complete signed primitive block, independent of "
            "its position and of the ambient order n"
        ),
        "necessary_conditions": [
            "S(zero_n)=n^2 for every n>=1",
            "S(full_n)=0 for every n>=1",
        ],
        "general_identity": (
            "full_n=zero_(n-1)10, hence S(full_n)=(n-1)^2+phi(10) for n>=2"
        ),
        "minimal_conflict": {
            "zero_1": zero_1,
            "full_1": full_1,
            "full_2": full_2,
            "order_1_forces": "S(01)=1 and phi(10)=S(10)=0",
            "additivity_forces_at_order_2": "S(0110)=S(01)+S(10)=1",
            "required_at_order_2": 0,
            "phi_10_values_required_by_orders_1_and_2": [0, -1],
        },
        "rows": rows,
        "conclusion": (
            "No statistic in this class, transported through the balanced-word "
            "bijection, can be an area partner."
        ),
        "does_not_exclude": [
            "statistics using block positions or interblock coupling",
            "statistics with explicit ambient-order dependence",
            "non-additive statistics on the original balanced word",
            "statistics defined directly on Type B paths without factoring "
            "through the balanced-word transport",
        ],
    }


def build_analysis() -> dict:
    orders = [verify_order(n) for n in range(EXHAUSTIVE_MAX_ORDER + 1)]
    band = [verify_main_band_order(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    # The audit is deliberately last and cannot feed any structural definition.
    audit = isolated_endpoint_obstruction()
    example_word = "101001"
    example = signed_zero_return_decomposition(example_word)
    require([make_block(*block) for block in example] == ["10", "10", "01"],
            example)
    return {
        "metadata": {
            "round": 162,
            "section": 168,
            "title": "signed zero-return blocks and additive endpoint obstruction",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Balanced-word cdes/maj refinement is explicitly reproduced in "
                "Alexandersson--Linusson--Potka--Uhlin, Refined Catalan and "
                "Narayana cyclic sieving, arXiv:2010.11157, Section 6.2, "
                "Lemma 43 and Proposition 44; it is not a new candidate here."
            ),
        },
        "definitions": {
            "height": "h_0=0; each 1 adds 1 and each 0 subtracts 1",
            "zero_return_split": "cut at every prefix height equal to zero",
            "positive_primitive_block": "1d0 with d Dyck and no interior zero return",
            "negative_primitive_block": "0*complement(d)*1 with d Dyck",
            "single_block_half_length_k_weight": "C_(k-1) for each sign",
            "block_count_generating_function": "B(x,z)=1/(1-2*z*x*C(x))",
            "at_z_1": "B(x,1)=1/sqrt(1-4*x)",
            "coefficient_formula": (
                "[x^n z^r]B=2^r*sum_(k_1+...+k_r=n) prod_j C_(k_j-1)"
            ),
        },
        "exhaustive_orders": orders,
        "main_band": {
            "formula_range": [1, FORMULA_MAX_ORDER],
            "orders_checked": len(band),
            "zero_word": "zero_n=0^n1^n",
            "full_word": "full_n=0^(n-1)1^n0",
            "identity": "full_n=zero_(n-1)10, with zero_0 empty",
            "rows": band,
        },
        "examples": {
            "mixed_sign_word": example_word,
            "mixed_sign_blocks": [block_json(block) for block in example],
            "signed_form_sequence": ["+10", "+10", "-01"],
        },
        "isolated_endpoint_obstruction": audit,
        "summary": {
            "exhaustive_order_range": [0, EXHAUSTIVE_MAX_ORDER],
            "balanced_words_checked": sum(row["balanced_words_checked"] for row in orders),
            "decomposition_roundtrips": sum(row["decomposition_roundtrips"] for row in orders),
            "signed_primitive_blocks_checked": sum(
                row["signed_primitive_blocks_checked"] for row in orders),
            "positive_blocks_checked": sum(row["positive_blocks_checked"] for row in orders),
            "negative_blocks_checked": sum(row["negative_blocks_checked"] for row in orders),
            "block_count_polynomials_checked": len(orders),
            "block_count_coefficients_checked": sum(
                len(row["block_count_distribution"]) for row in orders),
            "main_band_orders_checked": len(band),
            "additive_obstruction_orders_audited": len(audit["rows"]),
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "unique signed primitive zero-return decomposition",
                "Catalan block counts and the sequence generating function",
                "the main-band concatenation identity",
                "nonexistence of a fixed local block-additive transported partner",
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
                "Classical path decomposition is not claimed as external first "
                "discovery; no such novelty claim is made for the obstruction."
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
        "round": 162,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
