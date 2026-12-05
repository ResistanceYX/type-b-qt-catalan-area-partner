#!/usr/bin/env python3
"""Round 156: cyclic area, phase splitting, and return-weighted enumeration.

The ordinary Dyck area is constant on all legal cycle-lemma rotations of a
balanced word.  Consequently the round-155 return-phase area polynomial splits
into a rotation-invariant cyclic-area power of q and a pure phase polynomial.
No area-ranked cut can select a canonical phase.  The return-weighted
enumeration is reproduced as published q-s Catalan input, not claimed as new.

This module never reads saved q,t targets, never calls a solver, and never
overwrites an existing witness.  Arbitrary-order proofs, finite enumeration,
and literature status are recorded separately in the JSON analysis.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-cyclic-area-phase-split.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
Polynomial = tuple[int, ...]
ReturnPolynomials = tuple[Polynomial, ...]


class VerificationError(ValueError):
    """A cyclic-area, return-enumeration, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def value_digest(value: object) -> str:
    return hashlib.sha256(json.dumps(
        value, ensure_ascii=False, sort_keys=True,
        separators=(",", ":")).encode("utf-8")).hexdigest()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_bits(n: int, word: str) -> None:
    validate_order(n)
    require(type(word) is str and len(word) == 2 * n and
            set(word) <= {"0", "1"} and word.count("1") == n, (n, word))


def rotate_right(word: str, amount: int = 1) -> str:
    require(bool(word), "empty rotation")
    amount %= len(word)
    return word[-amount:] + word[:-amount] if amount else word


def height_profile(word: str) -> tuple[int, ...]:
    height = 0
    result = [0]
    for bit in word:
        require(bit in {"0", "1"}, word)
        height += 1 if bit == "1" else -1
        result.append(height)
    return tuple(result)


def dyck_bits(word: str) -> bool:
    heights = height_profile(word)
    return heights[-1] == 0 and min(heights) >= 0


def minimum_cut_positions(word: str) -> tuple[int, ...]:
    size = len(word)
    require(size > 0 and size % 2 == 0 and word.count("1") == size // 2, word)
    heights = height_profile(word)
    minimum = min(heights)
    return tuple(position for position in range(size)
                 if heights[position] == minimum)


def dyck_area(word: str) -> int:
    """Sum the height immediately before every up step."""
    require(dyck_bits(word), word)
    height = 0
    area = 0
    for bit in word:
        if bit == "1":
            area += height
            height += 1
        else:
            height -= 1
    return area


def dyck_area_from_one_positions(word: str) -> int:
    require(dyck_bits(word), word)
    positions = [index + 1 for index, bit in enumerate(word) if bit == "1"]
    return sum(2 * k - 1 - position
               for k, position in enumerate(positions, 1))


def return_count(dyck_word: str) -> int:
    """Number of zero returns, including the final return but excluding 0."""
    require(dyck_bits(dyck_word), dyck_word)
    heights = height_profile(dyck_word)
    return sum(height == 0 for height in heights[1:])


def cyclic_area(word: str) -> int:
    """Intrinsic height formula: sum_{ones} h_i - n*min(h)."""
    n = len(word) // 2
    validate_bits(n, word)
    heights = height_profile(word)
    return sum(heights[index] for index, bit in enumerate(word)
               if bit == "1") - n * min(heights)


def return_phase_terms(word: str) -> tuple[tuple[int, int], ...]:
    n = len(word) // 2
    validate_bits(n, word)
    intrinsic = cyclic_area(word)
    cuts = minimum_cut_positions(word)
    terms = []
    for cut in cuts:
        dyck = rotate_right(word, -cut)
        area = dyck_area(dyck)
        require(area == dyck_area_from_one_positions(dyck), (word, cut))
        require(area == intrinsic, (word, cut, area, intrinsic))
        require(return_count(dyck) == len(cuts), (word, cut))
        terms.append((cut, area))
    return tuple(terms)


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


def dyck_words(n: int) -> list[str]:
    validate_order(n)
    answer = []

    def visit(prefix: str, ones: int, zeros: int, height: int) -> None:
        if len(prefix) == 2 * n:
            answer.append(prefix)
            return
        if ones < n:
            visit(prefix + "1", ones + 1, zeros, height + 1)
        if zeros < n and height > 0:
            visit(prefix + "0", ones, zeros + 1, height - 1)

    visit("", 0, 0, 0)
    answer.sort()
    require(len(answer) == math.comb(2 * n, n) // (n + 1), n)
    return answer


def polynomial_trim(values: list[int] | tuple[int, ...]) -> Polynomial:
    result = list(values)
    while len(result) > 1 and result[-1] == 0:
        result.pop()
    return tuple(result)


def polynomial_add(left: Polynomial, right: Polynomial) -> Polynomial:
    size = max(len(left), len(right))
    return polynomial_trim([
        (left[index] if index < len(left) else 0) +
        (right[index] if index < len(right) else 0)
        for index in range(size)
    ])


def polynomial_multiply(left: Polynomial, right: Polynomial) -> Polynomial:
    if not left or not right:
        return tuple()
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                if b:
                    result[i + j] += a * b
    return polynomial_trim(result)


def polynomial_shift(values: Polynomial, amount: int) -> Polynomial:
    require(amount >= 0, amount)
    if not values:
        return tuple()
    return polynomial_trim((0,) * amount + values)


@lru_cache(maxsize=None)
def area_q_catalan(n: int) -> Polynomial:
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return (1,)
    result: Polynomial = tuple()
    for k in range(1, n + 1):
        term = polynomial_shift(polynomial_multiply(
            area_q_catalan(k - 1), area_q_catalan(n - k)), k - 1)
        result = polynomial_add(result, term)
    require(result == polynomial_trim(result), n)
    return result


@lru_cache(maxsize=None)
def area_return_polynomials(n: int) -> ReturnPolynomials:
    """Rows G[n][r], where G[n][r] tracks area and exactly r returns."""
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ((1,),)
    rows: list[Polynomial] = [tuple()]
    for r in range(1, n + 1):
        row: Polynomial = tuple()
        for k in range(1, n - r + 2):
            previous = area_return_polynomials(n - k)[r - 1]
            term = polynomial_shift(polynomial_multiply(
                area_q_catalan(k - 1), previous), k - 1)
            row = polynomial_add(row, term)
        rows.append(row)
    return tuple(rows)


@lru_cache(maxsize=None)
def cyclic_area_q_polynomial(n: int) -> Polynomial:
    """2*n*sum_r G[n][r](q)/r, proved integral by the marked bijection."""
    validate_order(n)
    degree = n * (n - 1) // 2
    coefficients = [Fraction(0) for _ in range(degree + 1)]
    rows = area_return_polynomials(n)
    for r in range(1, n + 1):
        weight = Fraction(2 * n, r)
        for area, coefficient in enumerate(rows[r]):
            coefficients[area] += weight * coefficient
    require(all(value.denominator == 1 for value in coefficients), n)
    answer = tuple(int(value) for value in coefficients)
    require(sum(answer) == math.comb(2 * n, n), n)
    require(answer[0] == 2 and answer[-1] == 2 * n, n)
    return answer


def polynomial_sum(rows: ReturnPolynomials) -> Polynomial:
    result: Polynomial = tuple()
    for row in rows[1:]:
        result = polynomial_add(result, row)
    return result


def expected_extremal_words(n: int) -> tuple[set[str], set[str]]:
    validate_order(n)
    alternating = "10" * n
    zero_words = {rotate_right(alternating, r) for r in range(2 * n)}
    main = "0" * n + "1" * n
    maximum_words = {rotate_right(main, r) for r in range(2 * n)}
    require(len(zero_words) == 2 and len(maximum_words) == 2 * n, n)
    return zero_words, maximum_words


def verify_order(n: int) -> dict:
    validate_order(n)
    words = balanced_words(n)
    dycks = dyck_words(n)
    degree = n * (n - 1) // 2
    unmarked = [0] * (degree + 1)
    marked = [0] * (degree + 1)
    direct_rows = [[0] * (degree + 1) for _ in range(n + 1)]
    multi_cut_words = 0
    terms_checked = 0
    rotation_checks = 0
    for word in words:
        intrinsic = cyclic_area(word)
        cuts = minimum_cut_positions(word)
        terms = return_phase_terms(word)
        require(len(terms) == len(cuts), word)
        require(all(area == intrinsic for _, area in terms), word)
        unmarked[intrinsic] += 1
        marked[intrinsic] += len(cuts)
        multi_cut_words += len(cuts) > 1
        terms_checked += len(terms)
        rotated = rotate_right(word)
        require(cyclic_area(rotated) == intrinsic, word)
        shifted = tuple(sorted(((cut + 1) % (2 * n), area)
                               for cut, area in terms))
        require(return_phase_terms(rotated) == shifted, word)
        rotation_checks += 1
    for dyck in dycks:
        area = dyck_area(dyck)
        require(area == dyck_area_from_one_positions(dyck), dyck)
        direct_rows[return_count(dyck)][area] += 1
    expected_c = area_q_catalan(n)
    expected_rows = area_return_polynomials(n)
    expected_a = cyclic_area_q_polynomial(n)
    require(tuple(unmarked) == expected_a, n)
    require(len(marked) == len(expected_c), n)
    require(all(marked[area] == 2 * n * expected_c[area]
                for area in range(degree + 1)), n)
    require(all(tuple(direct_rows[r])[:len(expected_rows[r])] == expected_rows[r]
                and not any(direct_rows[r][len(expected_rows[r]):])
                for r in range(1, n + 1)), n)
    zero_words, maximum_words = expected_extremal_words(n)
    require({word for word in words if cyclic_area(word) == 0} == zero_words, n)
    require({word for word in words if cyclic_area(word) == degree}
            == maximum_words, n)
    return {
        "n": n,
        "balanced_words_checked": len(words),
        "dyck_words_checked": len(dycks),
        "marked_phase_terms_checked": terms_checked,
        "rotation_covariance_checks": rotation_checks,
        "multi_cut_words": multi_cut_words,
        "cyclic_area_polynomial": list(unmarked),
        "marked_area_polynomial": marked,
        "area_return_polynomials": [list(row) for row in expected_rows],
        "area_q_catalan": list(expected_c),
        "zero_area_words_exact": True,
        "maximum_area_main_band_exact": True,
        "all_legal_rotation_areas_equal": True,
        "return_count_equals_cut_count": True,
    }


def formula_certificate() -> dict:
    records = []
    joint_coefficients = 0
    cyclic_coefficients = 0
    for n in range(1, FORMULA_MAX_ORDER + 1):
        rows = area_return_polynomials(n)
        ordinary = area_q_catalan(n)
        cyclic = cyclic_area_q_polynomial(n)
        require(polynomial_sum(rows) == ordinary, n)
        require(len(cyclic) == n * (n - 1) // 2 + 1, n)
        require(all(value >= 0 for value in cyclic), n)
        require(cyclic[0] == 2 and cyclic[-1] == 2 * n, n)
        require(sum(cyclic) == math.comb(2 * n, n), n)
        joint_coefficients += sum(len(row) for row in rows[1:])
        cyclic_coefficients += len(cyclic)
        records.append({
            "n": n,
            "area_return_polynomials_sha256": value_digest(rows),
            "cyclic_area_polynomial_sha256": value_digest(cyclic),
            "coefficient_sum": sum(cyclic),
            "degree": len(cyclic) - 1,
            "constant_coefficient": cyclic[0],
            "top_coefficient": cyclic[-1],
            "sum_over_returns_is_area_q_catalan": True,
            "coefficients_are_nonnegative_integers": True,
        })
    return {
        "orders_checked": FORMULA_MAX_ORDER,
        "joint_area_return_coefficients_checked": joint_coefficients,
        "cyclic_area_coefficients_checked": cyclic_coefficients,
        "records": records,
    }


def main_band_certificate() -> dict:
    records = []
    positions = 0
    for n in range(2, FORMULA_MAX_ORDER + 1):
        base = "0" * n + "1" * n
        for r in range(2 * n):
            word = rotate_right(base, r)
            cut = (n + r) % (2 * n)
            require(minimum_cut_positions(word) == (cut,), (n, r))
            require(cyclic_area(word) == n * (n - 1) // 2, (n, r))
            require(return_phase_terms(word) == ((cut, n * (n - 1) // 2),),
                    (n, r))
            records.append([n, r, word, cut])
            positions += 1
    return {
        "orders_checked": FORMULA_MAX_ORDER - 1,
        "positions_checked": positions,
        "records_sha256": value_digest(records),
        "formula": "P_(z_r)=q^(binom(n,2))*x^(n+r mod 2n)",
    }


def detailed_examples() -> dict:
    word = "110010"
    cuts = minimum_cut_positions(word)
    rotations = [rotate_right(word, -cut) for cut in cuts]
    areas = [dyck_area(dyck) for dyck in rotations]
    require(cuts == (0, 4) and rotations == ["110010", "101100"], cuts)
    require(areas == [1, 1] and cyclic_area(word) == 1, areas)
    require([return_count(dyck) for dyck in rotations] == [2, 2], rotations)
    zero, maximum = expected_extremal_words(3)
    return {
        "nontrivial_equal_area_example": {
            "word": word,
            "minimum_cuts": list(cuts),
            "legal_dyck_rotations": rotations,
            "ordinary_areas": areas,
            "cyclic_area": cyclic_area(word),
            "return_counts": [return_count(dyck) for dyck in rotations],
            "area_minimizing_cuts": list(cuts),
            "area_maximizing_cuts": list(cuts),
        },
        "third_order_zero_area_words": sorted(zero),
        "third_order_maximum_area_main_band": sorted(maximum),
        "interpretation": (
            "Every legal cut has the same ordinary area; area ranking alone "
            "cannot select a canonical phase. Cyclic area is rotation "
            "invariant and is not an area partner."
        ),
    }


def build_analysis() -> dict:
    exhaustive = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formula = formula_certificate()
    main_band = main_band_certificate()
    examples = detailed_examples()
    summary = {
        "exhaustive_orders": EXHAUSTIVE_MAX_ORDER,
        "balanced_words_checked": sum(row["balanced_words_checked"]
                                      for row in exhaustive),
        "dyck_words_checked": sum(row["dyck_words_checked"] for row in exhaustive),
        "marked_phase_terms_checked": sum(row["marked_phase_terms_checked"]
                                          for row in exhaustive),
        "rotation_covariance_checks": sum(row["rotation_covariance_checks"]
                                          for row in exhaustive),
        "multi_cut_words": sum(row["multi_cut_words"] for row in exhaustive),
        "formula_orders": formula["orders_checked"],
        "joint_area_return_coefficients_checked":
            formula["joint_area_return_coefficients_checked"],
        "cyclic_area_coefficients_checked": formula["cyclic_area_coefficients_checked"],
        "main_band_positions_checked": main_band["positions_checked"],
        "target_file_read": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }
    return {
        "metadata": {
            "round": 156,
            "section": 162,
            "title": "循环面积、返回相位分解与面积选相障碍",
            "module": "src/typeb/transport/astb_cyclic_area_phase_split.py",
            "witness": "见证/运输/astb-cyclic-area-phase-split.json",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
            "literature_status": (
                "Cyclic area invariance and return-weighted enumeration are "
                "independent reproductions of published q-s Catalan input; "
                "the project-specific phase-splitting consequences are proved "
                "without a novelty claim for the classical input."
            ),
            "literature_reference": (
                "Gunter M. Schutz and Ali Zahra, Mixed order phase transition "
                "in a locally constrained exclusion process, arXiv:2509.14467"
            ),
        },
        "definitions": {
            "cyclic_area": "alpha_circ(w)=sum_{i:w_i=1}h_i-n*min(h)",
            "phase_polynomial": "Pi_w(x)=sum_{c in C(w)}x^c",
            "splitting": "P_w(x,q)=q^alpha_circ(w)*Pi_w(x)",
            "return_joint": "G_n(q,z)=sum_{d in D_n}q^alpha(d)z^r(d)",
            "unmarked_enumeration": (
                "A_n(q)=sum_w q^alpha_circ(w)=2n*sum_r G_(n,r)(q)/r"
            ),
        },
        "exhaustive_orders": exhaustive,
        "formula_certificate": formula,
        "main_band_certificate": main_band,
        "examples": examples,
        "summary": summary,
        "evidence_boundary": {
            "arbitrary_order_proved": [
                "All legal cycle-lemma rotations have the same ordinary Dyck area.",
                "The intrinsic cyclic-area formula and rotation invariance hold for every balanced word.",
                "The round-155 polynomial splits into cyclic area times pure phase.",
                "Area-minimizing and area-maximizing legal cut sets both equal C(w).",
                "The return-weighted enumeration and its first-return recurrence hold for every order.",
                "Zero-area words are the two alternating words; maximum-area words form the main band.",
            ],
            "finite_computation_only": [
                "Exhaustive balanced-word and Dyck-word census is limited to orders one through eight.",
                "Formula recurrence certificates through order fifty are not substitutes for the proofs.",
                "The stored main-band digest covers 2548 positions only.",
            ],
            "not_claimed": [
                "No natural integer scalarization of the phase polynomial is constructed.",
                "No natural area partner or actual individual second exponent is identified.",
                "No arbitrary-order saved target, complete target decomposition, or original problem solution is claimed.",
                "The published cyclic-area and q-s Catalan input is not claimed as a new external theorem.",
            ],
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw_bytes = path.read_bytes()
    raw = json.loads(raw_bytes)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field mismatch between witness and reconstruction")
    require(canonical_bytes(rebuilt) == raw_bytes,
            "byte mismatch in canonical serialization")
    return rebuilt


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def main() -> None:
    if not __debug__:
        raise SystemExit("optimized mode is refused; use ordinary python3")
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--verify", action="store_true")
    group.add_argument("--output", type=Path)
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    args = parser.parse_args()
    if args.output is not None:
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({"status": "written", "bytes": args.output.stat().st_size,
                          "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
                          "summary": result["summary"]},
                         ensure_ascii=False, sort_keys=True, indent=2))
        return
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({"status": "ok", "round": 156,
                      "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                      "summary": result["summary"]},
                     ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
