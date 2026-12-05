#!/usr/bin/env python3
"""Independent standard-library replay for round 156.

No typeb import, saved-target read, file write, solver, or floating point is
used.  Balanced words are recursively generated, Dyck words are obtained by
filtering, Dyck area uses one-position algebra, and all q-Catalan recurrences
use sparse dictionaries.  The committed witness is compared field by field and
byte by byte in canonical JSON serialization.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-cyclic-area-phase-split.json"
MAX_ORDER = 8
FORMULA_ORDER = 50
Sparse = dict[int, int]


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def serialized(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def digest(value: object) -> str:
    return hashlib.sha256(json.dumps(
        value, ensure_ascii=False, sort_keys=True,
        separators=(",", ":")).encode("utf-8")).hexdigest()


def validate(n: int, word: str | None = None) -> None:
    require(type(n) is int and n >= 1, n)
    if word is not None:
        require(type(word) is str and len(word) == 2 * n and
                set(word) <= {"0", "1"} and word.count("1") == n, (n, word))


def rotate(word: str, amount: int) -> str:
    require(bool(word), word)
    amount %= len(word)
    return word[-amount:] + word[:-amount] if amount else word


def heights(word: str) -> tuple[int, ...]:
    running = 0
    answer = [0]
    for letter in word:
        running += 1 if letter == "1" else -1
        answer.append(running)
    return tuple(answer)


def is_dyck(word: str) -> bool:
    h = heights(word)
    return h[-1] == 0 and min(h) >= 0


def cuts(word: str) -> tuple[int, ...]:
    h = heights(word)
    low = min(h)
    return tuple(i for i in range(len(word)) if h[i] == low)


def area_positions(dyck: str) -> int:
    require(is_dyck(dyck), dyck)
    # p_k is zero-based: h before the k-th up is 2(k-1)-p_k.
    return sum(2 * (k - 1) - position
               for k, position in enumerate(
                   (i for i, bit in enumerate(dyck) if bit == "1"), 1))


def area_scan(dyck: str) -> int:
    require(is_dyck(dyck), dyck)
    h = heights(dyck)
    return sum(h[i] for i, bit in enumerate(dyck) if bit == "1")


def returns(dyck: str) -> int:
    require(is_dyck(dyck), dyck)
    h = heights(dyck)
    return sum(value == 0 for value in h[1:])


def cyclic_area_independent(word: str) -> int:
    n = len(word) // 2
    validate(n, word)
    h = heights(word)
    one_height_sum = sum(
        2 * (k - 1) - position
        for k, position in enumerate(
            (i for i, bit in enumerate(word) if bit == "1"), 1))
    return one_height_sum - n * min(h)


def terms(word: str) -> tuple[tuple[int, int], ...]:
    n = len(word) // 2
    validate(n, word)
    legal_cuts = cuts(word)
    intrinsic = cyclic_area_independent(word)
    answer = []
    for cut in legal_cuts:
        dyck = rotate(word, -cut)
        area = area_positions(dyck)
        require(area == area_scan(dyck) == intrinsic, (word, cut))
        require(returns(dyck) == len(legal_cuts), (word, cut))
        answer.append((cut, area))
    return tuple(answer)


def balanced_words(n: int) -> list[str]:
    validate(n)
    answer = []

    def visit(prefix: str, ones: int, zeros: int) -> None:
        if len(prefix) == 2 * n:
            if ones == zeros == n:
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


def dyck_words(n: int) -> list[str]:
    answer = [word for word in balanced_words(n) if is_dyck(word)]
    require(len(answer) == math.comb(2 * n, n) // (n + 1), n)
    return answer


def sparse_add(left: Sparse, right: Sparse) -> Sparse:
    answer = dict(left)
    for degree, coefficient in right.items():
        value = answer.get(degree, 0) + coefficient
        if value:
            answer[degree] = value
        else:
            answer.pop(degree, None)
    return answer


def sparse_multiply(left: Sparse, right: Sparse) -> Sparse:
    answer: Sparse = {}
    for i, a in left.items():
        for j, b in right.items():
            degree = i + j
            answer[degree] = answer.get(degree, 0) + a * b
    return {degree: value for degree, value in answer.items() if value}


def sparse_shift(values: Sparse, amount: int) -> Sparse:
    return {degree + amount: coefficient
            for degree, coefficient in values.items()}


def dense(values: Sparse) -> tuple[int, ...]:
    if not values:
        return tuple()
    return tuple(values.get(degree, 0) for degree in range(max(values) + 1))


@lru_cache(maxsize=None)
def catalan_sparse(n: int) -> Sparse:
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return {0: 1}
    answer: Sparse = {}
    for k in range(1, n + 1):
        product = sparse_multiply(catalan_sparse(k - 1), catalan_sparse(n - k))
        answer = sparse_add(answer, sparse_shift(product, k - 1))
    return answer


@lru_cache(maxsize=None)
def joint_sparse(n: int) -> tuple[Sparse, ...]:
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ({0: 1},)
    rows: list[Sparse] = [{}]
    for r in range(1, n + 1):
        row: Sparse = {}
        for k in range(1, n - r + 2):
            product = sparse_multiply(
                catalan_sparse(k - 1), joint_sparse(n - k)[r - 1])
            row = sparse_add(row, sparse_shift(product, k - 1))
        rows.append(row)
    return tuple(rows)


def joint_dense(n: int) -> tuple[tuple[int, ...], ...]:
    return tuple(dense(row) for row in joint_sparse(n))


@lru_cache(maxsize=None)
def cyclic_polynomial(n: int) -> tuple[int, ...]:
    validate(n)
    result = [Fraction(0) for _ in range(n * (n - 1) // 2 + 1)]
    for r in range(1, n + 1):
        weight = Fraction(2 * n, r)
        for area, coefficient in joint_sparse(n)[r].items():
            result[area] += weight * coefficient
    require(all(value.denominator == 1 for value in result), n)
    answer = tuple(int(value) for value in result)
    require(answer[0] == 2 and answer[-1] == 2 * n, n)
    require(sum(answer) == math.comb(2 * n, n), n)
    return answer


def dense_sum_sparse(rows: tuple[Sparse, ...]) -> tuple[int, ...]:
    answer: Sparse = {}
    for row in rows[1:]:
        answer = sparse_add(answer, row)
    return dense(answer)


def extremal_words(n: int) -> tuple[set[str], set[str]]:
    zero = {rotate("10" * n, r) for r in range(2 * n)}
    maximum = {rotate("0" * n + "1" * n, r) for r in range(2 * n)}
    require(len(zero) == 2 and len(maximum) == 2 * n, n)
    return zero, maximum


def verify_order(n: int) -> dict:
    words = balanced_words(n)
    dycks = dyck_words(n)
    degree = n * (n - 1) // 2
    unmarked = [0] * (degree + 1)
    marked = [0] * (degree + 1)
    direct_rows = [[0] * (degree + 1) for _ in range(n + 1)]
    term_count = 0
    multi = 0
    for word in words:
        intrinsic = cyclic_area_independent(word)
        legal_terms = terms(word)
        require(all(area == intrinsic for _, area in legal_terms), word)
        unmarked[intrinsic] += 1
        marked[intrinsic] += len(legal_terms)
        term_count += len(legal_terms)
        multi += len(legal_terms) > 1
        shifted = tuple(sorted(((cut + 1) % (2 * n), area)
                               for cut, area in legal_terms))
        require(terms(rotate(word, 1)) == shifted, word)
        require(cyclic_area_independent(rotate(word, 1)) == intrinsic, word)
    for dyck in dycks:
        area = area_positions(dyck)
        require(area == area_scan(dyck), dyck)
        direct_rows[returns(dyck)][area] += 1
    expected_c = dense(catalan_sparse(n))
    expected_rows = joint_dense(n)
    expected_a = cyclic_polynomial(n)
    require(tuple(unmarked) == expected_a, n)
    require(tuple(marked) == tuple(2 * n * value for value in expected_c), n)
    for r in range(1, n + 1):
        require(tuple(direct_rows[r])[:len(expected_rows[r])] == expected_rows[r], (n, r))
        require(not any(direct_rows[r][len(expected_rows[r]):]), (n, r))
    zero, maximum = extremal_words(n)
    require({w for w in words if cyclic_area_independent(w) == 0} == zero, n)
    require({w for w in words if cyclic_area_independent(w) == degree} == maximum, n)
    return {
        "n": n,
        "balanced_words_checked": len(words),
        "dyck_words_checked": len(dycks),
        "marked_phase_terms_checked": term_count,
        "rotation_covariance_checks": len(words),
        "multi_cut_words": multi,
        "cyclic_area_polynomial": unmarked,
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
    joint_count = 0
    cyclic_count = 0
    for n in range(1, FORMULA_ORDER + 1):
        rows = joint_dense(n)
        ordinary = dense(catalan_sparse(n))
        cyclic = cyclic_polynomial(n)
        require(dense_sum_sparse(joint_sparse(n)) == ordinary, n)
        require(len(cyclic) == n * (n - 1) // 2 + 1, n)
        require(cyclic[0] == 2 and cyclic[-1] == 2 * n, n)
        require(sum(cyclic) == math.comb(2 * n, n), n)
        require(all(value >= 0 for value in cyclic), n)
        joint_count += sum(len(row) for row in rows[1:])
        cyclic_count += len(cyclic)
        records.append({
            "n": n,
            "area_return_polynomials_sha256": digest(rows),
            "cyclic_area_polynomial_sha256": digest(cyclic),
            "coefficient_sum": sum(cyclic),
            "degree": len(cyclic) - 1,
            "constant_coefficient": cyclic[0],
            "top_coefficient": cyclic[-1],
            "sum_over_returns_is_area_q_catalan": True,
            "coefficients_are_nonnegative_integers": True,
        })
    return {
        "orders_checked": FORMULA_ORDER,
        "joint_area_return_coefficients_checked": joint_count,
        "cyclic_area_coefficients_checked": cyclic_count,
        "records": records,
    }


def band_certificate() -> dict:
    records = []
    for n in range(2, FORMULA_ORDER + 1):
        for r in range(2 * n):
            word = rotate("0" * n + "1" * n, r)
            cut = (n + r) % (2 * n)
            require(cuts(word) == (cut,), (n, r))
            require(cyclic_area_independent(word) == n * (n - 1) // 2, (n, r))
            require(terms(word) == ((cut, n * (n - 1) // 2),), (n, r))
            records.append([n, r, word, cut])
    return {
        "orders_checked": FORMULA_ORDER - 1,
        "positions_checked": len(records),
        "records_sha256": digest(records),
        "formula": "P_(z_r)=q^(binom(n,2))*x^(n+r mod 2n)",
    }


def examples() -> dict:
    word = "110010"
    legal_cuts = cuts(word)
    rotations = [rotate(word, -cut) for cut in legal_cuts]
    areas = [area_positions(dyck) for dyck in rotations]
    require(legal_cuts == (0, 4), legal_cuts)
    require(rotations == ["110010", "101100"], rotations)
    require(areas == [1, 1], areas)
    zero, maximum = extremal_words(3)
    return {
        "nontrivial_equal_area_example": {
            "word": word,
            "minimum_cuts": list(legal_cuts),
            "legal_dyck_rotations": rotations,
            "ordinary_areas": areas,
            "cyclic_area": cyclic_area_independent(word),
            "return_counts": [returns(dyck) for dyck in rotations],
            "area_minimizing_cuts": list(legal_cuts),
            "area_maximizing_cuts": list(legal_cuts),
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
    exhaustive = [verify_order(n) for n in range(1, MAX_ORDER + 1)]
    formula = formula_certificate()
    band = band_certificate()
    summary = {
        "exhaustive_orders": MAX_ORDER,
        "balanced_words_checked": sum(row["balanced_words_checked"] for row in exhaustive),
        "dyck_words_checked": sum(row["dyck_words_checked"] for row in exhaustive),
        "marked_phase_terms_checked": sum(row["marked_phase_terms_checked"] for row in exhaustive),
        "rotation_covariance_checks": sum(row["rotation_covariance_checks"] for row in exhaustive),
        "multi_cut_words": sum(row["multi_cut_words"] for row in exhaustive),
        "formula_orders": formula["orders_checked"],
        "joint_area_return_coefficients_checked": formula["joint_area_return_coefficients_checked"],
        "cyclic_area_coefficients_checked": formula["cyclic_area_coefficients_checked"],
        "main_band_positions_checked": band["positions_checked"],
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
        "main_band_certificate": band,
        "examples": examples(),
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


def replay(path: str | Path = DEFAULT_WITNESS, expected_hash: str | None = None) -> dict:
    path = Path(path)
    raw_bytes = path.read_bytes()
    actual_hash = hashlib.sha256(raw_bytes).hexdigest()
    if expected_hash is not None:
        require(actual_hash == expected_hash,
                ("sha256 mismatch", actual_hash, expected_hash))
    raw = json.loads(raw_bytes)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field mismatch between witness and independent reconstruction")
    require(serialized(rebuilt) == raw_bytes,
            "byte mismatch in canonical serialization")
    return rebuilt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    result = replay(args.witness, args.sha256)
    raw = args.witness.read_bytes()
    print(json.dumps({"status": "ok", "round": 156,
                      "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                      "summary": result["summary"]},
                     ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
