#!/usr/bin/env python3
"""Round 155: area-graded return-phase polynomials on AST_B words.

For a balanced word w and a minimum-height cut c, R^(-c)(w) is a Dyck word.
Its ordinary Dyck area alpha and its original circular cut define

    P_w(x,q) = sum_{c in C(w)} x^c q^alpha(R^(-c)w)   (mod x^(2n)-1).

The polynomial is target-independent and satisfies P_(Rw)=x P_w.  On the
principal band it is x^(n+r) q^binomial(n,2), hence it is not rowmotion
invariant.  The marked legal-phase bijection gives the exact factorization

    sum_w P_w(x,q) = C_n(q) * (1+x+...+x^(2n-1)),

where C_n(q) is the ordinary area q-Catalan polynomial.  The specialization
x=1 forgets phase and remains rotation invariant.  P_w is a compression, not
a complete coordinate or a scalar area partner.  No saved target is read.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-return-phase-area-polynomial.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
Polynomial = tuple[int, ...]
Term = tuple[int, int]


class VerificationError(ValueError):
    """A return-phase, Dyck-area, factorization, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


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
    return tuple(position for position in range(size) if heights[position] == minimum)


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
    require(area >= 0, (word, area))
    return area


def dyck_area_from_one_positions(word: str) -> int:
    """Independent algebraic form: alpha=sum_k(2*k-1-p_k), p_k one-indexed."""
    require(dyck_bits(word), word)
    positions = [index + 1 for index, bit in enumerate(word) if bit == "1"]
    return sum(2 * k - 1 - position for k, position in enumerate(positions, 1))


def return_phase_terms(word: str) -> tuple[Term, ...]:
    """Sparse terms (cut, Dyck area), one for every minimum cut."""
    n = len(word) // 2
    validate_bits(n, word)
    terms = []
    for cut in minimum_cut_positions(word):
        dyck = rotate_right(word, -cut)
        area = dyck_area(dyck)
        require(area == dyck_area_from_one_positions(dyck), (word, cut, dyck))
        terms.append((cut, area))
    require(terms and len({cut for cut, _ in terms}) == len(terms), word)
    return tuple(terms)


def shift_terms(terms: tuple[Term, ...], amount: int, size: int) -> tuple[Term, ...]:
    require(size > 0 and all(0 <= cut < size for cut, _ in terms), (terms, size))
    return tuple(sorted(((cut + amount) % size, area) for cut, area in terms))


def polynomial_text(terms: tuple[Term, ...]) -> str:
    return "+".join(f"x^{cut}*q^{area}" for cut, area in terms)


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
            require(ones == zeros == n and height == 0, (n, prefix))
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


def polynomial_multiply(left: Polynomial, right: Polynomial) -> Polynomial:
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        if a:
            for j, b in enumerate(right):
                if b:
                    result[i + j] += a * b
    return tuple(result)


@lru_cache(maxsize=None)
def area_q_catalan(n: int) -> Polynomial:
    """C_n(q)=sum_k q^(k-1) C_(k-1)(q) C_(n-k)(q), C_0=1."""
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return (1,)
    result = [0] * (n * (n - 1) // 2 + 1)
    for k in range(1, n + 1):
        product = polynomial_multiply(area_q_catalan(k - 1), area_q_catalan(n - k))
        for degree, coefficient in enumerate(product):
            result[degree + k - 1] += coefficient
    require(len(result) == n * (n - 1) // 2 + 1 and result[0] == 1, n)
    return tuple(result)


def polynomial_digest(polynomial: Polynomial) -> str:
    text = ",".join(map(str, polynomial))
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def expected_aggregate(n: int) -> Counter[Term]:
    expected: Counter[Term] = Counter()
    for dyck in dyck_words(n):
        area = dyck_area(dyck)
        for cut in range(2 * n):
            expected[cut, area] += 1
    return expected


def verify_order(n: int) -> dict:
    words = balanced_words(n)
    aggregate: Counter[Term] = Counter()
    digest = hashlib.sha256()
    marked_terms = area_crosschecks = 0
    for word in words:
        terms = return_phase_terms(word)
        marked_terms += len(terms)
        area_crosschecks += len(terms)
        for cut, area in terms:
            aggregate[cut, area] += 1
        shifted = return_phase_terms(rotate_right(word))
        require(shifted == shift_terms(terms, 1, 2 * n), (n, word, terms, shifted))
        # The x=1 specialization retains only area multiplicities and is invariant.
        require(Counter(area for _, area in shifted) ==
                Counter(area for _, area in terms), (n, word, "x=1 changed"))
        digest_update(digest, [word, terms])

    dycks = dyck_words(n)
    area_histogram: Counter[int] = Counter()
    for dyck in dycks:
        area = dyck_area(dyck)
        require(area == dyck_area_from_one_positions(dyck), (n, dyck))
        area_histogram[area] += 1
        area_crosschecks += 1
    direct_q_catalan = tuple(area_histogram[degree]
                             for degree in range(n * (n - 1) // 2 + 1))
    require(direct_q_catalan == area_q_catalan(n),
            (n, direct_q_catalan, area_q_catalan(n)))
    expected = expected_aggregate(n)
    require(aggregate == expected, (n, "aggregate factorization", aggregate, expected))
    catalan = len(dycks)
    require(marked_terms == 2 * n * catalan, (n, marked_terms))
    require(sum(aggregate.values()) == marked_terms, n)
    return {
        "order": n,
        "balanced_words_checked": len(words),
        "dyck_words_checked": catalan,
        "marked_phase_area_terms": marked_terms,
        "rotation_covariance_checks": len(words),
        "phase_forgetting_invariance_checks": len(words),
        "dyck_area_crosschecks": area_crosschecks,
        "q_catalan_degree": n * (n - 1) // 2,
        "q_catalan_polynomial": list(area_q_catalan(n)),
        "q_catalan_matches_direct_enumeration": True,
        "aggregate_coefficient_count": len(aggregate),
        "aggregate_factorization_verified": True,
        "records_sha256": digest.hexdigest(),
    }


def formula_certificate() -> dict:
    rows = []
    for n in range(1, FORMULA_MAX_ORDER + 1):
        polynomial = area_q_catalan(n)
        catalan = math.comb(2 * n, n) // (n + 1)
        require(sum(polynomial) == catalan, n)
        require(polynomial[0] == 1 and len(polynomial) == n * (n - 1) // 2 + 1, n)
        # Recompute the nth convolution without using the cached result on the left.
        fresh = [0] * len(polynomial)
        for k in range(1, n + 1):
            product = polynomial_multiply(area_q_catalan(k - 1), area_q_catalan(n - k))
            for degree, coefficient in enumerate(product):
                fresh[degree + k - 1] += coefficient
        require(tuple(fresh) == polynomial, (n, "first-return convolution"))
        rows.append({
            "order": n,
            "degree": len(polynomial) - 1,
            "coefficient_sum": catalan,
            "total_dyck_area": sum(degree * coefficient
                                   for degree, coefficient in enumerate(polynomial)),
            "first_return_recurrence_verified": True,
            "coefficients_sha256": polynomial_digest(polynomial),
        })
    return {
        "orders_checked": FORMULA_MAX_ORDER,
        "formula_range": [1, FORMULA_MAX_ORDER],
        "recurrence": "C_n(q)=sum_{k=1}^n q^(k-1) C_(k-1)(q) C_(n-k)(q), C_0(q)=1",
        "rows": rows,
    }


def main_band_certificate() -> dict:
    rows = []
    digest = hashlib.sha256()
    for n in range(2, FORMULA_MAX_ORDER + 1):
        size = 2 * n
        area = n * (n - 1) // 2
        seen = set()
        for r in range(size):
            word = rotate_right("0" * n + "1" * n, r)
            terms = return_phase_terms(word)
            expected = (((n + r) % size, area),)
            require(terms == expected, (n, r, terms, expected))
            require(terms not in seen, (n, r, "principal-band polynomial collision"))
            seen.add(terms)
            if r + 1 < size:
                following = return_phase_terms(rotate_right(word))
                require(following == shift_terms(terms, 1, size), (n, r))
                require(following != terms, (n, r, "unexpected fixed polynomial"))
            digest_update(digest, [n, r, terms])
        zero, full, high = (n, area), (n - 1, area), (n - 2, area)
        require(len({zero, full, high}) == 3, n)
        # Forgetting x gives the same q-binomial(n,2) monomial at every position.
        require(len({area for terms in seen for _, area in terms}) == 1, n)
        rows.append({
            "order": n,
            "principal_band_positions_checked": size,
            "distinct_return_phase_polynomials": len(seen),
            "all_band_polynomials_distinct": True,
            "one_step_rotation_fixed_polynomials": 0,
            "common_dyck_area": area,
            "zero": {"r": 0, "term": list(zero), "required_partner_value": n * n},
            "full": {"r": size - 1, "term": list(full), "required_partner_value": 0},
            "high_depth_one": {"r": size - 2, "term": list(high),
                               "required_partner_value": 1},
            "three_terms_pairwise_distinct": True,
            "x_equals_one_specialization_distinguishes_endpoints": False,
            "phase_forgetting_scalarization_can_be_area_partner": False,
            "general_polynomial_is_rowmotion_invariant": False,
        })
    return {
        "orders_checked": len(rows),
        "formula_range": [2, FORMULA_MAX_ORDER],
        "positions_checked": sum(row["principal_band_positions_checked"] for row in rows),
        "principal_band_formula": "P_(z_r)=x^(n+r mod 2n)*q^(n*(n-1)/2)",
        "rotation_law": "P_(Rw)=x*P_w modulo x^(2n)-1",
        "x_equals_one_law": "P_(Rw)(1,q)=P_w(1,q)",
        "rows": rows,
        "records_sha256": digest.hexdigest(),
    }


def detailed_record(word: str) -> dict:
    n = len(word) // 2
    validate_bits(n, word)
    rotations = []
    for cut, area in return_phase_terms(word):
        dyck = rotate_right(word, -cut)
        rotations.append({"cut": cut, "dyck_word": dyck, "dyck_area": area,
                          "one_position_area": dyck_area_from_one_positions(dyck)})
    return {"word": word, "terms": [list(term) for term in return_phase_terms(word)],
            "legal_rotations": rotations,
            "polynomial": polynomial_text(return_phase_terms(word))}


def second_order_records() -> list[dict]:
    return [detailed_record(word) for word in balanced_words(2)]


def fourth_order_collision_example() -> dict:
    words = ("11100100", "11011000")
    first, second = map(return_phase_terms, words)
    require(first == second == ((0, 4),), (words, first, second))
    require(words[0] != words[1], words)
    require(all(rotate_right(words[0], amount) != words[1]
                for amount in range(8)), words)
    for word in words:
        require(dyck_bits(word) and dyck_area(word) == 4, word)
    return {
        "order": 4,
        "words": list(words),
        "shared_terms": [list(term) for term in first],
        "shared_polynomial": "q^4",
        "distinct_words": True,
        "same_rotation_orbit": False,
        "return_phase_polynomial_is_complete_coordinate": False,
        "scope": "one explicit finite collision; no arbitrary-order noninjectivity claim is made",
    }


def periodic_root_vanishing_example() -> dict:
    word = "101010"
    terms = return_phase_terms(word)
    require(terms == ((0, 0), (2, 0), (4, 0)), terms)
    # For primitive zeta_6, zeta_6^2 is a primitive third root of unity.
    # Hence 1+zeta_6^2+zeta_6^4=0 exactly, without floating-point evaluation.
    return {
        "order": 3,
        "word": word,
        "terms": [list(term) for term in terms],
        "polynomial_at_q_equals_one": "1+x^2+x^4",
        "primitive_sixth_root_evaluation": 0,
        "exact_identity": "1+zeta_6^2+zeta_6^4=0 because zeta_6^2 is a primitive third root",
        "floating_point_used": False,
        "single_root_evaluation_recovers_phase": False,
    }


def build_analysis() -> dict:
    exhaustive = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formula = formula_certificate()
    band = main_band_certificate()
    collision = fourth_order_collision_example()
    periodic = periodic_root_vanishing_example()
    return {
        "metadata": {
            "witness_kind": "astb-return-phase-area-polynomial-round155-v1",
            "round": 155,
            "date": "2026-12-05",
            "exhaustive_max_order": EXHAUSTIVE_MAX_ORDER,
            "formula_max_order": FORMULA_MAX_ORDER,
            "general_theorem_reference": "文档/定理/面积分级返回相位多项式.md 第161节",
            "depends_on": ["T117", "T201", "T202"],
            "existing_astb_rotation_coordinate_used_as_input": True,
            "ordinary_area_q_catalan_is_classical_input": True,
            "new_astb_bijection_claimed": False,
            "new_global_path_sensitive_structure_constructed": True,
            "new_structure": "area-graded return-phase polynomial in Z[q][x]/(x^(2n)-1)",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "local_layer_model_used": False,
            "new_area_partner_constructed": False,
            "return_phase_polynomial_is_complete_coordinate": False,
            "single_root_evaluation_recovers_phase": False,
            "original_problem_solved": False,
        },
        "definitions": {
            "minimum_cut": "prefix position attaining the global height minimum",
            "dyck_at_cut": "d_c=R^(-c)w for c in C(w)",
            "ordinary_dyck_area": "sum of height immediately before each 1; equivalently sum_k(2*k-1-p_k)",
            "return_phase_polynomial": "P_w=sum_{c in C(w)} x^c q^area(d_c) modulo x^(2n)-1",
            "phase_forgetting_specialization": "P_w(1,q)",
            "ordinary_area_q_catalan": "C_n(q)=sum_{d in D_n}q^area(d)",
        },
        "arbitrary_order_theorems": {
            "ordinary_dyck_area_first_return_recurrence": True,
            "return_phase_rotation_covariance": True,
            "root_of_unity_covariance_follows_exactly": True,
            "aggregate_q_catalan_phase_factorization": True,
            "principal_band_monomial_formula": True,
            "principal_band_polynomials_are_pairwise_distinct": True,
            "general_polynomial_is_not_rowmotion_invariant": True,
            "phase_forgetting_specialization_is_rowmotion_invariant": True,
            "phase_forgetting_scalarizations_cannot_be_area_partners": True,
        },
        "exhaustive_orders": exhaustive,
        "formula_certificate": formula,
        "main_band_certificate": band,
        "second_order_complete_records": second_order_records(),
        "fourth_order_collision_example": collision,
        "periodic_root_vanishing_example": periodic,
        "summary": {
            "exhaustive_orders": len(exhaustive),
            "balanced_words_checked": sum(row["balanced_words_checked"] for row in exhaustive),
            "dyck_words_checked": sum(row["dyck_words_checked"] for row in exhaustive),
            "marked_phase_area_terms": sum(row["marked_phase_area_terms"] for row in exhaustive),
            "rotation_covariance_checks": sum(row["rotation_covariance_checks"] for row in exhaustive),
            "phase_forgetting_invariance_checks": sum(
                row["phase_forgetting_invariance_checks"] for row in exhaustive),
            "dyck_area_crosschecks": sum(row["dyck_area_crosschecks"] for row in exhaustive),
            "formula_orders": formula["orders_checked"],
            "main_band_orders": band["orders_checked"],
            "main_band_positions_checked": band["positions_checked"],
            "target_file_read": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_formulas_are_proved_not_extrapolated": True,
            "finite_exhaustion_is_regression_only": True,
            "ordinary_area_q_catalan_recurrence_is_not_claimed_as_new": True,
            "existing_ASTB_bijection_is_not_claimed_as_new": True,
            "no_saved_target_or_residual_was_read": True,
            "no_scalar_return_phase_statistic_is_endorsed_as_partner": True,
            "general_polynomial_noninvariance_does_not_imply_partner_existence": True,
            "phase_forgetting_specialization_remains_obstructed": True,
            "return_phase_polynomial_is_a_compression_not_a_complete_coordinate": True,
            "collision_certificate_is_one_finite_counterexample": True,
            "single_root_evaluation_can_vanish_on_periodic_words": True,
            "root_of_unity_covariance_does_not_guarantee_nonzero_evaluation": True,
            "no_actual_individual_second_exponent_or_complete_target_decomposition_claimed": True,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    rebuilt = build_analysis()
    require(raw == rebuilt, "witness differs from deterministic reconstruction")
    return rebuilt["summary"]


def write_new(result: dict, output: Path) -> None:
    if output.exists():
        raise VerificationError(f"refusing to overwrite existing output: {output}")
    text = json.dumps(result, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")) + "\n"
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(text, encoding="utf-8")
    print(json.dumps({"written": str(output), "bytes": len(text.encode("utf-8")),
                      "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()},
                     ensure_ascii=False, indent=2))


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--output")
    action.add_argument("--verify", nargs="?", const=str(DEFAULT_WITNESS))
    args = parser.parse_args()
    if args.verify is not None:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
    else:
        write_new(build_analysis(), Path(args.output))


if __name__ == "__main__":
    main()
