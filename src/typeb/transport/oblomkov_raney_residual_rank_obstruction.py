"""Round 241: residual rank obstructions and finite-measurement kernels.

The Q(x)-rank theorem concerns a word/profile-resolved lift, where a stair word
is isolated by a legal coordinate-monomial measurement. The collapsed (u,z)
series is not assigned that Q(x)-rank: projection can decrease rank. The actual
specialized suffix and primitive residual families are proved infinitely
Q-independent by triangular adjacent differences. Specialization transfers the
latter Q-independence back to the collapsed generic families. No remaining
prefix index or R sum is evaluated, and no arbitrary-k kernel formula is proved.
Only exact integer arithmetic and the standard library are used. The constructor
does not read a saved target, use a solver, or use external symbolic software.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-raney-residual-rank-obstruction.json"
ROUND = 241
SECTION = 247


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def clean(counter: collections.Counter) -> collections.Counter:
    return collections.Counter({key: value for key, value in counter.items() if value})


def signed_difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    answer.subtract(right)
    return clean(answer)


def json_counter(counter: collections.Counter) -> list:
    return [[key, value] for key, value in sorted(counter.items())]


@lru_cache(maxsize=None)
def words(n: int) -> tuple[str, ...]:
    answer = []
    for ones in itertools.combinations(range(2 * n), n):
        chosen = set(ones)
        answer.append("".join("1" if i in chosen else "0" for i in range(2 * n)))
    return tuple(answer)


@lru_cache(maxsize=None)
def heights(word: str) -> tuple[int, ...]:
    values = [0]
    for bit in word:
        values.append(values[-1] + (1 if bit == "1" else -1))
    return tuple(values)


@lru_cache(maxsize=None)
def depth(word: str) -> int:
    return -min(heights(word))


@lru_cache(maxsize=None)
def b_values(word: str) -> tuple[int, ...]:
    answer = []
    zeros = 0
    for bit in word:
        if bit == "0":
            zeros += 1
        else:
            answer.append(len(answer) + 1 - zeros)
    return tuple(answer)


@lru_cache(maxsize=None)
def statistics(word: str) -> dict:
    b = b_values(word)
    dinv = sum(b[i] - b[j] in (0, 1)
               for i in range(len(b)) for j in range(i + 1, len(b)))
    minus = sum(1 - 2 * value for value in b if value <= 0)
    return {"dinv1": dinv, "A_minus": minus, "U": dinv + minus}


@lru_cache(maxsize=None)
def zero_cuts(word: str) -> tuple[int, ...]:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple[str, ...]:
    require(depth(word) == 0, word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple[str, ...]:
    return tuple(word for word in words(n) if depth(word) == 0)


@lru_cache(maxsize=None)
def primitive_words(n: int) -> tuple[str, ...]:
    if n == 0:
        return ("",)
    return tuple("1" + word + "0" for word in dyck_words(n - 1))


@lru_cache(maxsize=None)
def dyck_coordinates(word: str) -> tuple[int, ...]:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    return b_values(word)


@lru_cache(maxsize=None)
def coordinate_signature(word: str) -> tuple:
    return tuple(sorted(collections.Counter(dyck_coordinates(word)).items()))


def component_count(word: str) -> int:
    return len(dyck_components(word))


def concatenation_cross(left: str, right: str) -> int:
    return sum(a - b in (0, 1)
               for a in dyck_coordinates(left) for b in dyck_coordinates(right))


def coordinate_shift(d: int, i: int) -> int:
    require(type(d) is int and d >= 0 and 0 <= i <= 2 * d, (d, i))
    return -i if i <= d else i - 2 * d


def inserted_coordinates(d: int, i: int, block: str) -> tuple[int, ...]:
    shift = coordinate_shift(d, i)
    return tuple(shift + value for value in dyck_coordinates(block))


def single_increment(d: int, i: int, block: str) -> int:
    old = tuple(range(1 - d, 1))
    s = max(0, i - d)
    before, after = old[:s], old[s:]
    answer = statistics(block)["U"]
    for x in inserted_coordinates(d, i, block):
        if x <= 0:
            answer += 1 - 2 * x
        answer += sum(y in (x, x + 1) for y in before)
        answer += sum(y in (x, x - 1) for y in after)
    return answer


def pair_cross(d: int, i: int, left: str, j: int, right: str) -> int:
    require(0 <= i < j <= 2 * d, (d, i, j))
    return sum(x - y in (0, 1)
               for x in inserted_coordinates(d, i, left)
               for y in inserted_coordinates(d, j, right))


def configuration_U(d: int, factors) -> int:
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    for factor in factors:
        dyck_coordinates(factor)
    answer = d * d + sum(single_increment(d, i, factor)
                         for i, factor in enumerate(factors))
    answer += sum(pair_cross(d, i, factors[i], j, factors[j])
                  for i in range(len(factors)) for j in range(i + 1, len(factors)))
    return answer


def depth_two_weight_exponent_direct(k: int, base: dict[int, str]) -> int:
    """Direct configuration weight; k>=3 makes both exterior sides empty."""
    require(type(k) is int and k >= 3, k)
    factors = [""] * 5
    for offset, block in base.items():
        require(type(offset) is int and -2 <= offset <= 2, (offset, block))
        dyck_coordinates(block)
        factors[2 + offset] = block
    return configuration_U(2, factors) - 4 - 4 * k


def depth_two_omega_exponent_direct(k: int, word: str) -> int:
    dyck_coordinates(word)
    return (depth_two_weight_exponent_direct(k, {-1: word})
            - 3 * (len(word) // 2))


def depth_two_omega_exponent(k: int, word: str) -> int:
    require(type(k) is int and k >= 3, k)
    coordinates = dyck_coordinates(word)
    return (-4 * k + statistics(word)["U"] + 3 * coordinates.count(1)
            + coordinates.count(2) - 3 * (len(word) // 2))


def wrapped_primitive(m: int) -> str:
    require(type(m) is int and m >= 2, m)
    return "1" * m + "110100" + "0" * m


def stair_word(n: int) -> str:
    require(type(n) is int and n >= 0, n)
    return "1" * n + "0" * n


def wrapped_primitive_exponents(k: int, m: int) -> dict:
    G = wrapped_primitive(m)
    coordinates = dyck_coordinates(G)
    expected = tuple(range(1, m + 1)) + (m + 1, m + 2, m + 2)
    require(coordinates == expected, (m, coordinates))
    require(statistics(G)["U"] == 1 and component_count(G) == 1, m)
    require(coordinates.count(1) == coordinates.count(2) == 1, m)
    omega = depth_two_omega_exponent(k, G)
    omega_direct = depth_two_omega_exponent_direct(k, G)
    require(omega == omega_direct == -4 * k - 3 * m - 4, (k, m, omega))
    wrapped = depth_two_omega_exponent(k, G + "10")
    wrapped_direct = depth_two_omega_exponent_direct(k, G + "10")
    require(wrapped == wrapped_direct == -4 * k - 3 * m - 2, (k, m, wrapped))

    Q = G[1:-1]
    before = depth_two_weight_exponent_direct(k, {-1: G})
    after = depth_two_weight_exponent_direct(k, {0: "10", 1: Q})
    jump_direct = after - before - 1
    jump_formula = dyck_coordinates(Q).count(1) + dyck_coordinates(Q).count(2)
    require(jump_direct == jump_formula == 2, (k, m, jump_direct, jump_formula))
    return {
        "k": k, "m": m, "G_m": G,
        "coordinates": list(coordinates), "U": 1, "components": 1,
        "N_1": 1, "N_2": 1,
        "omega_G_exponent": omega,
        "omega_G10_exponent": wrapped,
        "jump_exponent": jump_formula,
        "direct_configuration_checks": 3,
    }


def stair_cross_formula(m: int, n: int) -> int:
    require(type(m) is int and m >= 2 and type(n) is int and n >= 2, (m, n))
    if n <= m:
        return 2 * n
    if n in (m + 1, m + 2):
        return 2 * n + 1
    return 2 * m + 5


def stair_cross_with_wrapped(m: int, n: int) -> int:
    direct = concatenation_cross(wrapped_primitive(m), stair_word(n))
    formula = stair_cross_formula(m, n)
    require(direct == formula, (m, n, direct, formula))
    return formula


def stair_exponent_formula(k: int, m: int, n: int) -> int:
    require(type(k) is int and k >= 3, k)
    if n <= m:
        return -4 * k - 3 * m - n
    if n == m + 1:
        return -4 * k - 4 * m
    if n == m + 2:
        return -4 * k - 4 * m - 1
    return -4 * k - m + 5 - 3 * n


def stair_coefficient_exponent(k: int, m: int, n: int) -> int:
    """The isolated stair summand, not the whole collapsed [u^n z] coefficient."""
    direct = depth_two_omega_exponent_direct(k, wrapped_primitive(m) + stair_word(n))
    formula = stair_exponent_formula(k, m, n)
    assembled = (-4 * k - 3 * m - 4 + stair_cross_with_wrapped(m, n)
                 + 4 - 3 * n)
    require(direct == assembled == formula, (k, m, n, direct, assembled, formula))
    return formula


@lru_cache(maxsize=None)
def stair_coordinate_uniqueness(n: int) -> bool:
    require(type(n) is int and n >= 2, n)
    stair = stair_word(n)
    signature = coordinate_signature(stair)
    matches = [word for word in primitive_words(n)
               if coordinate_signature(word) == signature]
    require(matches == [stair], (n, matches))
    return True


def primitive_coefficient_direct(k: int, m: int, n: int) -> collections.Counter:
    """The complete collapsed coefficient, including every primitive word."""
    require(type(n) is int and n >= 1, n)
    answer = collections.Counter()
    G = wrapped_primitive(m)
    for A in primitive_words(n):
        require(component_count(A) == 1, A)
        answer[depth_two_omega_exponent_direct(k, G + A)] += 1
    return clean(answer)


def permutation_sign(permutation: tuple[int, ...]) -> int:
    inversions = sum(permutation[i] > permutation[j]
                     for i in range(len(permutation))
                     for j in range(i + 1, len(permutation)))
    return -1 if inversions % 2 else 1


def monomial_matrix_exponents(k: int, rows) -> tuple[tuple[int, ...], ...]:
    rows = tuple(rows)
    require(rows and all(type(m) is int and m >= 2 for m in rows), rows)
    require(all(rows[i + 1] - rows[i] >= 3 for i in range(len(rows) - 1)), rows)
    return tuple(tuple(stair_coefficient_exponent(k, m, column + 1)
                       for column in rows) for m in rows)


def monomial_determinant(exponents) -> collections.Counter:
    matrix = tuple(tuple(row) for row in exponents)
    n = len(matrix)
    require(all(len(row) == n for row in matrix), matrix)
    answer = collections.Counter()
    for permutation in itertools.permutations(range(n)):
        exponent = sum(matrix[i][permutation[i]] for i in range(n))
        answer[exponent] += permutation_sign(permutation)
    return clean(answer)


def monomial_determinant_certificate(k: int, rows) -> dict:
    rows = tuple(rows)
    matrix = monomial_matrix_exponents(k, rows)
    n = len(rows)
    permutation_exponents = []
    for permutation in itertools.permutations(range(n)):
        exponent = sum(matrix[i][permutation[i]] for i in range(n))
        permutation_exponents.append((permutation, exponent))
    maximum = max(value for _, value in permutation_exponents)
    maximizers = [permutation for permutation, value in permutation_exponents
                  if value == maximum]
    identity = tuple(range(n))
    expected = -4 * n * k - 4 * sum(rows)
    require(maximum == expected and maximizers == [identity],
            (k, rows, maximum, maximizers))
    determinant = monomial_determinant(matrix)
    require(determinant[maximum] == 1, (k, rows, determinant))
    require(bool(determinant), (k, rows, "zero determinant"))

    # The two off-diagonal inequalities behind unique maximality.
    for i in range(n):
        for j in range(n):
            allocated = -4 * k - 2 * rows[i] - 2 * rows[j]
            if i == j:
                require(matrix[i][j] == allocated, (rows, i, j))
            else:
                require(matrix[i][j] < allocated, (rows, i, j))
    return {
        "k": k, "rows_m": list(rows), "size": n,
        "detector_semicounts": [m + 1 for m in rows],
        "matrix_exponents": [list(row) for row in matrix],
        "identity_maximum_exponent": maximum,
        "unique_maximizing_permutation": list(identity),
        "off_diagonal_allocated_degree_defects": [
            [(-4 * k - 2 * rows[i] - 2 * rows[j]) - matrix[i][j]
             for j in range(n)] for i in range(n)
        ],
        "determinant_minimum_exponent": min(determinant),
        "determinant_maximum_exponent": max(determinant),
        "determinant_maximum_coefficient": determinant[maximum],
        "determinant_terms": len(determinant),
        "determinant_nonzero": True,
        "measurement": "coefficient of u^n z prod_(a=1)^n t_a in the word/profile-resolved lift",
    }


def wrapped_cross_formula(m: int, word: str) -> int:
    require(type(m) is int and m >= 2, m)
    answer = 0
    for a in dyck_coordinates(word):
        answer += 2 * (a <= m) + 3 * (a == m + 1) + 2 * (a == m + 2)
    return answer


def specialized_g(m: int, word: str) -> int:
    coordinates = dyck_coordinates(word)
    return (statistics(word)["U"] + wrapped_cross_formula(m, word)
            + 2 * coordinates.count(1) + coordinates.count(2))


def specialized_g_direct(m: int, word: str) -> int:
    direct_cross = concatenation_cross(wrapped_primitive(m), word)
    formula_cross = wrapped_cross_formula(m, word)
    require(direct_cross == formula_cross, (m, word, direct_cross, formula_cross))
    coordinates = dyck_coordinates(word)
    return (statistics(word)["U"] + direct_cross
            + 2 * coordinates.count(1) + coordinates.count(2))


def specialized_exponent_direct(k: int, m: int, word: str) -> int:
    G = wrapped_primitive(m)
    dyck_coordinates(word)
    return (-1 + 3 * (len(G) // 2) + 3 * (len(word) // 2)
            - component_count(word) + depth_two_omega_exponent_direct(k, G + word))


def specialized_exponent(k: int, m: int, word: str) -> int:
    require(type(k) is int and k >= 3, k)
    return -4 * k + 4 + specialized_g(m, word)


def specialized_series_truncated(k: int, m: int, maximum_semicount: int,
                                 direct: bool = False) -> collections.Counter:
    require(type(maximum_semicount) is int and maximum_semicount >= 0,
            maximum_semicount)
    answer = collections.Counter()
    for n in range(maximum_semicount + 1):
        for A in dyck_words(n):
            exponent = (specialized_exponent_direct(k, m, A) if direct
                        else specialized_exponent(k, m, A))
            answer[exponent] += 1
    return clean(answer)


def adjacent_difference_truncated(k: int, m: int, maximum_semicount: int,
                                  direct: bool = False) -> collections.Counter:
    left = specialized_series_truncated(k, m + 1, maximum_semicount, direct)
    right = specialized_series_truncated(k, m, maximum_semicount, direct)
    return signed_difference(left, right)


def primitive_residual_truncated(k: int, m: int, maximum_semicount: int,
                                 direct: bool = False) -> collections.Counter:
    series = specialized_series_truncated(k, m, maximum_semicount, direct)
    answer = collections.Counter()
    for exponent, coefficient in series.items():
        answer[exponent + 4] += coefficient
        answer[exponent + 2] -= coefficient
    return clean(answer)


def adjacent_residual_difference_truncated(k: int, m: int, maximum_semicount: int,
                                           direct: bool = False) -> collections.Counter:
    difference = adjacent_difference_truncated(k, m, maximum_semicount, direct)
    answer = collections.Counter()
    for exponent, coefficient in difference.items():
        answer[exponent + 4] += coefficient
        answer[exponent + 2] -= coefficient
    return clean(answer)


def specialized_classification_case(k: int, m: int, maximum_semicount: int) -> dict:
    require(maximum_semicount >= m + 2, (m, maximum_semicount))
    class_counts = collections.Counter()
    words_checked = 0
    direct_g_checks = 0
    minimum_sources = []
    target = 2 * m + 5
    stair = stair_word(m + 1)
    for n in range(maximum_semicount + 1):
        for A in dyck_words(n):
            words_checked += 1
            gm = specialized_g(m, A)
            gn = specialized_g(m + 1, A)
            require(gn == specialized_g_direct(m + 1, A), (m, A, "next g"))
            require(gm == specialized_g_direct(m, A), (m, A, "current g"))
            direct_g_checks += 2
            coordinates = dyck_coordinates(A)
            M = max(coordinates, default=0)
            if M <= m:
                class_counts["M_at_most_m"] += 1
                require(gn == gm, (m, A, gm, gn))
            elif M == m + 1:
                class_counts["M_equals_m_plus_1"] += 1
                require(gm >= 2 * m + 6 and gn >= target, (m, A, gm, gn))
                if gn == target:
                    require(A == stair and gm == target + 1, (m, A, gm, gn))
            else:
                class_counts["M_at_least_m_plus_2"] += 1
                require(gm >= 2 * m + 8 and gn >= 2 * m + 8, (m, A, gm, gn))
            if M > m:
                if gn == target:
                    minimum_sources.append([A, 1])
                if gm == target:
                    minimum_sources.append([A, -1])
    require(minimum_sources == [[stair, 1]], (m, minimum_sources))
    require(specialized_g(m, stair) == 2 * m + 6, m)
    require(specialized_g(m + 1, stair) == target, m)

    direct = adjacent_difference_truncated(k, m, maximum_semicount, True)
    predicted = adjacent_difference_truncated(k, m, maximum_semicount, False)
    require(direct == predicted, (k, m, "specialized direct mismatch"))
    lead = -4 * k + 2 * m + 9
    require(min(direct) == lead and direct[lead] == 1, (k, m, direct))
    residual = adjacent_residual_difference_truncated(k, m, maximum_semicount, True)
    residual_predicted = adjacent_residual_difference_truncated(
        k, m, maximum_semicount, False)
    require(residual == residual_predicted, (k, m, "residual direct mismatch"))
    residual_lead = -4 * k + 2 * m + 11
    require(min(residual) == residual_lead and residual[residual_lead] == -1,
            (k, m, residual))
    return {
        "k": k, "m": m, "maximum_semicount": maximum_semicount,
        "words_checked": words_checked,
        "direct_g_checks": direct_g_checks,
        "class_counts": dict(sorted(class_counts.items())),
        "unique_minimum_source": [stair, 1],
        "stair_g_m": 2 * m + 6,
        "stair_g_m_plus_1": target,
        "series_difference_minimum_exponent": lead,
        "series_difference_minimum_coefficient": 1,
        "residual_difference_minimum_exponent": residual_lead,
        "residual_difference_minimum_coefficient": -1,
        "series_difference_coefficients": json_counter(direct),
        "residual_difference_coefficients": json_counter(residual),
    }


def generic_rank_regression() -> dict:
    weight_word_checks = 0
    for k in (3, 4, 7):
        for n in range(5):
            for A in dyck_words(n):
                require(depth_two_omega_exponent(k, A)
                        == depth_two_omega_exponent_direct(k, A), (k, A))
                weight_word_checks += 1
    wrapped_rows = [wrapped_primitive_exponents(k, m)
                    for k in (3, 4, 7) for m in (2, 3, 5, 8)]
    stair_checks = 0
    for k in (3, 4):
        for m in (2, 3, 5, 8, 11):
            for n in range(2, m + 5):
                stair_coefficient_exponent(k, m, n)
                stair_checks += 1
    uniqueness_checks = 0
    for n in range(2, 10):
        require(stair_coordinate_uniqueness(n), n)
        uniqueness_checks += 1

    matrix_cases = (
        (3, (2, 5)),
        (3, (2, 5, 8)),
        (3, (2, 5, 8, 11)),
        (3, (2, 5, 8, 11, 14)),
        (4, (2, 5, 8)),
        (7, (3, 6, 10, 14)),
    )
    determinants = [monomial_determinant_certificate(k, rows)
                    for k, rows in matrix_cases]
    collapsed = primitive_coefficient_direct(3, 2, 3)
    stair_exponent = stair_coefficient_exponent(3, 2, 3)
    require(len(collapsed) == 2 and min(collapsed) == stair_exponent,
            (collapsed, stair_exponent))
    require(collapsed[stair_exponent] == 1, collapsed)
    return {
        "depth_two_weight_word_checks": weight_word_checks,
        "wrapped_primitive_rows": wrapped_rows,
        "isolated_stair_exponent_checks": stair_checks,
        "stair_coordinate_monomial_uniqueness_checks": uniqueness_checks,
        "determinant_certificates": determinants,
        "collapsed_coefficient_counterexample": {
            "k": 3, "m": 2, "n": 3,
            "stair_summand_exponent": stair_exponent,
            "complete_u_n_z_coefficient": json_counter(collapsed),
            "complete_coefficient_is_not_a_monomial": True,
            "reason_lift_is_required": (
                "The collapsed coefficient sums all primitive words; the stair "
                "summand alone cannot be used as its matrix entry."
            ),
        },
        "Qx_rank_conclusion_applies_only_to_word_profile_resolved_lift": True,
        "collapsed_generic_Qx_rank_not_decided_here": True,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def specialized_triangle_regression() -> dict:
    zero_u_rows = []
    for n in range(1, 8):
        zero = [A for A in dyck_words(n) if statistics(A)["U"] == 0]
        require(zero == [stair_word(n)], (n, zero))
        zero_u_rows.append({"semicount": n, "unique_zero_U_word": zero[0]})

    cases = [specialized_classification_case(k, m, maximum)
             for k, m, maximum in (
                 (3, 2, 6),
                 (4, 3, 7),
                 (3, 5, 8),
                 (7, 6, 8),
             )]
    base_rows = []
    for k in (3, 4, 7):
        base = specialized_series_truncated(k, 2, 3, True)
        base_predicted = specialized_series_truncated(k, 2, 3, False)
        require(base == base_predicted, (k, "base series"))
        base_minimum = -4 * k + 4
        require(min(base) == base_minimum and base[base_minimum] == 1,
                (k, base))
        residual = primitive_residual_truncated(k, 2, 3, True)
        residual_minimum = -4 * k + 6
        require(min(residual) == residual_minimum
                and residual[residual_minimum] == -1, (k, residual))
        increment_series_pivots = [-4 * k + 2 * m + 9 for m in range(2, 9)]
        increment_residual_pivots = [-4 * k + 2 * m + 11 for m in range(2, 9)]
        require(all(increment_series_pivots[i] < increment_series_pivots[i + 1]
                    for i in range(6)), k)
        require(all(increment_residual_pivots[i] < increment_residual_pivots[i + 1]
                    for i in range(6)), k)
        require(base_minimum < min(increment_series_pivots), k)
        require(residual_minimum < min(increment_residual_pivots), k)
        base_rows.append({
            "k": k,
            "series_base_minimum_exponent": base_minimum,
            "series_base_minimum_coefficient": 1,
            "residual_base_minimum_exponent": residual_minimum,
            "residual_base_minimum_coefficient": -1,
            "series_increment_pivots_m_2_through_8": increment_series_pivots,
            "residual_increment_pivots_m_2_through_8": increment_residual_pivots,
            "strictly_increasing_and_above_base": True,
        })
    return {
        "zero_U_uniqueness_rows": zero_u_rows,
        "adjacent_difference_cases": cases,
        "triangular_base_rows": base_rows,
        "classification_words_checked": sum(row["words_checked"] for row in cases),
        "direct_g_checks": sum(row["direct_g_checks"] for row in cases),
        "direct_specialized_series_matches": 2 * len(cases) + 2 * len(base_rows),
        "scalar_field_for_specialized_rank": "Q",
        "original_specialized_Qx_rank_not_claimed": True,
        "collapsed_generic_Q_independence_follows_by_specialization": True,
        "failures": 0,
        "finite_evidence_not_proof": True,
    }


def build_analysis() -> dict:
    generic = generic_rank_regression()
    specialized = specialized_triangle_regression()
    lifted_example = generic["determinant_certificates"][1]
    collapsed_example = generic["collapsed_coefficient_counterexample"]
    specialized_example = specialized["adjacent_difference_cases"][0]
    return {
        "round": ROUND,
        "section": SECTION,
        "title": "Residual rank obstructions, lifted measurements, and specialized triangular differences",
        "arbitrary_order_theorems": {
            "depth_two_empty_exterior_weight": (
                "For k>=3, d=2 and empty environment, omega(T)=x^(-4k+U(T)"
                "+3N_1(T)+N_2(T)-3|T|). For G_m=1^m1101000^m, m>=2, "
                "omega(G_m)=x^(-4k-3m-4), omega(G_m10)=x^(-4k-3m-2), "
                "and J(G_m)=x^2."
            ),
            "word_profile_resolved_Qx_rank": (
                "In the lift retaining the coordinate monomial prod_a t_a^(N_a(A)), "
                "the stair detector A_n=1^n0^n is isolated by [u^n z t_1...t_n]. "
                "For rows m=2+3t, the resulting monomial matrix has a unique "
                "highest-degree identity permutation, hence nonzero determinant. "
                "Every finite subfamily is Q(x)-independent. The same holds after "
                "nonzero base scaling and primitive-residual scaling."
            ),
            "collapsed_generic_Q_rank": (
                "The original specialization of any finite Q-linear relation among "
                "the collapsed generic suffix families gives a relation among the "
                "specialized families. Therefore the collapsed generic suffix, "
                "common-basis and primitive-residual families are infinitely "
                "Q-independent. Their Q(x)-rank is not decided by this argument."
            ),
            "original_specialization": (
                "S_m=x^(-4k+4) sum_A x^(g_m(A)), where g_m(A)=U(A)"
                "+kappa(G_m,A)+2N_1(A)+N_2(A)>=0. The primitive residual is "
                "O_m=x^2(x^2-1)S_m."
            ),
            "specialized_triangle": (
                "S_(m+1)-S_m=x^(-4k+2m+9)(1+xH_m(x)) with H_m in Z[[x]]; "
                "the unique minimum source is A_(m+1)=1^(m+1)0^(m+1). "
                "O_(m+1)-O_m has unique minimum term -x^(-4k+2m+11). "
                "These strictly increasing pivots and the lower base pivots prove "
                "infinite Q-independence of both complete families."
            ),
            "finite_measurement_obstruction": (
                "No finite list of Q(x)-linear scalar measurements reconstructs "
                "the word/profile-resolved residual family, and no finite list "
                "of Q-linear scalar measurements reconstructs the collapsed "
                "generic or original specialized residual family. Every such "
                "finite measurement list has a nonzero common kernel on the "
                "corresponding infinite-dimensional span."
            ),
        },
        "minimal_lifted_determinant_example": lifted_example,
        "collapsed_coefficient_guard_example": collapsed_example,
        "minimal_specialized_difference_example": {
            "k": specialized_example["k"],
            "m": specialized_example["m"],
            "maximum_semicount": specialized_example["maximum_semicount"],
            "unique_minimum_source": specialized_example["unique_minimum_source"],
            "series_difference_minimum_exponent": specialized_example[
                "series_difference_minimum_exponent"],
            "series_difference_minimum_coefficient": 1,
            "residual_difference_minimum_exponent": specialized_example[
                "residual_difference_minimum_exponent"],
            "residual_difference_minimum_coefficient": -1,
        },
        "regressions": {
            "generic_lifted_rank": generic,
            "original_specialized_triangle": specialized,
        },
        "verification_summary": {
            "depth_two_weight_word_checks": generic["depth_two_weight_word_checks"],
            "wrapped_primitive_rows": len(generic["wrapped_primitive_rows"]),
            "isolated_stair_exponent_checks": generic["isolated_stair_exponent_checks"],
            "stair_coordinate_uniqueness_checks": generic[
                "stair_coordinate_monomial_uniqueness_checks"],
            "lifted_determinant_systems": len(generic["determinant_certificates"]),
            "maximum_determinant_size": max(row["size"] for row in generic[
                "determinant_certificates"]),
            "specialized_classification_words": specialized[
                "classification_words_checked"],
            "direct_specialized_g_checks": specialized["direct_g_checks"],
            "adjacent_difference_systems": len(specialized["adjacent_difference_cases"]),
            "zero_U_words_checked_through_semicount": 7,
            "all_finite_checks_passed": True,
            "finite_computation_is_not_arbitrary_order_proof": True,
        },
        "scope_boundary": (
            "The infinite Q(x)-rank statement is for the word/profile-resolved "
            "lift only. A complete collapsed [u^n z] coefficient generally contains "
            "several primitive-word contributions, so the isolated stair monomial "
            "must not be substituted for that coefficient; projection to t_a=1 "
            "can decrease rank and the collapsed Q(x)-rank remains undecided. "
            "The actual specialized suffix and primitive residual families are "
            "proved infinitely Q-independent, which also gives Q-independence "
            "before specialization. These are finite-linear-measurement "
            "obstructions on the indicated primitive subfamilies. They do not sum "
            "the remaining p or R indices, exclude cancellation in the total sum "
            "over all R, evaluate the universal profile series, or prove or "
            "disprove the arbitrary-k kernel formula. They do not exclude "
            "nonlinear, word-encoding, infinite regular, or other enlarged-basis "
            "constructions. No relation to Q_(m,d)+Q_(m,d+1), the four-branch "
            "recursion, general marginals, a natural area partner, or the original "
            "problem is claimed. No package, upload, full-repository test run, "
            "or round 242 is claimed."
        ),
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
    require(result == build_analysis(), (str(path), "content mismatch"))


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
