#!/usr/bin/env python3
"""Independent round-260 verifier; no project modules are imported.

Every balanced word is filtered and sorted independently.  Coordinates, dinv,
ordered crossings, primitive interiors, fixed-suffix weights and all Laurent
polynomials are rebuilt from definitions.  The composition factor is constructed
as a complete homogeneous symmetric polynomial, independently of the main q-
binomial recurrence.  The saved target is read only by --verify after a fresh
construction, never to manufacture a formula.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import sys


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


@lru_cache(maxsize=None)
def heights(word: str) -> tuple:
    value = 0
    answer = [0]
    for bit in word:
        value += 1 if bit == "1" else -1
        answer.append(value)
    return tuple(answer)


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple:
    """Filter and sort every balanced binary word, independently."""
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ("",)
    answer = []
    for bits in itertools.product("01", repeat=2 * n):
        if bits.count("1") != n:
            continue
        word = "".join(bits)
        path = heights(word)
        if path[-1] == 0 and min(path) >= 0:
            answer.append(word)
    return tuple(sorted(answer))


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple:
    path = heights(word)
    require(word.count("1") == word.count("0") and path[-1] == 0 and min(path) >= 0,
            word)
    cuts = tuple(index for index, value in enumerate(path) if value == 0)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


def components(word: str) -> int:
    return len(dyck_components(word))


@lru_cache(maxsize=None)
def b_values(word: str) -> tuple:
    answer = []
    zeros = 0
    for bit in word:
        if bit == "0":
            zeros += 1
        else:
            answer.append(len(answer) + 1 - zeros)
    return tuple(answer)


@lru_cache(maxsize=None)
def ell(word: str) -> int:
    b = b_values(word)
    dinv = sum(b[i] - b[j] in (0, 1)
               for i in range(len(b)) for j in range(i + 1, len(b)))
    return len(b) * (len(b) - 1) // 2 - dinv


def cross_words(left: str, right: str) -> int:
    a, b = b_values(left), b_values(right)
    dinv = sum(u - v in (0, 1) for u in a for v in b)
    return len(a) * len(b) - dinv


def total_excess(word: str) -> int:
    return len(word) // 2 - components(word)


def height_counts(word: str) -> collections.Counter:
    dyck_components(word)
    return collections.Counter(b_values(word))


def kernel_values(Z: str, word: str) -> tuple[int, int]:
    h = len(word) // 2
    return (ell(word) + h + cross_words(Z, word),
            ell(word) + total_excess(word) + cross_words(word, Z))


def primitive_interiors(word: str) -> tuple:
    factors = dyck_components(word)
    require(factors, word)
    interiors = tuple(factor[1:-1] for factor in factors)
    require(all(factor == "1" + interior + "0"
                for factor, interior in zip(factors, interiors)), word)
    return interiors


def sparse_polynomial(rows) -> list[list[int]]:
    return [list(row) for row in rows]


def canonical_laurent(counter: collections.Counter) -> tuple:
    return tuple((exponent, counter[exponent]) for exponent in sorted(counter)
                 if counter[exponent])


def laurent_counter(rows) -> collections.Counter:
    answer = collections.Counter()
    for exponent, coefficient in rows:
        require(type(exponent) is int, rows)
        require(type(coefficient) is int and coefficient > 0, rows)
        answer[exponent] += coefficient
    return answer


def shift_laurent(rows, shift: int) -> tuple:
    require(type(shift) is int, shift)
    return tuple((exponent + shift, coefficient) for exponent, coefficient in rows)


def add_laurent(*polynomials) -> tuple:
    answer = collections.Counter()
    for rows in polynomials:
        answer.update(laurent_counter(rows))
    return canonical_laurent(answer)


def multiply_laurent(left, right) -> tuple:
    answer = collections.Counter()
    for exponent, coefficient in laurent_counter(left).items():
        for other, value in laurent_counter(right).items():
            answer[exponent + other] += coefficient * value
    return canonical_laurent(answer)


@lru_cache(maxsize=None)
def interior_composition_polynomial(k: int, s: int) -> tuple:
    """h_s(1,q^-1,...,q^-(k-1)), built one variable at a time."""
    require(type(k) is int and k >= 1 and type(s) is int and s >= 0, (k, s))
    if k == 1 or s == 0:
        return ((0, 1),)
    return add_laurent(
        interior_composition_polynomial(k - 1, s),
        shift_laurent(interior_composition_polynomial(k, s - 1), -(k - 1)),
    )


@lru_cache(maxsize=None)
def ell_component_polynomial(n: int, c: int) -> tuple:
    """Independently rebuild G from its adjacent component recurrence."""
    require(type(n) is int and n >= 0 and type(c) is int and c >= 0, (n, c))
    if n == 0:
        return ((0, 1),) if c == 0 else ()
    if not 1 <= c <= n:
        return ()
    return add_laurent(
        shift_laurent(ell_component_polynomial(n - 1, c - 1), n - c),
        shift_laurent(ell_component_polynomial(n, c + 1), 1),
    )


def star_source_polynomial(n: int, k: int) -> tuple:
    require(type(n) is int and n >= 0 and type(k) is int and k >= 0, (n, k))
    return shift_laurent(ell_component_polynomial(n, k), 2 * n - k)


def star_actual_polynomial(n: int, k: int) -> tuple:
    require(type(n) is int and n >= 0 and type(k) is int and k >= 0, (n, k))
    if n == 0:
        return ((0, 1),) if k == 0 else ()
    if not 1 <= k <= n:
        return ()
    m = n - k
    terms = []
    for s in range(m + 1):
        product = multiply_laurent(ell_component_polynomial(m, s),
                                   interior_composition_polynomial(k, s))
        terms.append(shift_laurent(product, (k + 2) * m - s))
    return add_laurent(*terms)


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-suffix-interior-weighted-tower.json"
ROUND = 260
SECTION = 266
SUFFIX_ORDERS = tuple(range(4))
WORD_ORDERS = tuple(range(10))
EXTENDED_ORDERS = tuple(range(16))
STORED_POLYNOMIAL_ORDER = 4
WEIGHT_VARIANTS = ("lambda", "mu", "lambda_shift", "mu_shift")


def finite_weight(values=(), tail: int = 0) -> tuple:
    """Canonical (nontrivial prefix, constant tail), with coordinates from 1."""
    prefix = tuple(values)
    require(all(type(value) is int for value in prefix) and type(tail) is int,
            (values, tail))
    while prefix and prefix[-1] == tail:
        prefix = prefix[:-1]
    return prefix, tail


def require_weight(weight: tuple) -> tuple:
    require(type(weight) is tuple and len(weight) == 2, weight)
    prefix, tail = weight
    require(type(prefix) is tuple and finite_weight(prefix, tail) == weight, weight)
    return weight


def sparse_weight(weight: tuple) -> list:
    require_weight(weight)
    return [list(weight[0]), weight[1]]


def weight_value(weight: tuple, coordinate: int) -> int:
    require_weight(weight)
    require(type(coordinate) is int and coordinate >= 1, coordinate)
    prefix, tail = weight
    return prefix[coordinate - 1] if coordinate <= len(prefix) else tail


def shift_weight(weight: tuple) -> tuple:
    """rho^+(t)=rho(t+1), in the finite-prefix representation."""
    require_weight(weight)
    prefix, tail = weight
    return finite_weight(prefix[1:], tail)


def shifted_weight(weight: tuple, order: int) -> tuple:
    require(type(order) is int and order >= 0, order)
    answer = require_weight(weight)
    for _ in range(order):
        answer = shift_weight(answer)
    return answer


def height_linear_functional(word: str, weight: tuple) -> int:
    """H_rho(word)=sum_{t in b(word)}rho(t), with multiplicities."""
    require_weight(weight)
    counts = height_counts(word)
    return sum(count * weight_value(weight, coordinate)
               for coordinate, count in counts.items())


@lru_cache(maxsize=None)
def fixed_suffixes() -> tuple:
    return tuple(word for order in SUFFIX_ORDERS for word in dyck_words(order))


@lru_cache(maxsize=None)
def suffix_weights(Z: str) -> tuple:
    """Return lambda_Z and mu_Z for X(Z,A) and X(A,Z), respectively."""
    dyck_components(Z)
    counts = height_counts(Z)
    height = len(Z) // 2
    maximum = max(counts, default=0)
    left = finite_weight(
        [height - counts[t] - counts[t + 1] for t in range(1, maximum + 3)],
        height,
    )
    right = finite_weight(
        [height - counts[t] - counts[t - 1] for t in range(1, maximum + 3)],
        height,
    )
    return left, right


def suffix_weight_replay() -> dict:
    rows = []
    for Z in fixed_suffixes():
        counts = height_counts(Z)
        height = len(Z) // 2
        maximum = max(counts, default=0)
        left, right = suffix_weights(Z)
        for t in range(1, maximum + 4):
            require(weight_value(left, t) == height - counts[t] - counts[t + 1],
                    (Z, "lambda", t))
            require(weight_value(right, t) == height - counts[t] - counts[t - 1],
                    (Z, "mu", t))
        require(len(left[0]) <= maximum, (Z, left, maximum))
        require(len(right[0]) <= maximum + 1, (Z, right, maximum))
        require(shifted_weight(left, maximum)[0] == (), (Z, left))
        require(shifted_weight(right, maximum + 1)[0] == (), (Z, right))
        for weight in (left, right):
            require(shifted_weight(weight, len(weight[0])) == ((), weight[1]),
                    (Z, weight))
        rows.append({
            "Z": Z, "h_Z": height, "maximum_coordinate": maximum,
            "lambda": sparse_weight(left), "mu": sparse_weight(right),
            "lambda_shift": sparse_weight(shift_weight(left)),
            "mu_shift": sparse_weight(shift_weight(right)),
            "lambda_constant_shift_bound": maximum,
            "mu_constant_shift_bound": maximum + 1,
            "lambda_exact_prefix_length": len(left[0]),
            "mu_exact_prefix_length": len(right[0]),
        })
    require(len(rows) == 9, len(rows))
    return {
        "suffix_orders": list(SUFFIX_ORDERS), "suffix_count": len(rows),
        "rows": rows,
        "lambda_definition": "lambda_Z(t)=h_Z-N_Z(t)-N_Z(t+1)",
        "mu_definition": "mu_Z(t)=h_Z-N_Z(t)-N_Z(t-1)",
        "lambda_constant_after_at_most_max_coordinate_shifts": True,
        "mu_constant_after_at_most_max_coordinate_plus_one_shifts": True,
        "constant_tail_value_is_h_Z": True,
    }


def primitive_height_linear_value(word: str, weight: tuple) -> int:
    """H_rho(A)=k rho(1)+H_(rho^+)(D) for A=prod_i(1U_i0)."""
    require_weight(weight)
    interiors = primitive_interiors(word)
    k = len(interiors)
    D = "".join(interiors)
    value = (k * weight_value(weight, 1) +
             height_linear_functional(D, shift_weight(weight)))
    direct = height_linear_functional(word, weight)
    require(value == direct, (word, weight, value, direct))
    return value


def suffix_interior_kernel_values(Z: str, word: str) -> tuple[int, int, int]:
    """Return ell, fixed-suffix source and actual values from interior formulas."""
    left, right = suffix_weights(Z)
    interiors = primitive_interiors(word)
    k = len(interiors)
    D = "".join(interiors)
    m = len(D) // 2
    n = len(word) // 2
    penalty = sum((k - i) * components(U) for i, U in enumerate(interiors, 1))
    ell_value = ell(D) + k * m - penalty
    left_interior = height_linear_functional(D, shift_weight(left))
    right_interior = height_linear_functional(D, shift_weight(right))
    source = (ell(D) + (k + 1) * m + k + k * weight_value(left, 1)
              - penalty + left_interior)
    actual = (ell(D) + (k + 1) * m + k * weight_value(right, 1)
              - penalty + right_interior)
    require(ell_value == ell(word), (Z, word, ell_value, ell(word)))
    require(primitive_height_linear_value(word, left) == cross_words(Z, word),
            (Z, word, "source crossing"))
    require(primitive_height_linear_value(word, right) == cross_words(word, Z),
            (Z, word, "actual crossing"))
    require(source == ell_value + n + left_interior + k * weight_value(left, 1),
            (Z, word, "source decomposition"))
    require(actual == ell_value + m + right_interior + k * weight_value(right, 1),
            (Z, word, "actual decomposition"))
    direct_source, direct_actual = kernel_values(Z, word)
    require((source, actual) == (direct_source, direct_actual),
            (Z, word, source, actual, direct_source, direct_actual))
    return ell_value, source, actual


@lru_cache(maxsize=None)
def weighted_ell_component_polynomial(n: int, k: int, weight: tuple) -> tuple:
    """G^rho_(n,k), by the strict height-decreasing interior recurrence."""
    require(type(n) is int and n >= 0 and type(k) is int and k >= 0, (n, k))
    require_weight(weight)
    if n == 0:
        return ((0, 1),) if k == 0 else ()
    if not 1 <= k <= n:
        return ()
    prefix, tail = weight
    if not prefix:
        return shift_laurent(ell_component_polynomial(n, k), tail * n)
    m = n - k
    shifted = shift_weight(weight)
    terms = [multiply_laurent(interior_composition_polynomial(k, s),
                              weighted_ell_component_polynomial(m, s, shifted))
             for s in range(m + 1)]
    return shift_laurent(add_laurent(*terms), k * m + k * weight_value(weight, 1))


def suffix_fixed_polynomial(Z: str, n: int, k: int, actual: bool = False) -> tuple:
    dyck_components(Z)
    require(type(n) is int and n >= 0 and type(k) is int and k >= 0, (n, k))
    require(type(actual) is bool, actual)
    if n == 0:
        return ((0, 1),) if k == 0 else ()
    if not 1 <= k <= n:
        return ()
    left, right = suffix_weights(Z)
    weight = right if actual else left
    shifted = shift_weight(weight)
    m = n - k
    base = (k + 1) * m if actual else n + k * m
    terms = [multiply_laurent(interior_composition_polynomial(k, s),
                              weighted_ell_component_polynomial(m, s, shifted))
             for s in range(m + 1)]
    return shift_laurent(add_laurent(*terms), base + k * weight_value(weight, 1))


def suffix_source_polynomial(Z: str, n: int, k: int) -> tuple:
    return suffix_fixed_polynomial(Z, n, k, False)


def suffix_actual_polynomial(Z: str, n: int, k: int) -> tuple:
    return suffix_fixed_polynomial(Z, n, k, True)


@lru_cache(maxsize=None)
def enumerated_weighted_distributions(n: int, weight: tuple) -> dict:
    require(type(n) is int and n >= 0, n)
    require_weight(weight)
    answer = collections.defaultdict(collections.Counter)
    for word in dyck_words(n):
        value = ell(word) + height_linear_functional(word, weight)
        answer[components(word)][value] += 1
    return {key: canonical_laurent(value) for key, value in answer.items()}


@lru_cache(maxsize=None)
def enumerated_suffix_distributions(Z: str, n: int) -> dict:
    dyck_components(Z)
    require(type(n) is int and n >= 0, n)
    source = collections.defaultdict(collections.Counter)
    actual = collections.defaultdict(collections.Counter)
    for word in dyck_words(n):
        k = components(word)
        source_value, actual_value = kernel_values(Z, word)
        source[k][source_value] += 1
        actual[k][actual_value] += 1
    return {
        "source": {key: canonical_laurent(value) for key, value in source.items()},
        "actual": {key: canonical_laurent(value) for key, value in actual.items()},
    }


def component_values(n: int):
    return (0,) if n == 0 else range(1, n + 1)


def fixed_suffix_word_replay() -> dict:
    digest = hashlib.sha256()
    suffix_rows = []
    total_pairs = total_crossings = total_interiors = 0
    for Z in fixed_suffixes():
        left, right = suffix_weights(Z)
        suffix_digest = hashlib.sha256()
        pair_count = 0
        for n in range(1, max(WORD_ORDERS) + 1):
            for word in dyck_words(n):
                direct_left = cross_words(Z, word)
                direct_right = cross_words(word, Z)
                require(height_linear_functional(word, left) == direct_left,
                        (Z, word, "lambda"))
                require(height_linear_functional(word, right) == direct_right,
                        (Z, word, "mu"))
                ell_value, source, actual = suffix_interior_kernel_values(Z, word)
                row = {
                    "Z": Z, "A": word, "ell": ell_value,
                    "X_ZA": direct_left, "X_AZ": direct_right,
                    "source": source, "actual": actual,
                }
                suffix_digest.update(canonical_bytes(row))
                digest.update(canonical_bytes(row))
                pair_count += 1
        suffix_rows.append({
            "Z": Z, "nonempty_suffix_word_pairs": pair_count,
            "rows_sha256": suffix_digest.hexdigest(),
        })
        total_pairs += pair_count
        total_crossings += 2 * pair_count
        total_interiors += 2 * pair_count
    require(total_pairs == 9 * 6917, total_pairs)
    return {
        "word_orders": list(range(1, max(WORD_ORDERS) + 1)),
        "suffix_count": len(fixed_suffixes()),
        "nonempty_suffix_word_pairs": total_pairs,
        "ordered_crossing_identity_checks": total_crossings,
        "primitive_height_linear_identity_checks": total_crossings,
        "interior_source_actual_value_checks": total_interiors,
        "suffix_rows": suffix_rows, "rows_sha256": digest.hexdigest(),
        "all_ordered_crossings_match_suffix_weights": True,
        "all_interior_source_actual_formulas_match_direct_kernel_values": True,
        "finite_replay_not_the_proof_of_arbitrary_suffix_word_identities": True,
    }


def weighted_G_replay() -> dict:
    digest = hashlib.sha256()
    variant_rows = []
    checks = word_checks = distribution_rows = 0
    for Z in fixed_suffixes():
        left, right = suffix_weights(Z)
        variants = (left, right, shift_weight(left), shift_weight(right))
        for name, weight in zip(WEIGHT_VARIANTS, variants):
            variant_digest = hashlib.sha256()
            variant_checks = variant_words = variant_distribution_rows = 0
            for n in WORD_ORDERS:
                direct = enumerated_weighted_distributions(n, weight)
                for k in component_values(n):
                    predicted = weighted_ell_component_polynomial(n, k, weight)
                    enumerated = direct.get(k, ())
                    require(predicted == enumerated,
                            (Z, name, n, k, predicted, enumerated))
                    row = {"Z": Z, "weight_name": name, "n": n, "k": k,
                           "polynomial": enumerated}
                    variant_digest.update(canonical_bytes(row))
                    digest.update(canonical_bytes(row))
                    variant_checks += 1
                    variant_words += sum(coefficient for exponent, coefficient in enumerated)
                    variant_distribution_rows += len(enumerated)
            variant_rows.append({
                "Z": Z, "weight_name": name, "weight": sparse_weight(weight),
                "distribution_checks": variant_checks,
                "word_checks": variant_words,
                "distribution_rows": variant_distribution_rows,
                "rows_sha256": variant_digest.hexdigest(),
            })
            checks += variant_checks
            word_checks += variant_words
            distribution_rows += variant_distribution_rows
    require((checks, word_checks) == (1656, 249048), (checks, word_checks))
    return {
        "orders": list(WORD_ORDERS), "weight_variants": list(WEIGHT_VARIANTS),
        "weighted_distribution_checks": checks,
        "weighted_word_checks": word_checks,
        "weighted_distribution_rows": distribution_rows,
        "variant_count": len(variant_rows), "variant_rows": variant_rows,
        "rows_sha256": digest.hexdigest(),
        "weighted_recurrence": "G^rho_(n,k)=q^(k(n-k)+k rho(1))*sum_s [s+k-1 choose k-1]_(q^-1)*G^(rho^+)_(n-k,s)",
        "all_weighted_recurrence_rows_match_direct_word_enumeration": True,
        "finite_replay_not_the_proof_of_arbitrary_weighted_recurrence": True,
    }


def fixed_suffix_distribution_replay() -> dict:
    digest = hashlib.sha256()
    suffix_rows = []
    stored = []
    cells = directional_checks = source_words = actual_words = distribution_rows = 0
    for Z in fixed_suffixes():
        suffix_digest = hashlib.sha256()
        suffix_cells = 0
        for n in WORD_ORDERS:
            direct = enumerated_suffix_distributions(Z, n)
            for k in component_values(n):
                source = suffix_source_polynomial(Z, n, k)
                actual = suffix_actual_polynomial(Z, n, k)
                direct_source = direct["source"].get(k, ())
                direct_actual = direct["actual"].get(k, ())
                require(source == direct_source,
                        (Z, n, k, "source", source, direct_source))
                require(actual == direct_actual,
                        (Z, n, k, "actual", actual, direct_actual))
                require(all(exponent >= 0 for exponent, coefficient in source + actual),
                        (Z, n, k, "negative fixed-suffix exponent"))
                row = {"Z": Z, "n": n, "k": k,
                       "source": direct_source, "actual": direct_actual}
                suffix_digest.update(canonical_bytes(row))
                digest.update(canonical_bytes(row))
                cells += 1
                suffix_cells += 1
                directional_checks += 2
                source_words += sum(coefficient for exponent, coefficient in direct_source)
                actual_words += sum(coefficient for exponent, coefficient in direct_actual)
                distribution_rows += len(direct_source) + len(direct_actual)
                if n <= STORED_POLYNOMIAL_ORDER:
                    stored.append({"Z": Z, "n": n, "k": k,
                                   "source_polynomial": sparse_polynomial(direct_source),
                                   "actual_polynomial": sparse_polynomial(direct_actual)})
        suffix_rows.append({"Z": Z, "distribution_cells": suffix_cells,
                            "rows_sha256": suffix_digest.hexdigest()})
    require((cells, directional_checks) == (414, 828), (cells, directional_checks))
    require(source_words == actual_words == 9 * 6918, (source_words, actual_words))
    return {
        "orders": list(WORD_ORDERS), "distribution_cells": cells,
        "directional_distribution_checks": directional_checks,
        "source_word_checks": source_words, "actual_word_checks": actual_words,
        "nonempty_word_checks_per_direction": source_words - len(fixed_suffixes()),
        "distribution_rows": distribution_rows,
        "suffix_rows": suffix_rows, "rows_sha256": digest.hexdigest(),
        "stored_polynomial_order": STORED_POLYNOMIAL_ORDER,
        "base_polynomials": stored,
        "source_formula": "S_(Z,n,k)=q^(n+k(n-k)+k lambda_Z(1))*sum_s B_(k,s)*G^(lambda_Z^+)_(n-k,s)",
        "actual_formula": "A_(Z,n,k)=q^((k+1)(n-k)+k mu_Z(1))*sum_s B_(k,s)*G^(mu_Z^+)_(n-k,s)",
        "all_fixed_suffix_source_actual_formulas_match_direct_enumeration": True,
        "finite_replay_not_the_proof_of_arbitrary_fixed_suffix_formulas": True,
    }


def constant_tail_and_specialization_replay() -> dict:
    digest = hashlib.sha256()
    constant_checks = epsilon_checks = empty_checks = star_checks = 0
    epsilon = finite_weight((0,), 1)
    for n in EXTENDED_ORDERS:
        for k in component_values(n):
            base = ell_component_polynomial(n, k)
            for tail in SUFFIX_ORDERS:
                constant = finite_weight((), tail)
                predicted = weighted_ell_component_polynomial(n, k, constant)
                expected = shift_laurent(base, tail * n)
                require(predicted == expected, (n, k, tail, predicted, expected))
                constant_checks += 1
            epsilon_value = weighted_ell_component_polynomial(n, k, epsilon)
            epsilon_expected = shift_laurent(base, n - k)
            require(epsilon_value == epsilon_expected,
                    (n, k, "epsilon", epsilon_value, epsilon_expected))
            epsilon_checks += 1

            empty_source = suffix_source_polynomial("", n, k)
            empty_actual = suffix_actual_polynomial("", n, k)
            require(empty_source == shift_laurent(base, n), (n, k, "empty source"))
            require(empty_actual == shift_laurent(base, n - k), (n, k, "empty actual"))
            empty_checks += 2

            star_source = suffix_source_polynomial("10", n, k)
            star_actual = suffix_actual_polynomial("10", n, k)
            require(star_source == star_source_polynomial(n, k), (n, k, "star source"))
            require(star_actual == star_actual_polynomial(n, k), (n, k, "star actual"))
            star_checks += 2
            digest.update(canonical_bytes({
                "n": n, "k": k, "G": base,
                "epsilon": epsilon_value, "empty_source": empty_source,
                "empty_actual": empty_actual, "star_source": star_source,
                "star_actual": star_actual,
            }))
    require((constant_checks, epsilon_checks, empty_checks, star_checks) ==
            (484, 121, 242, 242),
            (constant_checks, epsilon_checks, empty_checks, star_checks))
    return {
        "orders": list(EXTENDED_ORDERS), "component_cells": 121,
        "constant_tails": list(SUFFIX_ORDERS),
        "constant_tail_checks": constant_checks,
        "epsilon_checks": epsilon_checks,
        "empty_suffix_direction_checks": empty_checks,
        "star_direction_checks": star_checks,
        "rows_sha256": digest.hexdigest(),
        "constant_tail_formula": "G^L_(n,k)=q^(L*n)*G_(n,k)",
        "epsilon_definition": "epsilon(1)=0 and epsilon(t)=1 for t>=2",
        "epsilon_formula": "G^epsilon_(n,k)=q^(n-k)*G_(n,k)",
        "empty_specializations": "S_(empty,n,k)=q^n*G_(n,k); A_(empty,n,k)=q^(n-k)*G_(n,k)",
        "star_weights": "lambda_star=(0,1,1,...); mu_star=(0,0,1,1,...); lambda_star^+=1; mu_star^+=epsilon",
        "extended_checks_use_proved_G_recurrence_not_direct_word_enumeration": True,
        "all_constant_tail_and_old_specialization_checks_match": True,
    }


def fixed_suffix_inequality_obstruction() -> dict:
    cases = []
    for n, k in ((1, 1), (3, 1)):
        source = suffix_source_polynomial("10", n, k)
        actual = suffix_actual_polynomial("10", n, k)
        direct = enumerated_suffix_distributions("10", n)
        require(source == direct["source"][k], (n, k, "source"))
        require(actual == direct["actual"][k], (n, k, "actual"))
        require(source != actual, (n, k, source, actual))
        cases.append({"Z": "10", "n": n, "k": k,
                      "source_polynomial": sparse_polynomial(source),
                      "actual_polynomial": sparse_polynomial(actual)})
    n = 3
    source_layer = add_laurent(*[suffix_source_polynomial("10", n, k)
                                 for k in component_values(n)])
    actual_layer = add_laurent(*[suffix_actual_polynomial("10", n, k)
                                 for k in component_values(n)])
    require(source_layer != actual_layer, (source_layer, actual_layer))
    return {
        "component_cases": cases,
        "star_height_three_source_layer": sparse_polynomial(source_layer),
        "star_height_three_actual_layer": sparse_polynomial(actual_layer),
        "fixed_suffix_source_actual_polynomials_equal": False,
        "separate_closed_forms_imply_equality": False,
        "reason": "At Z=10,n=k=1 the source polynomial is q and the actual polynomial is 1; their separate finite recursive closed forms do not assert equality or a joint cancellation theorem.",
    }


def build_analysis() -> dict:
    weights = suffix_weight_replay()
    words = fixed_suffix_word_replay()
    weighted = weighted_G_replay()
    fixed = fixed_suffix_distribution_replay()
    tails = constant_tail_and_specialization_replay()
    obstruction = fixed_suffix_inequality_obstruction()
    summary = {
        "fixed_suffix_ordered_crossing_height_linear_law_proved": True,
        "primitive_interior_height_linear_shift_law_proved": True,
        "weighted_ell_component_q_binomial_shift_recurrence_proved": True,
        "arbitrary_fixed_suffix_source_aggregate_closed_form_proved": True,
        "arbitrary_fixed_suffix_actual_aggregate_closed_form_proved": True,
        "finite_nontrivial_weight_layers_and_explicit_constant_tail_proved": True,
        "empty_suffix_specialization_recovered": True,
        "star_source_and_actual_specializations_recovered": True,
        "fixed_suffix_source_actual_polynomials_equal": False,
        "fixed_suffix_joint_source_actual_cancellation_proved": False,
        "variable_suffix_full_source_actual_kernel_closed": False,
        "base_height_profile_cut_transform_recursively_closed": False,
        "full_ell_and_ordered_crossing_Catalan_recursion_proved": False,
        "full_source_actual_kernel_Catalan_recursion_proved": False,
        "cross_defect_Catalan_telescope_closed": False,
        "arbitrary_component_defect_vanishing_proved": False,
        "defect_seven_arbitrary_order_identity_or_closed_form_proved": False,
        "short_Gaussian_formula_proved": False,
        "original_problem_solved": False,
        "nonempty_suffix_word_pairs": words["nonempty_suffix_word_pairs"],
        "weighted_distribution_checks": weighted["weighted_distribution_checks"],
        "fixed_suffix_directional_distribution_checks": fixed["directional_distribution_checks"],
        "constant_tail_checks": tails["constant_tail_checks"],
        "star_extended_direction_checks": tails["star_direction_checks"],
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {
        "schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "arbitrary fixed-suffix source and actual aggregate polynomials computed separately by a one-height-weight ell triangle, its strict height-decreasing q-binomial shift recurrence, and finite constant tails, with source-actual inequality and all larger open boundaries retained",
        "suffix_weight_replay": weights,
        "fixed_suffix_word_replay": words,
        "weighted_G_replay": weighted,
        "fixed_suffix_distribution_replay": fixed,
        "constant_tail_and_specialization_replay": tails,
        "fixed_suffix_inequality_obstruction": obstruction,
        "summary": summary,
        "exact_formula": {
            "height_linear": "H_rho(A)=sum_(t in b(A)) rho(t); rho^+(t)=rho(t+1)",
            "suffix_weights": "lambda_Z(t)=h_Z-N_Z(t)-N_Z(t+1); mu_Z(t)=h_Z-N_Z(t)-N_Z(t-1)",
            "ordered_crossings": "X(Z,A)=H_(lambda_Z)(A); X(A,Z)=H_(mu_Z)(A)",
            "primitive_coordinate_shift": "b(prod_i(1U_i0))=union_i({1} union (b(U_i)+1))",
            "primitive_height_linear": "A=prod_i(1U_i0),D=prod_iU_i,c(A)=k: H_rho(A)=k*rho(1)+H_(rho^+)(D)",
            "weighted_triangle": "G^rho_(n,k)=sum_(h(A)=n,c(A)=k) q^(ell(A)+H_rho(A)); G^rho_(0,0)=1",
            "weighted_recurrence": "G^rho_(n,k)=q^(k(n-k)+k*rho(1))*sum_(s=0)^(n-k) [s+k-1 choose k-1]_(q^-1)*G^(rho^+)_(n-k,s)",
            "constant_tail": "G^L_(n,k)=q^(L*n)*G_(n,k)",
            "source_kernel": "s_Z(A)=ell(A)+h(A)+X(Z,A)",
            "actual_kernel": "a_Z(A)=ell(A)+e(A)+X(A,Z)",
            "interior_source": "s_Z(A)=ell(D)+(k+1)m+k+k*lambda_Z(1)-sum_i(k-i)c_i+H_(lambda_Z^+)(D)",
            "interior_actual": "a_Z(A)=ell(D)+(k+1)m+k*mu_Z(1)-sum_i(k-i)c_i+H_(mu_Z^+)(D)",
            "fixed_suffix_source": "S_(Z,n,k)=q^(n+k(n-k)+k*lambda_Z(1))*sum_(s=0)^(n-k) B_(k,s)*G^(lambda_Z^+)_(n-k,s)",
            "fixed_suffix_actual": "A_(Z,n,k)=q^((k+1)(n-k)+k*mu_Z(1))*sum_(s=0)^(n-k) B_(k,s)*G^(mu_Z^+)_(n-k,s)",
            "composition_factor": "B_(k,s)=[s+k-1 choose k-1]_(q^-1)",
            "finite_tails": "lambda_Z(t)=h_Z for t>max b(Z); mu_Z(t)=h_Z for t>max b(Z)+1",
            "empty_specialization": "S_(empty,n,k)=q^n*G_(n,k); A_(empty,n,k)=q^(n-k)*G_(n,k)",
            "star_specialization": "lambda_star^+=1 and mu_star^+=epsilon; G^epsilon_(n,k)=q^(n-k)*G_(n,k), recovering round-259 source and actual formulas",
            "source_actual_counterexample": "Z=10,n=k=1: S=q but A=1",
        },
        "scope_boundary": [
            "The primitive height-linear identity, weighted recurrence, finite constant tails, and separate fixed-suffix source/actual formulas are proved for arbitrary Dyck suffixes and words; finite rows only replay the implementation.",
            "The two aggregate polynomial families are separately computable for every fixed suffix. They are not generally equal, and no joint source-actual cancellation or joint transform is claimed.",
            "The result does not close a variable-suffix or shared-K full source-actual kernel, the base two-sided height-profile cut transform, or the full joint ell-and-two-crossing Catalan recursion.",
            "No cross-defect Catalan telescope, arbitrary component-defect vanishing, defect-seven arbitrary-order closure, or short Gaussian formula is proved.",
            "General fixed (j,a), fixed (j,a,S), global zero defect, the common target value, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, a natural area partner, and the original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 260)),
        "safety_and_honesty": [
            "Branch 01 and every round <=259 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only height weights, primitive decompositions, exact integer Laurent polynomials, and direct enumeration are used.",
        ],
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), f"refuse to overwrite existing witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    raw = Path(path).read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), (str(path), "noncanonical witness"))
    require(saved == build_analysis(), (str(path), "witness differs from fresh construction"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness(args.witness)
        return
    result = build_analysis()
    raw = canonical_bytes(result)
    if args.write:
        write_new(result, args.witness)
    sys.stdout.buffer.write(raw)


if __name__ == "__main__":
    main()
