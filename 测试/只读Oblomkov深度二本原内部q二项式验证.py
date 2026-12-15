#!/usr/bin/env python3
"""Independent round-259 verifier; no project modules are imported.

Every balanced word is filtered and sorted independently.  Coordinates, dinv,
ordered crossings, primitive interiors and all polynomial formulas are rebuilt
from definitions.  The q-binomial factor is independently constructed as a
complete homogeneous symmetric polynomial.  The saved target is read only by
--verify after a fresh construction, never to manufacture a formula.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import itertools
import json
import math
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


def rotation_decomposition(word: str) -> tuple[str, str, str]:
    factors = dyck_components(word)
    require(factors, word)
    W = factors[0][1:-1]
    A0 = "".join(factors[1:])
    return A0 + W, W, A0


def star_kernel_values(word: str) -> tuple[int, int, int]:
    h = len(word) // 2
    excess = total_excess(word)
    N2 = height_counts(word)[2]
    require(cross_words("10", word) == excess, word)
    require(cross_words(word, "10") == excess - N2, word)
    return ell(word) + h + excess, ell(word) + 2 * excess - N2, N2


def sparse_polynomial(rows) -> list[list[int]]:
    return [list(row) for row in rows]


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-primitive-interior-q-binomial.json"
ROUND = 259
SECTION = 265
WORD_ORDERS = tuple(range(10))
TRANSFORM_ORDERS = tuple(range(16))
STORED_POLYNOMIAL_ORDER = 5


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


def ell_component_transform_polynomial(n: int, k: int) -> tuple:
    """q^(k(n-k)) sum_s G_(n-k,s) [s+k-1 choose k-1]_(q^-1)."""
    require(type(n) is int and n >= 0 and type(k) is int and k >= 0, (n, k))
    if n == 0:
        return ((0, 1),) if k == 0 else ()
    if not 1 <= k <= n:
        return ()
    m = n - k
    terms = [multiply_laurent(ell_component_polynomial(m, s),
                              interior_composition_polynomial(k, s))
             for s in range(m + 1)]
    return shift_laurent(add_laurent(*terms), k * m)


def ell_n2_polynomial(n: int, k: int, s: int) -> tuple:
    """H_(n,k,s): joint ell distribution at c(A)=k and N_2(A)=s."""
    require(type(n) is int and n >= 0 and type(k) is int and k >= 0 and
            type(s) is int and s >= 0, (n, k, s))
    if n == 0:
        return ((0, 1),) if k == s == 0 else ()
    if not 1 <= k <= n or not 0 <= s <= n - k:
        return ()
    m = n - k
    base = shift_laurent(ell_component_polynomial(m, s), k * m)
    return multiply_laurent(base, interior_composition_polynomial(k, s))


def star_source_polynomial(n: int, k: int) -> tuple:
    require(type(n) is int and n >= 0 and type(k) is int and k >= 0, (n, k))
    return shift_laurent(ell_component_polynomial(n, k), 2 * n - k)


def star_actual_polynomial(n: int, k: int) -> tuple:
    """Aggregate q^(ell(A)+2e(A)-N_2(A)) at h(A)=n and c(A)=k."""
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


@lru_cache(maxsize=None)
def enumerated_distributions(n: int) -> dict:
    require(type(n) is int and n >= 0, n)
    joint = collections.defaultdict(collections.Counter)
    source = collections.defaultdict(collections.Counter)
    actual = collections.defaultdict(collections.Counter)
    for word in dyck_words(n):
        k = components(word)
        source_value, actual_value, N2 = star_kernel_values(word)
        joint[k, N2][ell(word)] += 1
        source[k][source_value] += 1
        actual[k][actual_value] += 1
    return {
        "joint": {key: canonical_laurent(value) for key, value in joint.items()},
        "source": {key: canonical_laurent(value) for key, value in source.items()},
        "actual": {key: canonical_laurent(value) for key, value in actual.items()},
    }


def enumerated_ell_n2_polynomial(n: int, k: int, s: int) -> tuple:
    return enumerated_distributions(n)["joint"].get((k, s), ())


def enumerated_star_polynomial(n: int, k: int, actual: bool = False) -> tuple:
    key = "actual" if actual else "source"
    return enumerated_distributions(n)[key].get(k, ())


def primitive_interiors(word: str) -> tuple:
    factors = dyck_components(word)
    require(factors, word)
    interiors = tuple(factor[1:-1] for factor in factors)
    require(all(factor == "1" + interior + "0"
                for factor, interior in zip(factors, interiors)), word)
    return interiors


def primitive_cross_value(left: str, right: str) -> int:
    """X(1U0,1V0)=X(U,V)+h(U)+h(V)-c(U)."""
    require(len(dyck_components(left)) == 1 and
            len(dyck_components(right)) == 1, (left, right))
    U, V = left[1:-1], right[1:-1]
    predicted = (cross_words(U, V) + len(U) // 2 + len(V) // 2 - components(U))
    require(predicted == cross_words(left, right), (left, right, predicted))
    return predicted


def interior_kernel_values(word: str) -> tuple[int, int, int, int]:
    """Return ell,N2,source,actual from the primitive-interior identity."""
    interiors = primitive_interiors(word)
    k = len(interiors)
    D = "".join(interiors)
    m = len(D) // 2
    ell_value = (ell(D) + k * m -
                 sum((k - i) * components(U) for i, U in enumerate(interiors, 1)))
    N2 = components(D)
    source = ell_value + len(word) // 2 + m
    actual = ell_value + 2 * m - N2
    direct_source, direct_actual, direct_N2 = star_kernel_values(word)
    require(ell_value == ell(word), (word, ell_value, ell(word)))
    require(N2 == direct_N2 == height_counts(word)[2], (word, N2, direct_N2))
    require((source, actual) == (direct_source, direct_actual),
            (word, source, actual, direct_source, direct_actual))
    return ell_value, N2, source, actual


def rotation_n2_value(word: str) -> int:
    """For A=(1W0)A0, N_A(2)=c(W)+N_A0(2)."""
    B, W, A0 = rotation_decomposition(word)
    del B
    value = components(W) + height_counts(A0)[2]
    require(value == height_counts(word)[2], (word, value))
    return value


def primitive_interior_replay() -> dict:
    order_rows = []
    total_words = total_pairs = total_keys = 0
    for n in WORD_ORDERS:
        digest = hashlib.sha256()
        word_count = pair_count = key_count = 0
        if n == 0:
            require(interior_composition_polynomial(1, 0) == ((0, 1),), n)
        for k in range(1, n + 1):
            seen = set()
            words = [word for word in dyck_words(n) if components(word) == k]
            for word in words:
                interiors = primitive_interiors(word)
                D = "".join(interiors)
                composition = tuple(components(U) for U in interiors)
                key = (D, composition)
                require(key not in seen, (n, k, key))
                seen.add(key)
                ell_value, N2, source, actual = interior_kernel_values(word)
                require(rotation_n2_value(word) == N2, word)
                factors = dyck_components(word)
                for i in range(k):
                    for j in range(i + 1, k):
                        primitive_cross_value(factors[i], factors[j])
                        pair_count += 1
                digest.update(canonical_bytes({
                    "A": word, "D": D, "interior_component_counts": composition,
                    "ell": ell_value, "N2": N2, "source": source, "actual": actual,
                }))
                word_count += 1
            possible = sum(math.comb(components(D) + k - 1, k - 1)
                           for D in dyck_words(n - k))
            require(len(seen) == len(words) == possible, (n, k, len(seen), len(words), possible))
            key_count += len(seen)
        order_rows.append({
            "semilength": n, "word_checks": word_count,
            "primitive_ordered_cross_checks": pair_count,
            "unique_D_and_composition_keys": key_count,
            "rows_sha256": digest.hexdigest(),
        })
        total_words += word_count
        total_pairs += pair_count
        total_keys += key_count
    return {
        "orders": list(WORD_ORDERS), "word_checks": total_words,
        "primitive_ordered_cross_checks": total_pairs,
        "unique_D_and_composition_keys": total_keys,
        "rotation_N2_cut_checks": total_words, "orders_detail": order_rows,
        "all_nonempty_words_match_interior_ell_N2_source_actual_identities": True,
        "all_D_and_weak_composition_keys_are_unique_and_complete": True,
        "all_rotation_N2_cut_values_match": True,
        "finite_replay_not_the_proof_of_arbitrary_word_identities": True,
    }


def closed_form_replay() -> dict:
    joint_digest = hashlib.sha256()
    star_digest = hashlib.sha256()
    transform_digest = hashlib.sha256()
    joint_checks = star_checks = word_checks = distribution_rows = 0
    stored = []
    for n in WORD_ORDERS:
        component_values = (0,) if n == 0 else range(1, n + 1)
        for k in component_values:
            m = n - k
            direct_source = enumerated_star_polynomial(n, k)
            direct_actual = enumerated_star_polynomial(n, k, True)
            predicted_source = star_source_polynomial(n, k)
            predicted_actual = star_actual_polynomial(n, k)
            require(predicted_source == direct_source, (n, k, "source"))
            require(predicted_actual == direct_actual,
                    (n, k, "actual", predicted_actual, direct_actual))
            require(all(exponent >= 0 for exponent, coefficient in predicted_actual),
                    (n, k, "Laurent actual"))
            transform = ell_component_transform_polynomial(n, k)
            require(transform == ell_component_polynomial(n, k), (n, k, "transform"))
            star_digest.update(canonical_bytes({
                "n": n, "k": k, "source": direct_source, "actual": direct_actual,
            }))
            star_checks += 1
            stored_joint = []
            for s in range(m + 1):
                predicted = ell_n2_polynomial(n, k, s)
                direct = enumerated_ell_n2_polynomial(n, k, s)
                require(predicted == direct, (n, k, s, predicted, direct))
                require(all(exponent >= 0 for exponent, coefficient in predicted),
                        (n, k, s, "Laurent joint"))
                joint_digest.update(canonical_bytes({
                    "n": n, "k": k, "N2": s, "polynomial": direct,
                }))
                joint_checks += 1
                word_checks += sum(coefficient for exponent, coefficient in direct)
                distribution_rows += len(direct)
                if n <= STORED_POLYNOMIAL_ORDER:
                    stored_joint.append({"N2": s, "polynomial": sparse_polynomial(direct)})
            if n <= STORED_POLYNOMIAL_ORDER:
                stored.append({
                    "n": n, "k": k,
                    "joint_ell_N2_polynomials": stored_joint,
                    "star_source_polynomial": sparse_polynomial(direct_source),
                    "star_actual_polynomial": sparse_polynomial(direct_actual),
                })
    transform_checks = 0
    for n in TRANSFORM_ORDERS:
        component_values = (0,) if n == 0 else range(1, n + 1)
        for k in component_values:
            transformed = ell_component_transform_polynomial(n, k)
            direct = ell_component_polynomial(n, k)
            require(transformed == direct, (n, k, "extended transform"))
            transform_digest.update(canonical_bytes({
                "n": n, "k": k, "polynomial": direct,
            }))
            transform_checks += 1
    return {
        "orders": list(WORD_ORDERS), "joint_distribution_checks": joint_checks,
        "joint_word_checks": word_checks, "joint_distribution_rows": distribution_rows,
        "star_distribution_checks": star_checks,
        "joint_rows_sha256": joint_digest.hexdigest(),
        "star_rows_sha256": star_digest.hexdigest(),
        "extended_G_transform_orders": list(TRANSFORM_ORDERS),
        "extended_G_transform_checks": transform_checks,
        "extended_G_transform_sha256": transform_digest.hexdigest(),
        "base_polynomials": stored,
        "joint_formula": "H_(n,k,s)=q^(k(n-k))*G_(n-k,s)*[s+k-1 choose k-1]_(q^-1)",
        "G_transform": "G_(n,k)=q^(k(n-k))*sum_s G_(n-k,s)*[s+k-1 choose k-1]_(q^-1)",
        "star_actual_formula": "A_star_(n,k)=q^((k+2)(n-k))*sum_s q^(-s)*G_(n-k,s)*[s+k-1 choose k-1]_(q^-1)",
        "all_joint_and_star_formulas_match_direct_enumeration": True,
        "extended_transform_checks_use_the_proved_G_recurrence_not_direct_word_enumeration": True,
        "finite_replay_not_the_proof_of_arbitrary_closed_forms": True,
    }


def transpose_symmetry_obstruction() -> dict:
    for n in (1, 2):
        for k in range(1, n + 1):
            for s in range(1, n - k + 1):
                require(ell_n2_polynomial(n, k, s) == ell_n2_polynomial(n, s, k),
                        (n, k, s))
    left = ell_n2_polynomial(3, 2, 1)
    right = ell_n2_polynomial(3, 1, 2)
    require(left == ((1, 1), (2, 1)), left)
    require(right == ((2, 1),), right)
    require(left == enumerated_ell_n2_polynomial(3, 2, 1), left)
    require(right == enumerated_ell_n2_polynomial(3, 1, 2), right)
    return {
        "claimed_false_symmetry": "H_(n,k,s)=H_(n,s,k)",
        "minimal_failure_semilength": 3,
        "left_n_k_N2": [3, 2, 1], "right_n_k_N2": [3, 1, 2],
        "left_polynomial": sparse_polynomial(left),
        "right_polynomial": sparse_polynomial(right),
        "left_words": ["101100", "110010"], "right_words": ["110100"],
        "c_N2_transpose_symmetry": False,
        "reason": "H_(3,2,1)=q+q^2 but H_(3,1,2)=q^2; lower-order coincidences do not prove a symmetry.",
    }


def pointwise_obstruction() -> dict:
    left, right = "10110100", "11100010"
    states = [(len(word) // 2, components(word), ell(word)) for word in (left, right)]
    require(states[0] == states[1] == (4, 2, 4), states)
    source_left, actual_left, N2_left = star_kernel_values(left)
    source_right, actual_right, N2_right = star_kernel_values(right)
    require((N2_left, N2_right) == (2, 1), (N2_left, N2_right))
    require(source_left == source_right == 10, (source_left, source_right))
    require((actual_left, actual_right) == (6, 7), (actual_left, actual_right))
    return {
        "words": [left, right], "shared_h_c_ell": [4, 2, 4],
        "N2_values": [N2_left, N2_right], "source_values": [source_left, source_right],
        "actual_values": [actual_left, actual_right],
        "pointwise_h_c_ell_determines_star_actual": False,
        "aggregate_star_actual_polynomial_determined_by_full_G_triangle": True,
        "reason": "The pointwise obstruction survives, while aggregation over all words is closed by primitive interiors and q-binomial composition sums.",
    }


def build_analysis() -> dict:
    words = primitive_interior_replay()
    closed = closed_form_replay()
    transpose = transpose_symmetry_obstruction()
    pointwise = pointwise_obstruction()
    summary = {
        "primitive_ordered_cross_interior_law_proved": True,
        "rotation_N2_cut_law_proved": True,
        "ell_N2_primitive_interior_identity_proved": True,
        "D_and_weak_composition_bijection_proved": True,
        "joint_h_c_ell_N2_q_binomial_closed_form_proved": True,
        "scalar_G_interior_q_binomial_transform_proved": True,
        "star_source_kernel_determined_by_scalar_triangle": True,
        "star_actual_aggregate_closed_form_proved": True,
        "aggregate_star_actual_polynomial_determined_by_full_G_triangle": True,
        "pointwise_h_c_ell_determines_star_actual": False,
        "c_N2_transpose_symmetry": False,
        "base_height_profile_cut_transform_recursively_closed": False,
        "full_ell_and_ordered_crossing_Catalan_recursion_proved": False,
        "full_source_actual_kernel_Catalan_recursion_proved": False,
        "cross_defect_Catalan_telescope_closed": False,
        "arbitrary_component_defect_vanishing_proved": False,
        "defect_seven_arbitrary_order_identity_or_closed_form_proved": False,
        "short_Gaussian_formula_proved": False,
        "original_problem_solved": False,
        "primitive_interior_word_checks": words["word_checks"],
        "joint_distribution_checks": closed["joint_distribution_checks"],
        "star_distribution_checks": closed["star_distribution_checks"],
        "extended_G_transform_checks": closed["extended_G_transform_checks"],
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {
        "schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "primitive-interior ordered crossing and ell/N2 identities, a D-and-composition bijection, exact q-binomial formulas for the joint h/c/ell/N2 distribution and scalar G transform, and an aggregate closed form for the star actual kernel, with pointwise and false-symmetry obstructions retained",
        "primitive_interior_word_replay": words,
        "q_binomial_closed_form_replay": closed,
        "transpose_symmetry_obstruction": transpose,
        "pointwise_star_actual_obstruction": pointwise,
        "summary": summary,
        "exact_formula": {
            "primitive_wrapper": "P=1U0: ell(P)=ell(U)+h(U), N_P(2)=c(U)",
            "primitive_ordered_cross": "X(1U0,1V0)=X(U,V)+h(U)+h(V)-c(U)",
            "rotation_N2": "A=(1W0)A0: N_A(2)=c(W)+N_A0(2)",
            "interior_ell": "A=prod_(i=1)^k(1U_i0), D=prod U_i, m=h(D): ell(A)=ell(D)+k*m-sum_i(k-i)c(U_i)",
            "interior_N2": "N_A(2)=c(D)=sum_i c(U_i), e(A)=m",
            "interior_actual": "a_star(A)=ell(D)+(k+2)m-sum_i(k-i+1)c(U_i)",
            "joint_ell_N2": "H_(n,k,s)=q^(k(n-k))*G_(n-k,s)*[s+k-1 choose k-1]_(q^-1)",
            "G_transform": "G_(n,k)=q^(k(n-k))*sum_s G_(n-k,s)*[s+k-1 choose k-1]_(q^-1)",
            "star_source": "S_star_(n,k)=q^(2n-k)G_(n,k)",
            "star_actual": "A_star_(n,k)=q^((k+2)(n-k))*sum_s q^(-s)*G_(n-k,s)*[s+k-1 choose k-1]_(q^-1)",
            "primitive_star_actual": "A_star_(n,1)=q^(3(n-1))*sum_s q^(-s)G_(n-1,s)",
            "transpose_counterexample": "H_(3,2,1)=q+q^2 but H_(3,1,2)=q^2",
        },
        "scope_boundary": [
            "The word identities, D-and-composition bijection, and displayed q-binomial formulas are proved for arbitrary Dyck words; finite rows are only replays.",
            "The round-258 words 10110100 and 11100010 still prove that a single word's star actual value is not determined by h,c,ell. The new theorem concerns the aggregate polynomial over all words and uses the full scalar G triangle.",
            "H_(n,k,s) is not symmetric in k and s: the minimal transpose failure is H_(3,2,1)=q+q^2 versus H_(3,1,2)=q^2.",
            "The star source and star actual aggregate polynomials are closed here. This is not a closed recursion for a general fixed suffix, the base two-sided height-profile cut transform, or the full source/actual kernel.",
            "No cross-defect Catalan telescope, arbitrary component-defect vanishing, defect-seven arbitrary-order closure, or short Gaussian formula is proved.",
            "General fixed (j,a), fixed (j,a,S), global zero defect, the common target value, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, a natural area partner, and the original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 259)),
        "safety_and_honesty": [
            "Branch 01 and every round <=258 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only primitive decompositions, exact integer Laurent polynomials, and direct enumeration are used.",
        ],
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), f"refuse to overwrite existing witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    raw = path.read_bytes()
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
