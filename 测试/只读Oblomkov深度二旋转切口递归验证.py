#!/usr/bin/env python3
"""Independent round-258 verifier; no project modules are imported.

Every balanced word is filtered and sorted independently.  Coordinates, dinv,
ordered crossings, rotation fibers, height profiles, and all recurrences are
rebuilt from definitions.  The saved target is read only by --verify after a
fresh construction, never to manufacture a formula.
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


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-rotation-cut-recursion.json"
ROUND = 258
SECTION = 264
ROTATION_ORDERS = tuple(range(9))
POLYNOMIAL_ORDERS = tuple(range(10))
SUFFIX_ORDERS = tuple(range(4))
SUFFIX_WORD_ORDERS = tuple(range(1, 9))
FUNCTIONAL_EQUATION_ORDER = 10
STORED_POLYNOMIAL_ORDER = 6


def polynomial_counter(rows) -> collections.Counter:
    answer = collections.Counter()
    for exponent, coefficient in rows:
        require(type(exponent) is int and exponent >= 0, rows)
        require(type(coefficient) is int and coefficient > 0, rows)
        answer[exponent] += coefficient
    return answer


def canonical_polynomial(counter: collections.Counter) -> tuple:
    return tuple((exponent, counter[exponent]) for exponent in sorted(counter)
                 if counter[exponent])


def shift_polynomial(rows, shift: int) -> tuple:
    require(type(shift) is int and shift >= 0, shift)
    return tuple((exponent + shift, coefficient) for exponent, coefficient in rows)


def add_polynomials(left, right) -> tuple:
    answer = polynomial_counter(left)
    answer.update(polynomial_counter(right))
    return canonical_polynomial(answer)


def sparse_polynomial(rows) -> list[list[int]]:
    return [list(row) for row in rows]


@lru_cache(maxsize=None)
def ell_component_polynomial(n: int, c: int) -> tuple:
    """G_{n,c}(q), from G_{n,c}=q^(n-c)G_(n-1,c-1)+qG_(n,c+1)."""
    require(type(n) is int and n >= 0 and type(c) is int and c >= 0, (n, c))
    if n == 0:
        return ((0, 1),) if c == 0 else ()
    if not 1 <= c <= n:
        return ()
    left = shift_polynomial(ell_component_polynomial(n - 1, c - 1), n - c)
    right = shift_polynomial(ell_component_polynomial(n, c + 1), 1)
    return add_polynomials(left, right)


def enumerated_ell_component_polynomial(n: int, c: int) -> tuple:
    require(type(n) is int and n >= 0 and type(c) is int and c >= 0, (n, c))
    answer = collections.Counter()
    for word in dyck_words(n):
        if components(word) == c:
            answer[ell(word)] += 1
    return canonical_polynomial(answer)


def rotation_decomposition(word: str) -> tuple[str, str, str]:
    """Return B=A0W, W, A0 for word=(1W0)A0."""
    factors = dyck_components(word)
    require(factors, word)
    W = factors[0][1:-1]
    A0 = "".join(factors[1:])
    return A0 + W, W, A0


def rotation_inverse(word: str, r: int) -> str:
    """Split word=A0W after r components and return (1W0)A0."""
    factors = dyck_components(word)
    require(type(r) is int and 0 <= r <= len(factors), (word, r))
    A0 = "".join(factors[:r])
    W = "".join(factors[r:])
    return "1" + W + "0" + A0


def height_counts(word: str) -> collections.Counter:
    dyck_components(word)
    return collections.Counter(b_values(word))


def height_functional(word: str, weight) -> int:
    return sum(weight(t) for t in b_values(word))


def rotation_profile(word: str) -> tuple:
    """Return actual and rotation-predicted height multiplicities."""
    B, W, A0 = rotation_decomposition(word)
    del B
    actual = height_counts(word)
    suffix = height_counts(W)
    prefix = height_counts(A0)
    predicted = collections.Counter()
    predicted[1] = 1 + prefix[1]
    maximum = max(actual, default=0)
    for t in range(2, maximum + 1):
        predicted[t] = suffix[t - 1] + prefix[t]
    rows = []
    for t in range(1, maximum + 1):
        require(actual[t] == predicted[t], (word, t, actual[t], predicted[t]))
        rows.append([t, actual[t], predicted[t]])
    return tuple(rows)


def rotation_cross_values(Z: str, word: str) -> tuple[int, int]:
    """Ordered crossings after first-return rotation, using the cut A0|W."""
    dyck_components(Z)
    B, W, A0 = rotation_decomposition(word)
    del B
    counts = height_counts(Z)
    hZ = len(Z) // 2

    def left_weight(t):
        return hZ - counts[t] - counts[t + 1]

    def right_weight(t):
        return hZ - counts[t] - counts[t - 1]

    left = (left_weight(1) + height_functional(W, lambda t: left_weight(t + 1))
            + height_functional(A0, left_weight))
    right = (right_weight(1) + height_functional(W, lambda t: right_weight(t + 1))
             + height_functional(A0, right_weight))
    require((left, right) == (cross_words(Z, word), cross_words(word, Z)),
            (Z, word, left, right))
    return left, right


def kernel_values(Z: str, word: str) -> tuple[int, int]:
    h = len(word) // 2
    return (ell(word) + h + cross_words(Z, word),
            ell(word) + total_excess(word) + cross_words(word, Z))


def rotation_kernel_values(Z: str, word: str) -> tuple[int, int]:
    B, W, A0 = rotation_decomposition(word)
    n = len(B) // 2
    r = components(A0)
    ell_value = ell(B) + n - r
    require(ell_value == ell(word), (word, B, ell_value, ell(word)))
    left, right = rotation_cross_values(Z, word)
    return ell_value + n + 1 + left, ell_value + n - r + right


def star_kernel_values(word: str) -> tuple[int, int, int]:
    h = len(word) // 2
    excess = total_excess(word)
    N2 = height_counts(word)[2]
    require(cross_words("10", word) == excess, word)
    require(cross_words(word, "10") == excess - N2, word)
    source = ell(word) + h + excess
    actual = ell(word) + 2 * excess - N2
    require((source, actual) == kernel_values("10", word), word)
    return source, actual, N2


def rotation_star_values(word: str) -> tuple[int, int]:
    B, W, A0 = rotation_decomposition(word)
    del W
    n = len(B) // 2
    r = components(A0)
    cB = components(B)
    source = ell(B) + 3 * n - 2 * r + 1
    actual = ell(B) + 3 * n - 2 * r - cB - height_counts(A0)[2]
    require((source, actual) == rotation_kernel_values("10", word), word)
    return source, actual


def star_source_polynomial(n: int, c: int) -> tuple:
    return shift_polynomial(ell_component_polynomial(n, c), 2 * n - c)


def enumerated_star_polynomial(n: int, c: int, actual: bool = False) -> tuple:
    answer = collections.Counter()
    for word in dyck_words(n):
        if components(word) == c:
            source, actual_value, N2 = star_kernel_values(word)
            del N2
            answer[actual_value if actual else source] += 1
    return canonical_polynomial(answer)


def rotation_star_polynomial(n: int, c: int, actual: bool = False) -> tuple:
    answer = collections.Counter()
    if n == 0:
        return enumerated_star_polynomial(n, c, actual)
    for word in dyck_words(n):
        if components(word) == c:
            source, actual_value = rotation_star_values(word)
            answer[actual_value if actual else source] += 1
    return canonical_polynomial(answer)


def rotation_replay() -> dict:
    order_rows = []
    total_records = total_coordinates = 0
    for n in ROTATION_ORDERS:
        digest = hashlib.sha256()
        seen = set()
        records = coordinates_checked = 0
        for B in dyck_words(n):
            for r in range(components(B) + 1):
                word = rotation_inverse(B, r)
                rotated, W, A0 = rotation_decomposition(word)
                require(rotated == B and components(A0) == r, (B, r, word))
                require(word == "1" + W + "0" + A0, word)
                require(len(word) // 2 == n + 1 and components(word) == r + 1,
                        (B, r, word))
                require(ell(word) == ell(B) + n - r, (B, r, word))
                require(ell(word) == ell(B) + total_excess(word), (B, r, word))
                profile = rotation_profile(word)
                coordinates_checked += len(profile)
                digest.update(canonical_bytes({
                    "B": B, "r": r, "A": word, "W": W, "A0": A0,
                    "ell_A": ell(word), "ell_B": ell(B),
                    "excess_A": total_excess(word), "height_profile": profile,
                }))
                seen.add(word)
                records += 1
        require(seen == set(dyck_words(n + 1)), n)
        require(records == len(dyck_words(n + 1)), (n, records))
        order_rows.append({
            "B_semilength": n, "A_semilength": n + 1,
            "inverse_fiber_records": records,
            "profile_coordinate_checks": coordinates_checked,
            "rows_sha256": digest.hexdigest(),
        })
        total_records += records
        total_coordinates += coordinates_checked
    return {
        "B_orders": list(ROTATION_ORDERS), "inverse_fiber_records": total_records,
        "profile_coordinate_checks": total_coordinates, "orders": order_rows,
        "all_inverse_fibers_cover_each_Dyck_word_exactly_once": True,
        "ell_rotation_excess_law_matches_every_record": True,
        "height_profile_rotation_law_matches_every_coordinate": True,
        "finite_replay_not_the_proof_of_arbitrary_rotation_laws": True,
    }


def _series_evaluation(order: int, mode: str) -> collections.Counter:
    answer = collections.Counter()
    for n in range(order + 1):
        component_values = (0,) if n == 0 else range(1, n + 1)
        for c in component_values:
            for exponent, coefficient in ell_component_polynomial(n, c):
                if mode == "one":
                    key = (n, 0, exponent + n)
                elif mode == "t_over_q":
                    key = (n, c, exponent + n - c)
                else:
                    raise VerificationError(mode)
                answer[key] += coefficient
    return collections.Counter({key: value for key, value in answer.items() if value})


def q_functional_equation_defect(order: int = FUNCTIONAL_EQUATION_ORDER) -> tuple:
    """Coefficients of (q-t)G-[q-t+zqtG_1-zt^2G_(t/q)] through z^order."""
    require(type(order) is int and order >= 0, order)
    F = collections.Counter()
    for n in range(order + 1):
        component_values = (0,) if n == 0 else range(1, n + 1)
        for c in component_values:
            for exponent, coefficient in ell_component_polynomial(n, c):
                F[n, c, exponent] += coefficient
    G1 = _series_evaluation(order, "one")
    Gtq = _series_evaluation(order, "t_over_q")
    lhs = collections.Counter()
    for (n, c, exponent), coefficient in F.items():
        lhs[n, c, exponent + 1] += coefficient
        lhs[n, c + 1, exponent] -= coefficient
    rhs = collections.Counter({(0, 0, 1): 1, (0, 1, 0): -1})
    for (n, c, exponent), coefficient in G1.items():
        rhs[n + 1, c + 1, exponent + 1] += coefficient
    for (n, c, exponent), coefficient in Gtq.items():
        rhs[n + 1, c + 2, exponent] -= coefficient
    defect = lhs.copy()
    defect.subtract(rhs)
    truncated = collections.Counter({
        key: value for key, value in defect.items()
        if key[0] <= order and value
    })
    return tuple((*key, truncated[key]) for key in sorted(truncated))


def ell_component_replay() -> dict:
    digest = hashlib.sha256()
    distributions = words_checked = rows_count = 0
    stored = []
    for n in POLYNOMIAL_ORDERS:
        component_values = (0,) if n == 0 else range(1, n + 1)
        for c in component_values:
            predicted = ell_component_polynomial(n, c)
            direct = enumerated_ell_component_polynomial(n, c)
            require(predicted == direct, (n, c, predicted, direct))
            require(sum(row[1] for row in direct) ==
                    sum(components(word) == c for word in dyck_words(n)), (n, c))
            digest.update(canonical_bytes({"n": n, "c": c, "polynomial": direct}))
            distributions += 1
            words_checked += sum(components(word) == c for word in dyck_words(n))
            rows_count += len(direct)
            if n <= STORED_POLYNOMIAL_ORDER:
                stored.append({"n": n, "c": c,
                               "polynomial": sparse_polynomial(direct)})
    require(q_functional_equation_defect() == (), q_functional_equation_defect())
    functional_lhs = collections.Counter()
    for n in range(FUNCTIONAL_EQUATION_ORDER + 1):
        component_values = (0,) if n == 0 else range(1, n + 1)
        for c in component_values:
            for exponent, coefficient in ell_component_polynomial(n, c):
                functional_lhs[n, c, exponent + 1] += coefficient
                functional_lhs[n, c + 1, exponent] -= coefficient
    functional_rows = [(*key, functional_lhs[key]) for key in sorted(functional_lhs)
                       if functional_lhs[key]]
    return {
        "orders": list(POLYNOMIAL_ORDERS), "distribution_checks": distributions,
        "word_checks": words_checked, "distribution_rows": rows_count,
        "rows_sha256": digest.hexdigest(), "base_polynomials": stored,
        "all_rotation_recurrence_polynomials_match_direct_enumeration": True,
        "q_functional_equation": "(q-t)G(z,q,t)=q-t+z*q*t*G(zq,q,1)-z*t^2*G(zq,q,t/q)",
        "q_functional_equation_checked_through_order": FUNCTIONAL_EQUATION_ORDER,
        "q_functional_equation_defect_terms": [],
        "q_functional_equation_lhs_sha256": hashlib.sha256(
            canonical_bytes(functional_rows)).hexdigest(),
        "finite_replay_not_the_proof_of_arbitrary_recursion": True,
    }


def fixed_suffix_cut_replay() -> dict:
    suffix_rows = []
    total_checks = 0
    for hZ in SUFFIX_ORDERS:
        for Z in dyck_words(hZ):
            digest = hashlib.sha256()
            checks = 0
            for n in SUFFIX_WORD_ORDERS:
                for word in dyck_words(n):
                    direct = kernel_values(Z, word)
                    predicted = rotation_kernel_values(Z, word)
                    require(direct == predicted, (Z, word, direct, predicted))
                    digest.update(canonical_bytes({
                        "Z": Z, "A": word, "source": direct[0], "actual": direct[1],
                    }))
                    checks += 1
            suffix_rows.append({"Z": Z, "checks": checks,
                                "rows_sha256": digest.hexdigest()})
            total_checks += checks
    return {
        "suffix_orders": list(SUFFIX_ORDERS), "word_orders": list(SUFFIX_WORD_ORDERS),
        "suffixes": len(suffix_rows), "source_actual_checks": total_checks,
        "rows": suffix_rows,
        "all_ordered_crossing_and_kernel_values_match_rotation_cut_form": True,
        "finite_replay_not_a_recursion_for_the_base_cut_transform": True,
    }


def star_kernel_replay() -> dict:
    digest = hashlib.sha256()
    distributions = words_checked = 0
    stored = []
    for n in POLYNOMIAL_ORDERS:
        component_values = (0,) if n == 0 else range(1, n + 1)
        for c in component_values:
            source_predicted = star_source_polynomial(n, c)
            source_direct = enumerated_star_polynomial(n, c)
            actual_direct = enumerated_star_polynomial(n, c, True)
            actual_rotation = rotation_star_polynomial(n, c, True)
            require(source_predicted == source_direct, (n, c, "source"))
            require(actual_direct == actual_rotation, (n, c, "actual"))
            digest.update(canonical_bytes({
                "n": n, "c": c, "source": source_direct, "actual": actual_direct,
            }))
            distributions += 1
            words_checked += sum(components(word) == c for word in dyck_words(n))
            if n <= STORED_POLYNOMIAL_ORDER:
                stored.append({
                    "n": n, "c": c,
                    "source_polynomial": sparse_polynomial(source_direct),
                    "actual_polynomial": sparse_polynomial(actual_direct),
                })
    return {
        "orders": list(POLYNOMIAL_ORDERS), "distribution_checks": distributions,
        "word_checks": words_checked, "rows_sha256": digest.hexdigest(),
        "base_polynomials": stored,
        "star_source_formula": "S_star_(n,c)(q)=q^(2n-c)G_(n,c)(q)",
        "star_actual_formula": "A_star_(n,c)=sum_(c(A)=c) q^(ell(A)+2e(A)-N_A(2))",
        "star_source_matches_scalar_ell_component_recurrence": True,
        "star_actual_matches_rotation_cut_profile_replay": True,
        "star_actual_is_not_claimed_to_follow_from_scalar_triangle": True,
    }


def tail_level(Z: str) -> int:
    return max(b_values(Z), default=0) + 1


def shifted_schedule_values(Z: str, word: str, k: int) -> tuple[int, int, int]:
    require(type(k) is int and k >= 0, k)
    counts = height_counts(Z)
    hZ = len(Z) // 2
    return (
        height_functional(word, lambda t: 1 - int(t + k == 1)),
        height_functional(word, lambda t: hZ - counts[t + k] - counts[t + k + 1]),
        height_functional(word, lambda t: hZ - counts[t + k] - counts[t + k - 1]),
    )


def ell_tail_polynomial(n: int) -> tuple:
    answer = collections.Counter()
    component_values = (0,) if n == 0 else range(1, n + 1)
    for c in component_values:
        answer.update(polynomial_counter(ell_component_polynomial(n, c)))
    return canonical_polynomial(answer)


def ell_inclusive_tail_replay() -> dict:
    digest = hashlib.sha256()
    distributions = words_checked = 0
    rows = []
    for hZ in SUFFIX_ORDERS:
        for Z in dyck_words(hZ):
            k = tail_level(Z) + 1
            for n in range(8):
                direct = collections.Counter()
                for word in dyck_words(n):
                    excess, left, right = shifted_schedule_values(Z, word, k)
                    require((excess, left, right) == (n, hZ * n, hZ * n),
                            (Z, word, k, excess, left, right))
                    direct[ell(word)] += 1
                predicted = ell_tail_polynomial(n)
                require(canonical_polynomial(direct) == predicted, (Z, k, n))
                digest.update(canonical_bytes({
                    "Z": Z, "k": k, "n": n, "ell_polynomial": predicted,
                    "v_exponent": n, "x_exponent": hZ * n, "y_exponent": hZ * n,
                }))
                distributions += 1
                words_checked += len(dyck_words(n))
            rows.append({"Z": Z, "checked_shift": k, "tail_level": tail_level(Z)})
    return {
        "suffixes": len(rows), "distribution_checks": distributions,
        "word_checks": words_checked, "rows_sha256": digest.hexdigest(),
        "rows": rows,
        "tail_formula": "F_(Z,k)(z,q)=G(z*v*(x*y)^h(Z),q,1) for k>=1+max b(Z)",
        "all_ell_inclusive_tails_match_direct_enumeration": True,
    }


def star_actual_obstruction() -> dict:
    left, right = "10110100", "11100010"
    h_left, h_right = len(left) // 2, len(right) // 2
    state_left = (h_left, components(left), ell(left))
    state_right = (h_right, components(right), ell(right))
    require(state_left == state_right == (4, 2, 4), (state_left, state_right))
    source_left, actual_left, N2_left = star_kernel_values(left)
    source_right, actual_right, N2_right = star_kernel_values(right)
    require((N2_left, N2_right) == (2, 1), (N2_left, N2_right))
    require(source_left == source_right == 10, (source_left, source_right))
    require((actual_left, actual_right) == (6, 7), (actual_left, actual_right))
    return {
        "words": [left, right],
        "shared_h_c_ell": list(state_left),
        "shared_excess": total_excess(left),
        "N2_values": [N2_left, N2_right],
        "ordered_crossings_with_star": [
            [cross_words("10", left), cross_words(left, "10")],
            [cross_words("10", right), cross_words(right, "10")],
        ],
        "source_values": [source_left, source_right],
        "actual_values": [actual_left, actual_right],
        "scalar_ell_component_triangle_determines_star_actual": False,
        "reason": "The two words have the same h,c,ell but different N_2 and star actual kernels.",
        "does_not_negate_future_N2_marked_or_general_cut_recursion": True,
    }


def build_analysis() -> dict:
    rotation = rotation_replay()
    component = ell_component_replay()
    suffix = fixed_suffix_cut_replay()
    star = star_kernel_replay()
    tail = ell_inclusive_tail_replay()
    obstruction = star_actual_obstruction()
    summary = {
        "rotation_inverse_component_fibers_proved": True,
        "ell_rotation_excess_law_proved": True,
        "joint_h_c_ell_finite_adjacent_recursion_proved": True,
        "joint_h_c_ell_q_functional_equation_proved": True,
        "height_profile_rotation_cut_representation_proved": True,
        "ell_inclusive_high_shift_tail_proved": True,
        "star_source_kernel_determined_by_scalar_triangle": True,
        "scalar_ell_component_triangle_determines_star_actual": False,
        "base_height_profile_cut_transform_recursively_closed": False,
        "full_ell_and_ordered_crossing_Catalan_recursion_proved": False,
        "full_source_actual_kernel_Catalan_recursion_proved": False,
        "cross_defect_Catalan_telescope_closed": False,
        "arbitrary_component_defect_vanishing_proved": False,
        "defect_seven_arbitrary_order_identity_or_closed_form_proved": False,
        "short_Gaussian_formula_proved": False,
        "original_problem_solved": False,
        "rotation_inverse_fiber_records": rotation["inverse_fiber_records"],
        "ell_component_distribution_checks": component["distribution_checks"],
        "fixed_suffix_source_actual_checks": suffix["source_actual_checks"],
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {
        "schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "exact rotation inverse fibers, a finite joint h/c/ell recursion and q-functional equation, a universal height-profile rotation-cut representation, ell-inclusive high-shift tails, and a minimal N2 obstruction for the star actual kernel",
        "rotation_inverse_and_profile_replay": rotation,
        "ell_component_recursion_replay": component,
        "fixed_suffix_rotation_cut_replay": suffix,
        "star_kernel_replay": star,
        "ell_inclusive_high_shift_tail_replay": tail,
        "star_actual_N2_obstruction": obstruction,
        "summary": summary,
        "exact_formula": {
            "rotation": "A=(1W0)A0, B=A0W, n=h(B), r=c(A0): h(A)=n+1, c(A)=r+1, ell(A)=ell(B)+n-r=ell(B)+e(A)",
            "inverse_fibers": "For fixed B and 0<=r<=c(B), tau_r(A0W)=(1W0)A0 are exactly the rotation preimages",
            "component_recurrence": "G_(n+1,r+1)=q^(n-r)*sum_(s=r)^n G_(n,s); equivalently G_(n,c)=q^(n-c)G_(n-1,c-1)+qG_(n,c+1)",
            "functional_equation": "(q-t)G(z,q,t)=q-t+z*q*t*G(zq,q,1)-z*t^2*G(zq,q,t/q)",
            "profile": "N_A(1)=1+N_A0(1); N_A(t)=N_W(t-1)+N_A0(t) for t>=2",
            "profile_cut_transform": "F_u(z,q)=1+z*u1*C_((u1/q,u2,...),(u2,u3,...))(zq,q)",
            "fixed_suffix_profile": "u_t^(Z,k)=v^(epsilon(t+k))*x^(lambda_Z(t+k))*y^(mu_Z(t+k))",
            "ell_inclusive_tail": "k>=1+max b(Z): F_(Z,k)(z,q)=G(z*v*(x*y)^h(Z),q,1)",
            "empty_suffix": "S_empty_(n,c)=q^n G_(n,c); A_empty_(n,c)=q^(n-c)G_(n,c)",
            "star_source": "X(star,A)=e(A), so S_star_(n,c)=q^(2n-c)G_(n,c)",
            "star_actual": "X(A,star)=e(A)-N_A(2), so A_star=sum q^(ell+2e-N2)",
        },
        "scope_boundary": [
            "The rotation inverse fibers and the joint h/c/ell recurrence are proved for arbitrary Dyck words; finite rows are only replays.",
            "The height-profile rotation-cut equation couples every fixed-suffix ordered crossing tower to ell, but its base two-sided cut transform is not recursively evaluated here.",
            "High shifted levels have an explicit ell-inclusive tail given by the scalar G functional equation; this does not close the physical base level k=0.",
            "The star source kernel follows from the scalar triangle. The star actual kernel does not: 10110100 and 11100010 share h,c,ell but have different N2 and actual values.",
            "No full source/actual kernel recursion, cross-defect Catalan telescope, arbitrary component-defect vanishing, defect-seven arbitrary-order closure, or short Gaussian formula is proved.",
            "General fixed (j,a), fixed (j,a,S), global zero defect, the common target value, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, a natural area partner, and the original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 258)),
        "safety_and_honesty": [
            "Branch 01 and every round <=257 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only rotation cuts, explicit recurrences, and exact integer arithmetic are used.",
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
