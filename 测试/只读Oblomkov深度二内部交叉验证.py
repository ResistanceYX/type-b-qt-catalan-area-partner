"""Independent round-256 interior-crossing verifier; no project imports."""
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

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-interior-crossing.json"
ROUND = 256
SECTION = 262
FIRST_RETURN_LEFT_ORDERS = tuple(range(1, 6))
FIRST_RETURN_RIGHT_ORDERS = tuple(range(5))
SUFFIX_PRIMITIVE_ORDERS = tuple(range(1, 6))
SUFFIX_COMPONENT_COUNTS = tuple(range(1, 5))
SUFFIX_EXCESSES = tuple(range(4))
TRANSPORT_ORDERS = tuple(range(1, 11))
OBSTRUCTION_ORDERS = tuple(range(5))
STAR = "10"


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sparse(counter: collections.Counter) -> list[list[int]]:
    return [[key, counter[key]] for key in sorted(counter) if counter[key]]


def add_term(counter: collections.Counter, exponent: int, value: int = 1) -> None:
    counter[exponent] += value


def clean_counter(counter: collections.Counter) -> collections.Counter:
    return collections.Counter({key: value for key, value in counter.items() if value})


@lru_cache(maxsize=None)
def words(n: int) -> tuple[str, ...]:
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ("",)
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
def dyck_words(n: int) -> tuple[str, ...]:
    """Independent generation: filter and sort every balanced word."""
    require(type(n) is int and n >= 0, n)
    return tuple(sorted(word for word in words(n) if depth(word) == 0))


@lru_cache(maxsize=None)
def zero_cuts(word: str) -> tuple[int, ...]:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple[str, ...]:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


def components(word: str) -> int:
    return len(dyck_components(word))


@lru_cache(maxsize=None)
def primitive_words(h: int) -> tuple[str, ...]:
    require(type(h) is int and h >= 1, h)
    return tuple("1" + word + "0" for word in dyck_words(h - 1))


@lru_cache(maxsize=None)
def explicit_sequences(component_count: int, excess: int) -> tuple[tuple[str, ...], ...]:
    require(type(component_count) is int and component_count >= 0, component_count)
    require(type(excess) is int and excess >= 0, excess)
    if component_count == 0:
        return ((),) if excess == 0 else ()
    answer = []
    for first_excess in range(excess + 1):
        choices = (STAR,) if first_excess == 0 else primitive_words(first_excess + 1)
        for first in choices:
            for rest in explicit_sequences(component_count - 1, excess - first_excess):
                answer.append((first,) + rest)
    return tuple(answer)


@lru_cache(maxsize=None)
def internal_defect(F: str) -> int:
    h = len(F) // 2
    return h * (h - 1) // 2 - statistics(F)["U"]


@lru_cache(maxsize=None)
def non_dinv_cross(F: str, G: str) -> int:
    left, right = b_values(F), b_values(G)
    dinv = sum(u - v in (0, 1) for u in left for v in right)
    return len(F) * len(G) // 4 - dinv


def ell(word: str) -> int:
    m = len(word) // 2
    return m * (m - 1) // 2 - statistics(word)["U"]


def total_excess(word: str) -> int:
    return len(word) // 2 - components(word)


def cross_words(left: str, right: str) -> int:
    return sum(non_dinv_cross(F, G)
               for F in dyck_components(left) for G in dyck_components(right))


def _phi(F: str, B: str, R: tuple[str, ...]) -> int:
    r = b_values("".join(R))
    rho = (0,) + b_values(B)
    return sum(
        r.count(t - 2) - r.count(t)
        + rho.count(t - 3) - rho.count(t - 1)
        + 2 * int(t == 1) + int(t == 2)
        for t in b_values(F)
    )


def _psi(F: str, B: str, R: tuple[str, ...]) -> int:
    require(F.startswith("1") and F.endswith("0"), F)
    r = b_values("".join(R))
    rho = (0,) + b_values(B)
    return sum(
        r.count(t - 1) - r.count(t + 1)
        + rho.count(t - 2) - rho.count(t)
        + int(t == 1)
        for t in b_values(F[1:-1])
    )


def omega(F: str, Z: tuple[str, ...]) -> int:
    require(Z and Z[0].startswith("1") and Z[0].endswith("0"), Z)
    B, R = Z[0][1:-1], Z[1:]
    return 1 - len(R) - _phi(STAR, B, R) - _psi(F, B, R)


def residual_local(word: str, j: int, a: int) -> int:
    factors = dyck_components(word)
    require(type(j) is int and type(a) is int and 1 <= a < j <= len(factors),
            (word, j, a, len(factors)))
    Z = factors[j - 1:]
    return (len(Z) - 1) * a + sum(omega(F, Z) for F in factors[:a])


def raney_depth_one(word: str) -> tuple[str, str, str]:
    require(depth(word) == 1, word)
    h = heights(word)
    first = h.index(-1) - 1
    last = max(i for i, bit in enumerate(word)
               if bit == "1" and h[i] == -1 and h[i + 1] == 0)
    R, L, B = word[:first], word[first + 1:last], word[last + 1:]
    require(R + "0" + L + "1" + B == word, (word, R, L, B))
    require(depth(R) == depth(L) == depth(B) == 0, (word, R, L, B))
    return R, L, B


def primitive_cycle(word: str, j: int) -> str:
    factors = dyck_components(word)
    require(type(j) is int and 1 <= j <= len(factors), (word, j))
    inside = factors[j - 1][1:-1]
    return "".join(factors[j:]) + "0" + "".join(factors[:j - 1]) + "1" + inside


def primitive_cycle_inverse(word: str) -> tuple[str, int]:
    R, L, B = raney_depth_one(word)
    dyck = L + "1" + B + "0" + R
    j = components(L) + 1
    require(primitive_cycle(dyck, j) == word, (word, dyck, j))
    return dyck, j


def raney_rebuild_depth_two(factors) -> str:
    factors = tuple(factors)
    require(len(factors) == 5, factors)
    require(all(depth(factor) == 0 for factor in factors), factors)
    R, S, P, A, B = factors
    return R + "0" + S + "0" + P + "1" + A + "1" + B


def raney_depth_two(word: str) -> tuple[str, str, str, str, str]:
    require(depth(word) == 2, word)
    h = heights(word)
    cuts = [h.index(-k) - 1 for k in (1, 2)]
    for k in (2, 1):
        cuts.append(max(i for i, bit in enumerate(word)
                        if bit == "1" and h[i] == -k and h[i + 1] == -k + 1))
    cuts.sort()
    factors = []
    previous = 0
    for cut in cuts:
        factors.append(word[previous:cut])
        previous = cut + 1
    factors.append(word[previous:])
    require(len(factors) == 5, (word, cuts, factors))
    require(raney_rebuild_depth_two(factors) == word, (word, cuts, factors))
    return tuple(factors)


def central_parts(word: str, a: int) -> tuple[str, str, str]:
    factors = dyck_components(word)
    require(type(a) is int and 1 <= a <= len(factors), (word, a))
    return ("".join(factors[:a - 1]), factors[a - 1][1:-1], "".join(factors[a:]))


def nested_cycle(word: str, j: int, a: int) -> str:
    c = components(word)
    require(type(j) is int and type(a) is int and 1 <= a < j <= c, (word, j, a, c))
    z = primitive_cycle(word, j)
    R, L, B = raney_depth_one(z)
    image = R + "0" + primitive_cycle(L, a) + "1" + B
    require(depth(image) == 2, (word, j, a, image))
    return image


def nested_cycle_inverse(word: str) -> tuple[str, int, int]:
    R, S, P, A, B = raney_depth_two(word)
    L = P + "1" + A + "0" + S
    z = R + "0" + L + "1" + B
    dyck, j = primitive_cycle_inverse(z)
    a = components(P) + 1
    require(1 <= a < j <= components(dyck), (word, dyck, j, a))
    require(nested_cycle(dyck, j, a) == word, (word, dyck, j, a))
    return dyck, j, a


def coordinate_residual(word: str, j: int, a: int) -> dict:
    z = primitive_cycle(word, j)
    R, L, B = raney_depth_one(z)
    P, A, S = central_parts(L, a)
    r, p, inside = b_values(R), b_values(P), b_values(A)
    rho = (0,) + b_values(B)
    D_L = (sum(r.count(t - 2) - r.count(t) for t in p)
           + sum(r.count(t - 1) - r.count(t + 1) for t in inside)
           + r.count(-1) - r.count(1))
    D_R = (sum(rho.count(t - 3) - rho.count(t - 1) for t in p)
           + sum(rho.count(t - 2) - rho.count(t) for t in inside)
           + rho.count(-2) - rho.count(0))
    H = 2 * p.count(1) + p.count(2) + inside.count(1) + 2
    residual = a - D_L - D_R - H
    return {"residual": residual}


def nested_certificate(word: str, j: int, a: int) -> dict:
    source_U = statistics(word)["U"]
    image = nested_cycle(word, j, a)
    require(nested_cycle_inverse(image) == (word, j, a), (word, j, a, image))
    row = coordinate_residual(word, j, a)
    image_U = statistics(image)["U"]
    target = source_U + j + a
    require(target - image_U == row["residual"], (word, j, a, target, image_U, row))
    return {"image_U": image_U, "residual": row["residual"]}


def real_nested_exponents(D: str, j: int, a: int) -> tuple[int, int, dict]:
    certificate = nested_certificate(D, j, a)
    source = ell(D)
    actual = source + certificate["residual"]
    base = math.comb(len(D) // 2, 2) + j
    require(actual == base + a - certificate["image_U"],
            (D, j, a, source, actual, certificate))
    return source, actual, certificate


def interior(F: str) -> str:
    factors = dyck_components(F)
    require(len(factors) == 1 and F.startswith("1") and F.endswith("0"), F)
    return F[1:-1]


def first_return_defect(F: str) -> int:
    W = interior(F)
    return ell(W) + len(W) // 2


def left_first_return_cross(A: str, G: str) -> int:
    factors = dyck_components(A)
    require(factors, A)
    W = interior(factors[0])
    rest = "".join(factors[1:])
    return (total_excess(G) + cross_words(G, W)
            + cross_words(rest, G))


def psi_interior_cross(F: str, Z: tuple[str, ...]) -> int:
    require(Z and Z[0].startswith("1") and Z[0].endswith("0"), Z)
    W = interior(F)
    suffix = "".join(Z)
    return components(W) + cross_words(suffix, W) - cross_words(W, suffix)


def omega_interior_cross(F: str, Z: tuple[str, ...]) -> int:
    return -psi_interior_cross(F, Z)


def interior_kernels(W: str, Z: tuple[str, ...]) -> tuple[int, int]:
    require(Z and Z[0].startswith("1") and Z[0].endswith("0"), Z)
    dyck_components(W)
    suffix = "".join(Z)
    h = len(W) // 2
    source = ell(W) + h + cross_words(suffix, W)
    actual = ell(W) + total_excess(W) + cross_words(W, suffix)
    return source, actual


def transport_normal_form(word: str, j: int, a: int) -> dict:
    factors = dyck_components(word)
    require(type(j) is int and type(a) is int and 0 <= a < j <= len(factors),
            (word, j, a, len(factors)))
    A, M, Z = factors[:a], factors[a:j - 1], factors[j - 1:]
    a_word, m_word, z_word = "".join(A), "".join(M), "".join(Z)
    r0 = len(Z) - 1
    shared = (sum(non_dinv_cross(A[s], A[t])
                  for s in range(len(A)) for t in range(s + 1, len(A)))
              + ell(m_word) + ell(z_word)
              + cross_words(a_word, m_word) + cross_words(m_word, z_word)
              + len(A) * total_excess(z_word))
    source_kernels = []
    actual_kernels = []
    omega_values = []
    for F in A:
        source, actual = interior_kernels(interior(F), Z)
        source_kernels.append(source)
        actual_kernels.append(actual)
        omega_values.append(omega_interior_cross(F, Z))
    source = shared + sum(source_kernels)
    actual = shared + len(A) * r0 + sum(actual_kernels)
    residual = len(A) * r0 + sum(omega_values)
    require(actual - source == residual, (word, j, a, source, actual, residual))
    return {
        "D": word, "j": j, "a": a, "A": a_word, "M": m_word, "Z": Z,
        "r0": r0, "shared": shared,
        "source_kernels": source_kernels, "actual_kernels": actual_kernels,
        "predicted_source": source, "predicted_actual": actual,
        "predicted_residual": residual,
    }


def signed_defect(source: collections.Counter,
                  actual: collections.Counter) -> collections.Counter:
    answer = collections.Counter(source)
    answer.subtract(actual)
    return clean_counter(answer)



def first_return_replay() -> dict:
    digest = hashlib.sha256()
    defect_checks = 0
    for h in SUFFIX_PRIMITIVE_ORDERS:
        for F in primitive_words(h):
            W = interior(F)
            predicted = first_return_defect(F)
            require(internal_defect(F) == predicted, (F, internal_defect(F), predicted))
            digest.update(canonical_bytes({
                "kind": "defect", "F": F, "W": W, "value": predicted,
            }))
            defect_checks += 1
    require(defect_checks == 23, defect_checks)

    cross_checks = primitive_cross_checks = empty_right_checks = 0
    for hA in FIRST_RETURN_LEFT_ORDERS:
        for A in dyck_words(hA):
            for hG in FIRST_RETURN_RIGHT_ORDERS:
                for G in dyck_words(hG):
                    direct = cross_words(A, G)
                    predicted = left_first_return_cross(A, G)
                    require(direct == predicted, (A, G, direct, predicted))
                    digest.update(canonical_bytes({
                        "kind": "cross", "A": A, "G": G, "value": direct,
                    }))
                    cross_checks += 1
                    primitive_cross_checks += int(components(A) == 1)
                    empty_right_checks += int(not G)
    require(cross_checks == 1472, cross_checks)
    require(primitive_cross_checks == 529, primitive_cross_checks)
    return {
        "left_orders": list(FIRST_RETURN_LEFT_ORDERS),
        "right_orders": list(FIRST_RETURN_RIGHT_ORDERS),
        "primitive_internal_defect_checks": defect_checks,
        "left_first_return_cross_checks": cross_checks,
        "primitive_left_cross_checks": primitive_cross_checks,
        "empty_right_context_checks": empty_right_checks,
        "all_first_return_identities_match": True,
        "rows_sha256": digest.hexdigest(),
        "finite_replay_not_the_proof_of_arbitrary_first_return_theorems": True,
    }


def suffix_cross_replay() -> dict:
    digest = hashlib.sha256()
    suffixes = checks = chain_checks = 0
    empty_R = empty_B = multi_R = empty_interior = multi_interior = 0
    for component_count in SUFFIX_COMPONENT_COUNTS:
        for excess in SUFFIX_EXCESSES:
            for Z in explicit_sequences(component_count, excess):
                suffix = "".join(Z)
                B, R = Z[0][1:-1], Z[1:]
                suffixes += 1
                empty_R += int(not R)
                empty_B += int(not B)
                multi_R += int(len(R) >= 2)
                for h in SUFFIX_PRIMITIVE_ORDERS:
                    for F in primitive_words(h):
                        W = interior(F)
                        direct_psi = _psi(F, B, R)
                        predicted_psi = psi_interior_cross(F, Z)
                        predicted_omega = omega_interior_cross(F, Z)
                        require(direct_psi == predicted_psi,
                                (F, Z, direct_psi, predicted_psi))
                        require(omega(F, Z) == predicted_omega == -direct_psi,
                                (F, Z, omega(F, Z), predicted_omega, direct_psi))
                        source, actual = interior_kernels(W, Z)
                        require(actual - source == predicted_omega,
                                (F, Z, source, actual, predicted_omega))
                        digest.update(canonical_bytes({
                            "F": F, "Z": Z, "psi": direct_psi,
                            "X_Z_W": cross_words(suffix, W),
                            "X_W_Z": cross_words(W, suffix),
                        }))
                        checks += 1
                        empty_interior += int(not W)
                        multi_interior += int(components(W) >= 2)
                        if W == STAR * (h - 1):
                            chain_value = (h - 1) * (
                                total_excess(suffix) - cross_words(suffix, STAR) - 1)
                            require(predicted_omega == chain_value,
                                    (F, Z, predicted_omega, chain_value))
                            chain_checks += 1
    require(suffixes == 139, suffixes)
    require(checks == 3197, checks)
    require(chain_checks == 695, chain_checks)
    return {
        "primitive_orders": list(SUFFIX_PRIMITIVE_ORDERS),
        "suffix_component_counts": list(SUFFIX_COMPONENT_COUNTS),
        "suffix_excesses": list(SUFFIX_EXCESSES),
        "explicit_suffixes": suffixes, "suffix_component_pairs": checks,
        "empty_R_suffixes": empty_R, "empty_B_suffixes": empty_B,
        "multi_component_R_suffixes": multi_R,
        "empty_interior_checks": empty_interior,
        "multi_component_interior_checks": multi_interior,
        "chain_formula_checks": chain_checks,
        "all_coordinate_Psi_and_Omega_values_match_interior_cross_formula": True,
        "rows_sha256": digest.hexdigest(),
        "finite_replay_not_the_proof_of_arbitrary_suffix_theorems": True,
    }


def transport_replay() -> dict:
    rows = []
    total_records = total_nested = total_a0 = 0
    total_empty_middle = total_star_prefix = 0
    for m in TRANSPORT_ORDERS:
        digest = hashlib.sha256()
        records = nested = algebraic_a0 = empty_middle = star_prefix = 0
        for D in dyck_words(m):
            c = components(D)
            for j in range(1, c + 1):
                for a in range(j):
                    row = transport_normal_form(D, j, a)
                    direct_source = ell(D)
                    require(row["predicted_source"] == direct_source,
                            (D, j, a, row, direct_source, "source"))
                    if a:
                        nested_source, direct_actual, certificate = real_nested_exponents(D, j, a)
                        require(nested_source == direct_source, (D, j, a, "nested source"))
                        require(row["predicted_actual"] == direct_actual,
                                (D, j, a, row, direct_actual, "actual"))
                        require(row["predicted_residual"] == certificate["residual"],
                                (D, j, a, row, certificate["residual"]))
                        require(row["predicted_residual"] == residual_local(D, j, a),
                                (D, j, a, "local residual"))
                        nested += 1
                    else:
                        require(row["predicted_actual"] == direct_source,
                                (D, j, a, "algebraic a=0"))
                        algebraic_a0 += 1
                    empty_middle += int(not row["M"])
                    star_prefix += sum(F == STAR for F in dyck_components(row["A"]))
                    digest.update(canonical_bytes({
                        "D": D, "j": j, "a": a, "shared": row["shared"],
                        "source": row["predicted_source"],
                        "actual": row["predicted_actual"],
                        "source_kernels": row["source_kernels"],
                        "actual_kernels": row["actual_kernels"],
                    }))
                    records += 1
        rows.append({
            "m": m, "records": records, "algebraic_a0_records": algebraic_a0,
            "real_nested_records": nested, "empty_middle_records": empty_middle,
            "star_prefix_components": star_prefix,
            "records_sha256": digest.hexdigest(),
        })
        total_records += records
        total_nested += nested
        total_a0 += algebraic_a0
        total_empty_middle += empty_middle
        total_star_prefix += star_prefix
    require(total_nested == 66727, total_nested)
    return {
        "orders": list(TRANSPORT_ORDERS), "rows": rows,
        "records_including_algebraic_a0": total_records,
        "algebraic_a0_records": total_a0,
        "real_nested_records": total_nested,
        "empty_middle_records": total_empty_middle,
        "star_prefix_components": total_star_prefix,
        "all_source_exponents_match": True,
        "all_real_nested_actual_exponents_match": True,
        "all_coordinate_and_local_residuals_match": True,
        "algebraic_a0_extension_is_not_a_nested_record": True,
        "finite_replay_not_the_proof_of_arbitrary_transport_theorem": True,
    }


def fixed_suffix_obstruction() -> dict:
    Z = (STAR,)
    rows = []
    explicit = []
    for h in OBSTRUCTION_ORDERS:
        source = collections.Counter()
        actual = collections.Counter()
        for W in dyck_words(h):
            s, a = interior_kernels(W, Z)
            add_term(source, s)
            add_term(actual, a)
            if h == 3:
                explicit.append({
                    "W": W, "ell": ell(W), "e": total_excess(W),
                    "X_Z_W": cross_words(STAR, W),
                    "X_W_Z": cross_words(W, STAR),
                    "source_kernel": s, "actual_kernel": a,
                })
        defect = signed_defect(source, actual)
        require(bool(defect) == bool(h), (h, sparse(defect)))
        rows.append({
            "interior_semilength": h, "words": len(dyck_words(h)),
            "source_polynomial": sparse(source), "actual_polynomial": sparse(actual),
            "signed_defect": sparse(defect), "equal": source == actual,
        })
    require(all(row["X_W_Z"] == 0 for row in explicit
                if row["W"] != "111000"), explicit)
    require(next(row for row in explicit if row["W"] == "111000")["X_W_Z"] == 1,
            explicit)
    return {
        "Z": list(Z), "r0": 0, "rows": rows,
        "first_failure_interior_semilength": 1,
        "order_three_explicit_rows": explicit,
        "fixed_suffix_unweighted_sum_identity_for_arbitrary_order": False,
        "counterexample_is_exact_not_a_finite_vanishing_claim": True,
        "does_not_negate_aggregate_source_actual_vanishing_or_joint_state_recursion": True,
    }


def build_analysis() -> dict:
    first_return = first_return_replay()
    suffix = suffix_cross_replay()
    transport = transport_replay()
    obstruction = fixed_suffix_obstruction()
    summary = {
        "first_return_defect_and_cross_laws_for_arbitrary_dyck_words_proved": True,
        "suffix_Psi_interior_cross_law_for_arbitrary_suffix_proved": True,
        "three_block_source_actual_interior_normal_form_proved": True,
        "joint_oriented_cross_catalytic_state_identified": True,
        "fixed_suffix_unweighted_left_context_sum_vanishes": False,
        "cross_defect_Catalan_telescope_closed": False,
        "arbitrary_component_defect_vanishing_proved": False,
        "defect_seven_arbitrary_order_identity_or_closed_form_proved": False,
        "short_Gaussian_formula_proved": False,
        "real_nested_records_replayed": transport["real_nested_records"],
        "suffix_component_coordinate_checks": suffix["suffix_component_pairs"],
        "original_problem_solved": False,
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {
        "schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "arbitrary first-return crossing laws, suffix-interior Psi/Omega laws, exact A-M-Z source/actual transport normal form, and a fixed-suffix negative control",
        "first_return_replay": first_return,
        "suffix_interior_cross_replay": suffix,
        "three_block_transport_replay": transport,
        "fixed_suffix_sum_obstruction": obstruction,
        "summary": summary,
        "exact_formula": {
            "first_return_defect": "I(1W0)=ell(W)+h(W)",
            "first_return_cross": "X(1W0,G)=e(G)+X(G,W); X(FA,G)=e(G)+X(G,W)+X(A,G) for primitive F=1W0",
            "suffix_Psi": "Psi_(R,B)(1W0)=c(W)+X(Z,W)-X(W,Z), Z=(1B0)R",
            "component_Omega": "Omega(1W0,Z)=X(W,Z)-X(Z,W)-c(W)",
            "residual": "res(D,j,a)=a*r0+sum_s [X(W_s,Z)-X(Z,W_s)-c(W_s)]",
            "source_kernel": "s_Z(W)=ell(W)+h(W)+X(Z,W)",
            "actual_kernel": "a_Z(W)=ell(W)+e(W)+X(W,Z)",
            "shared": "K=sum_(s<t)X(F_s,F_t)+ell(M)+ell(Z)+X(A,M)+X(M,Z)+a*e(Z)",
            "transport": "ell(D)=K+sum_s s_Z(W_s); ell(D)+res(D,j,a)=K+a*r0+sum_s a_Z(W_s), D=AMZ",
        },
        "scope_boundary": [
            "The first-return, suffix-crossing, and A-M-Z transport formulas are proved for arbitrary legal Dyck words and marks; finite rows are only replays.",
            "The algebraic a=0 extension has empty A and zero residual; it is not a real nested-cycle record.",
            "The fixed-Z unweighted counterexample does not negate aggregate source-actual vanishing and does not rule out a future jointly weighted Catalan recursion.",
            "The new state must retain both X(Z,W) and X(W,Z), together with ell(W), h(W), e(W), and shared prefix-middle crossings; e, r0, and delta alone remain insufficient.",
            "No cross-defect Catalan telescope, arbitrary component-defect vanishing, defect-seven arbitrary-order closure, or short Gaussian formula is proved here.",
            "General fixed (j,a), fixed (j,a,S), global zero defect, the common target value, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, a natural area partner, and the original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 256)),
        "safety_and_honesty": [
            "Branch 01 and every round <=255 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only explicit coordinates, crossing statistics, nested records, and exact integer arithmetic are used.",
        ],
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), f"refuse to overwrite existing witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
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
    require(not (args.write and args.verify), "choose only one of --write/--verify")
    result = build_analysis()
    if args.write:
        write_new(result, args.witness)
    elif args.verify:
        verify_witness(args.witness)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
