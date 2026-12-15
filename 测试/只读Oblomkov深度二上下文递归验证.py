"""Independent round-255 context-recursion verifier; no project imports."""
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-context-recursion.json"
ROUND = 255
SECTION = 261
SUFFIX_COMPONENT_COUNTS = tuple(range(1, 8))
SUFFIX_EXCESSES = tuple(range(8))
NORMAL_FORM_DELTAS = tuple(range(8))
CONTEXT_REPLAY_ORDERS = tuple(range(2, 10))
CONTEXT_WORDS = ("", "10", "1010", "101100", "1100", "110010", "110100", "111000")
OMEGA_FAMILIES = ("10", "1100", "110100", "111000", "11010100", "11101000")
DIAGNOSTIC_ORDERS = (9, 10, 11)
DIAGNOSTIC_ORDER = 11
DIAGNOSTIC_DELTA = 7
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
def ordered_templates(excess: int) -> tuple[tuple[str, ...], ...]:
    require(type(excess) is int and excess >= 0, excess)
    if excess == 0:
        return ((),)
    answer = []
    for first_excess in range(1, excess + 1):
        for first in primitive_words(first_excess + 1):
            for rest in ordered_templates(excess - first_excess):
                answer.append((first,) + rest)
    return tuple(answer)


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


def sequence_defect(words_) -> int:
    words_ = tuple(words_)
    return (sum(internal_defect(F) for F in words_)
            + sum(non_dinv_cross(words_[s], words_[t])
                  for s in range(len(words_)) for t in range(s + 1, len(words_))))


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


def position_data(template: tuple[str, ...], eta) -> dict:
    template = tuple(template)
    k = len(template)
    alpha = [non_dinv_cross(STAR, F) - non_dinv_cross(F, STAR) for F in template]
    b = sum(non_dinv_cross(F, STAR) for F in template) + eta(STAR)
    C = sum(internal_defect(F) - non_dinv_cross(STAR, F) + eta(F) - eta(STAR)
            for F in template)
    C += sum(non_dinv_cross(template[i], template[l])
             - non_dinv_cross(template[i], STAR) - non_dinv_cross(STAR, template[l])
             for i in range(k) for l in range(i + 1, k))
    beta = [sum(alpha[i:]) for i in range(k)]
    q_power = C + sum((i + 1) * alpha[i] for i in range(k)) + k * b
    denominator = (b,) + tuple(b + value for value in beta)
    return {"q_power": q_power, "denominator": denominator, "power": k}


def _block_weights(A_P, A_M, Z):
    def cross(F):
        return sum(non_dinv_cross(F, G) for G in Z)
    p_middle_star = sum(non_dinv_cross(STAR, G) for G in A_M)
    m_prefix_star = sum(non_dinv_cross(F, STAR) for F in A_P)

    def eta_P(F):
        return cross(F) + (p_middle_star if F == STAR else 0)

    def eta_M(F):
        return cross(F) + (m_prefix_star if F == STAR else 0)

    constant = sequence_defect(Z) + sum(non_dinv_cross(F, G) for F in A_P for G in A_M)
    return constant, eta_P, eta_M


def decompositions(delta: int):
    require(type(delta) is int and delta >= 0, delta)
    for total_excess in range(delta + 1):
        z_count = delta + 1 - total_excess
        r0 = z_count - 1
        for z_excess in range(total_excess + 1):
            for Z in explicit_sequences(z_count, z_excess):
                for p_excess in range(total_excess - z_excess + 1):
                    m_excess = total_excess - z_excess - p_excess
                    for A_P in ordered_templates(p_excess):
                        for A_M in ordered_templates(m_excess):
                            yield A_P, A_M, Z, r0


def prefix_shift(template: tuple[str, ...], P: dict, Z: tuple[str, ...], r0: int):
    s = r0 + omega(STAR, Z)
    H = r0 * len(template) + sum(omega(F, Z) for F in template)
    require(type(P["q_power"]) is int and P["power"] == len(template), (template, P))
    return s, H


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
    r, p, interior = b_values(R), b_values(P), b_values(A)
    rho = (0,) + b_values(B)
    D_L = (sum(r.count(t - 2) - r.count(t) for t in p)
           + sum(r.count(t - 1) - r.count(t + 1) for t in interior)
           + r.count(-1) - r.count(1))
    D_R = (sum(rho.count(t - 3) - rho.count(t - 1) for t in p)
           + sum(rho.count(t - 2) - rho.count(t) for t in interior)
           + rho.count(-2) - rho.count(0))
    H = 2 * p.count(1) + p.count(2) + interior.count(1) + 2
    residual = a - D_L - D_R - H
    return {"R": R, "S": S, "P": P, "A": A, "B": B,
            "D_L": D_L, "D_R": D_R, "H": H, "residual": residual}


def nested_certificate(word: str, j: int, a: int) -> dict:
    source_U = statistics(word)["U"]
    z = primitive_cycle(word, j)
    image = nested_cycle(word, j, a)
    require(nested_cycle_inverse(image) == (word, j, a), (word, j, a, image))
    row = coordinate_residual(word, j, a)
    image_U = statistics(image)["U"]
    target = source_U + j + a
    require(target - image_U == row["residual"], (word, j, a, target, image_U, row))
    return {
        "D": word, "j": j, "a": a, "z": z, "y": image,
        "target_exponent": target, "image_U": image_U,
        "residual": row["residual"],
    }
def ell(word: str) -> int:
    """Dyck defect binom(m,2)-U(D), computed directly from coordinates."""
    m = len(word) // 2
    return m * (m - 1) // 2 - statistics(word)["U"]


def total_excess(word: str) -> int:
    return len(word) // 2 - components(word)


def cross_words(left: str, right: str) -> int:
    return sum(non_dinv_cross(F, G)
               for F in dyck_components(left) for G in dyck_components(right))


def psi_on_suffix(F: str, Z: tuple[str, ...]) -> int:
    require(Z and Z[0].startswith("1") and Z[0].endswith("0"), Z)
    return _psi(F, Z[0][1:-1], Z[1:])


def simplified_prefix_shift(template: tuple[str, ...], Z: tuple[str, ...], r0: int):
    """The arbitrary-template shift after Phi(star)=1-r0."""
    require(type(r0) is int and r0 >= 0, r0)
    return r0, r0 * len(template) - sum(psi_on_suffix(F, Z) for F in template)


def chain_component(h: int) -> str:
    require(type(h) is int and h >= 1, h)
    return "1" + "10" * (h - 1) + "0"


def context_prediction(Y: str, D: str, j: int, a: int) -> dict:
    """Exact source/residual prediction for (YD,j+c(Y),a+c(Y))."""
    n = components(Y)
    c = components(D)
    require(type(j) is int and type(a) is int and 1 <= a < j <= c,
            (Y, D, j, a, c))
    Z = dyck_components(D)[j - 1:]
    r0 = c - j
    W = Y + D
    J, A = j + n, a + n
    residual = (residual_local(D, j, a) + n * r0
                + sum(omega(F, Z) for F in dyck_components(Y)))
    source = ell(D) + ell(Y) + cross_words(Y, D)
    return {
        "W": W, "J": J, "A": A, "n": n, "r0": r0,
        "context_excess": total_excess(Y), "Z": Z,
        "predicted_residual": residual, "predicted_source_ell": source,
        "predicted_actual_exponent": source + residual,
    }


def coordinate_law_replay() -> dict:
    """Replay the proved coordinate identities on explicit suffixes."""
    digest = hashlib.sha256()
    suffixes = omega_checks = chain_checks = 0
    empty_R = empty_B = multi_R = 0
    chain_ranges = {h: [10 ** 9, -10 ** 9] for h in range(1, 6)}
    for component_count in SUFFIX_COMPONENT_COUNTS:
        for excess in SUFFIX_EXCESSES:
            for Z in explicit_sequences(component_count, excess):
                B, R = Z[0][1:-1], Z[1:]
                r = b_values("".join(R))
                rho = (0,) + b_values(B)
                phi_star = _phi(STAR, B, R)
                psi_star = _psi(STAR, B, R)
                require(STAR == "10", STAR)
                require(r.count(1) == len(R), (Z, "primitive ones", r))
                require(not b_values(B).count(0), (Z, "positive B coordinates"))
                require(rho.count(0) == 1 and not rho.count(-2), (Z, rho))
                require((phi_star, psi_star, omega(STAR, Z)) == (1 - len(R), 0, 0),
                        (Z, phi_star, psi_star, omega(STAR, Z)))
                for F in OMEGA_FAMILIES:
                    require(omega(F, Z) == -psi_on_suffix(F, Z),
                            (F, Z, omega(F, Z), psi_on_suffix(F, Z)))
                    omega_checks += 1
                chain_values = []
                for h in range(1, 6):
                    F = chain_component(h)
                    predicted = (h - 1) * (r.count(2) + components(B) - 1)
                    value = omega(F, Z)
                    require(value == predicted, (F, Z, value, predicted))
                    chain_values.append(value)
                    chain_ranges[h][0] = min(chain_ranges[h][0], value)
                    chain_ranges[h][1] = max(chain_ranges[h][1], value)
                    chain_checks += 1
                row = {
                    "component_count": component_count, "excess": excess,
                    "r0": len(R), "phi_star": phi_star, "psi_star": psi_star,
                    "N1_r": r.count(1), "N0_B": b_values(B).count(0),
                    "omega_minus_psi_families": len(OMEGA_FAMILIES),
                    "chain_omega": chain_values,
                }
                digest.update(canonical_bytes(row))
                suffixes += 1
                empty_R += int(not R)
                empty_B += int(not B)
                multi_R += int(len(R) >= 2)
    require(suffixes == 119490, suffixes)
    return {
        "component_count_range": [1, 7], "excess_range": [0, 7],
        "explicit_suffixes": suffixes, "empty_R_suffixes": empty_R,
        "empty_B_suffixes": empty_B, "multi_component_R_suffixes": multi_R,
        "omega_minus_psi_checks": omega_checks, "chain_formula_checks": chain_checks,
        "chain_omega_ranges": [[h, *chain_ranges[h]] for h in range(1, 6)],
        "all_star_phi_psi_and_coordinate_identities_match": True,
        "all_checked_component_Omega_values_equal_minus_Psi": True,
        "chain_family_formula_matches": True,
        "rows_sha256": digest.hexdigest(),
        "finite_replay_not_the_proof_of_arbitrary_coordinate_theorems": True,
    }


def normal_form_replay() -> dict:
    """Compare simplified shifts and leading denominators on unified blocks."""
    digest = hashlib.sha256()
    rows = []
    total = 0
    for delta in NORMAL_FORM_DELTAS:
        count = 0
        for A_P, A_M, Z, r0 in decompositions(delta):
            constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
            del constant, eta_M
            P = position_data(A_P, eta_P)
            P_actual = position_data(A_P, lambda F: eta_P(F) + omega(F, Z))
            s_old, H_old = prefix_shift(A_P, P, Z, r0)
            s, H = simplified_prefix_shift(A_P, Z, r0)
            require((s, H) == (s_old, H_old), (delta, A_P, Z, s, H, s_old, H_old))
            require(P_actual["denominator"] == P["denominator"],
                    (delta, A_P, Z, "star-free denominator"))
            require(P_actual["q_power"] == P["q_power"] + sum(omega(F, Z) for F in A_P),
                    (delta, A_P, Z, "q numerator"))
            require(P_actual["q_power"] + r0 * len(A_P) == P["q_power"] + H,
                    (delta, A_P, Z, "q shift"))
            e = delta - r0
            leading_index = 1 if A_P else 0
            require(P["denominator"][leading_index] == e,
                    (delta, A_P, Z, P["denominator"], e, "source leading factor"))
            actual_denominator = tuple(r0 + value for value in P_actual["denominator"])
            require(actual_denominator[leading_index] == delta,
                    (delta, A_P, Z, actual_denominator, "actual leading factor"))
            digest.update(canonical_bytes({
                "delta": delta, "block": count, "s": s, "H": H,
                "leading_index": leading_index, "source_leading_exponent": e,
                "actual_leading_exponent": delta,
            }))
            count += 1
        require(count == 4 ** delta, (delta, count))
        rows.append({"delta": delta, "blocks": count})
        total += count
    require(total == 21845, total)
    return {
        "orders": list(NORMAL_FORM_DELTAS), "rows": rows, "blocks": total,
        "all_double_substitutions_match_simplified_shift": True,
        "all_source_leading_exponents_equal_total_excess": True,
        "all_actual_leading_exponents_equal_component_defect": True,
        "source_leading_factor": "1-z*q^e",
        "actual_leading_factor": "1-z*q^delta",
        "rows_sha256": digest.hexdigest(),
        "arbitrary_block_theorem_replayed_not_proved_by_finite_rows": True,
    }


def context_recursion_replay() -> dict:
    """Replay arbitrary-context source and residual recursions on real records."""
    digests = {Y: hashlib.sha256() for Y in CONTEXT_WORDS}
    counts = collections.Counter()
    direct_checks = leading_star_checks = 0
    base_records = 0
    for m in CONTEXT_REPLAY_ORDERS:
        for D in dyck_words(m):
            c = components(D)
            for j in range(2, c + 1):
                for a in range(1, j):
                    base_ell = ell(D)
                    base_residual = residual_local(D, j, a)
                    base_records += 1
                    for Y in CONTEXT_WORDS:
                        row = context_prediction(Y, D, j, a)
                        W, J, A = row["W"], row["J"], row["A"]
                        actual_residual = residual_local(W, J, A)
                        direct_residual = coordinate_residual(W, J, A)["residual"]
                        require(actual_residual == direct_residual == row["predicted_residual"],
                                (Y, D, j, a, actual_residual, direct_residual, row))
                        require(ell(W) == row["predicted_source_ell"],
                                (Y, D, j, a, "source concatenation"))
                        require(components(W) - J == row["r0"], (Y, D, j, a, "r0"))
                        require(J - A - 1 == j - a - 1, (Y, D, j, a, "L"))
                        require(len(W) // 2 - J == m - j + row["context_excess"],
                                (Y, D, j, a, "defect increment"))
                        if Y == STAR:
                            e = total_excess(D)
                            require(ell(W) - base_ell == e,
                                    (D, j, a, "leading-star source"))
                            require(actual_residual - base_residual == row["r0"],
                                    (D, j, a, "leading-star residual"))
                            require((ell(W) + actual_residual) -
                                    (base_ell + base_residual) == m - j,
                                    (D, j, a, "leading-star actual exponent"))
                            leading_star_checks += 1
                        digests[Y].update(canonical_bytes({
                            "m": m, "D": D, "j": j, "a": a,
                            "J": J, "A": A, "source_ell": ell(W),
                            "residual": actual_residual,
                            "context_excess": row["context_excess"],
                        }))
                        counts[Y] += 1
                        direct_checks += 1
    require(base_records == 18277, base_records)
    require(direct_checks == 146216, direct_checks)
    require(leading_star_checks == base_records, leading_star_checks)
    rows = []
    for Y in CONTEXT_WORDS:
        require(counts[Y] == base_records, (Y, counts[Y], base_records))
        rows.append({
            "Y": Y, "components": components(Y),
            "context_excess": total_excess(Y), "records": counts[Y],
            "rows_sha256": digests[Y].hexdigest(),
        })
    return {
        "base_orders": list(CONTEXT_REPLAY_ORDERS), "base_records": base_records,
        "contexts": rows, "contextual_records": direct_checks,
        "direct_coordinate_residual_checks": direct_checks,
        "leading_star_source_residual_and_actual_exponent_checks": leading_star_checks,
        "all_context_predictions_match": True,
        "arbitrary_context_theorem_not_proved_by_finite_replay": True,
    }


def real_nested_exponents(D: str, j: int, a: int) -> tuple[int, int, dict]:
    certificate = nested_certificate(D, j, a)
    source = ell(D)
    actual = source + certificate["residual"]
    base = math.comb(len(D) // 2, 2) + j
    require(actual == base + a - certificate["image_U"],
            (D, j, a, source, actual, certificate))
    return source, actual, certificate


def signed_defect(source: collections.Counter, actual: collections.Counter) -> collections.Counter:
    answer = collections.Counter(source)
    answer.subtract(actual)
    return clean_counter(answer)


def polynomial_pair_digest(source: collections.Counter, actual: collections.Counter) -> str:
    return hashlib.sha256(canonical_bytes({
        "source": sparse(source), "actual": sparse(actual),
    })).hexdigest()


def defect_seven_obstacle_replay() -> dict:
    """Finite real nested slices test, not an arbitrary-order defect-seven proof."""
    fixed_a_rows = []
    order_eleven = []
    total_source = collections.Counter()
    total_actual = collections.Counter()
    total_records = 0
    for m in DIAGNOSTIC_ORDERS:
        j = m - DIAGNOSTIC_DELTA
        for a in range(1, j):
            source = collections.Counter()
            actual = collections.Counter()
            digest = hashlib.sha256()
            for D in dyck_words(m):
                if components(D) < j:
                    continue
                source_exponent, actual_exponent, certificate = real_nested_exponents(D, j, a)
                add_term(source, source_exponent)
                add_term(actual, actual_exponent)
                digest.update(canonical_bytes({
                    "D": D, "j": j, "a": a, "source": source_exponent,
                    "actual": actual_exponent, "image_U": certificate["image_U"],
                    "y": certificate["y"],
                }))
                if m == DIAGNOSTIC_ORDER:
                    order_eleven.append((D, j, a, source_exponent, actual_exponent))
            require(source == actual, (m, j, a, "fixed-a defect-seven slice", sparse(signed_defect(source, actual))))
            row = {
                "m": m, "j": j, "a": a, "source_records": sum(source.values()),
                "source_polynomial": sparse(source), "actual_polynomial": sparse(actual),
                "signed_defect": sparse(signed_defect(source, actual)), "records_sha256": digest.hexdigest(),
                "finite_real_nested_slice": True,
            }
            fixed_a_rows.append(row)
            total_source.update(source)
            total_actual.update(actual)
            total_records += sum(source.values())
    require(total_records == 57356, total_records)
    require(len(order_eleven) == 39780, len(order_eleven))
    require(total_source == total_actual, "aggregate defect-seven diagnostic")

    excess_groups = collections.defaultdict(lambda: (collections.Counter(), collections.Counter()))
    selected = {Y: (collections.Counter(), collections.Counter()) for Y in CONTEXT_WORDS}
    tail_n = collections.defaultdict(lambda: (collections.Counter(), collections.Counter()))
    tail_a = collections.defaultdict(lambda: (collections.Counter(), collections.Counter()))
    split_marks = 0
    for D, j, a, source_exponent, actual_exponent in order_eleven:
        factors = dyck_components(D)
        for n in range(a):
            Y = "".join(factors[:n])
            eY = len(Y) // 2 - n
            for groups, key in ((excess_groups, eY), (tail_n, n), (tail_a, a - n)):
                add_term(groups[key][0], source_exponent)
                add_term(groups[key][1], actual_exponent)
            if Y in selected:
                add_term(selected[Y][0], source_exponent)
                add_term(selected[Y][1], actual_exponent)
            split_marks += 1
    require(split_marks == 79560, split_marks)

    excess_rows = []
    for eY in sorted(excess_groups):
        source, actual = excess_groups[eY]
        defect = signed_defect(source, actual)
        require(defect, (eY, "fixed context excess unexpectedly vanishes"))
        excess_rows.append({
            "context_excess": eY, "records": sum(source.values()),
            "signed_defect": sparse(defect),
            "signed_defect_l1": sum(abs(value) for value in defect.values()),
            "polynomial_pair_sha256": polynomial_pair_digest(source, actual),
            "nonzero_obstruction": True,
        })
    require([row["context_excess"] for row in excess_rows] == list(range(8)), excess_rows)

    selected_rows = []
    for Y in CONTEXT_WORDS:
        source, actual = selected[Y]
        defect = signed_defect(source, actual)
        require(bool(defect) == bool(Y), (Y, "selected context vanishing boundary"))
        selected_rows.append({
            "Y": Y, "components": components(Y), "context_excess": total_excess(Y),
            "records": sum(source.values()), "source_polynomial": sparse(source),
            "actual_polynomial": sparse(actual), "signed_defect": sparse(defect),
            "signed_defect_l1": sum(abs(value) for value in defect.values()),
            "fixed_context_stratum_vanishes": not bool(defect),
        })

    tail_rows = []
    for kind, groups in (("left_components_n", tail_n), ("right_inner_mark_a0", tail_a)):
        for key in sorted(groups):
            source, actual = groups[key]
            require(source == actual, (kind, key, "tail sum"))
            tail_rows.append({
                "kind": kind, "value": key, "records": sum(source.values()),
                "signed_defect": sparse(signed_defect(source, actual)),
                "independent_telescope": False,
                "reason": "tail sum of fixed-A slices, not an independent Catalan recursion",
            })
    return {
        "delta": DIAGNOSTIC_DELTA, "orders": list(DIAGNOSTIC_ORDERS),
        "fixed_a_slices": fixed_a_rows, "real_nested_records": total_records,
        "aggregate_signed_defect": sparse(signed_defect(total_source, total_actual)),
        "order_eleven_records": len(order_eleven), "order_eleven_split_marks": split_marks,
        "order_eleven_context_excess_strata": excess_rows,
        "order_eleven_selected_contexts": selected_rows,
        "order_eleven_tail_sum_controls": tail_rows,
        "all_fixed_context_excess_strata_are_nonzero": True,
        "empty_context_is_the_only_selected_zero_stratum": True,
        "tail_zero_layers_are_not_new_telescopes": True,
        "arbitrary_order_defect_seven_identity_proved_here": False,
        "finite_diagnostic_not_grid_or_formal_closure": True,
    }


def build_analysis() -> dict:
    coordinate = coordinate_law_replay()
    normal_form = normal_form_replay()
    context = context_recursion_replay()
    obstacle = defect_seven_obstacle_replay()
    summary = {
        "star_zero_law_for_arbitrary_suffix_proved": True,
        "Omega_equals_minus_Psi_for_arbitrary_component_proved": True,
        "actual_prefix_shift_s_equals_r0_proved": True,
        "leading_star_geometric_factors_for_arbitrary_block_proved": True,
        "left_context_residual_recursion_proved": True,
        "cross_defect_Catalan_telescope_closed": False,
        "arbitrary_component_defect_vanishing_proved": False,
        "defect_seven_arbitrary_order_identity_or_closed_form_proved": False,
        "fixed_left_context_strata_vanish": False,
        "defect_seven_real_nested_records": obstacle["real_nested_records"],
        "defect_seven_context_excess_nonzero_strata": len(obstacle["order_eleven_context_excess_strata"]),
        "short_Gaussian_formula_proved": False,
        "original_problem_solved": False,
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {
        "schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "depth-two star/Omega coordinate simplification, leading-star factors, exact left-context recursion, and finite defect-seven obstruction diagnostics",
        "coordinate_law_replay": coordinate,
        "simplified_shift_and_leading_factor_replay": normal_form,
        "context_recursion_replay": context,
        "defect_seven_obstacle_diagnostic": obstacle,
        "summary": summary,
        "exact_formula": {
            "star_coordinate_law": "Phi_(R,B)(star)=1-r0 and Psi_(R,B)(star)=0",
            "component_Omega": "Omega(F;B,R)=-Psi_(R,B)(F)",
            "prefix_shift": "s=r0; H=r0*k-sum_i Psi_(R,B)(F_i)",
            "chain_family": "Omega(1(10)^(h-1)0;B,R)=(h-1)(N_2(b(R))+c(B)-1)",
            "leading_star_factors": "source 1-z*q^e; actual 1-z*q^delta, with delta=e+r0",
            "context_recursion": "res(YD,j+n,a+n)=res(D,j,a)+n*r0+sum_(F in Y) Omega(F,Z), n=c(Y)",
            "context_defect": "delta(YD,j+n)=delta(D,j)+e(Y), e(Y)=len(Y)/2-c(Y)",
            "leading_star_exponents": "ell(10D)=ell(D)+e(D); res(10D,j+1,a+1)=res(D,j,a)+r0; actual truncated exponent increases by delta",
        },
        "scope_boundary": [
            "The coordinate, leading-factor, and context recursion theorems hold for arbitrary legal words and templates.",
            "The defect-seven section is a finite real nested obstruction diagnostic at orders nine through eleven, not a grid certificate or an arbitrary-order identity.",
            "Fixed left contexts and fixed left-context excess strata need not vanish; a naive context-by-context Catalan induction is therefore invalid.",
            "Tail sums over fixed-A slices are not independent telescopes and are not promoted to a new recursion.",
            "Arbitrary component-defect source-actual vanishing, defect-seven arbitrary-order closure, and a short Gaussian formula remain unproved.",
            "General fixed (j,a), fixed (j,a,S), global zero defect, the common target value, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, a natural area partner, and the original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 255)),
        "safety_and_honesty": [
            "Branch 01 and every round <=254 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only explicit coordinates, nested records, and exact integer arithmetic are used.",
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
