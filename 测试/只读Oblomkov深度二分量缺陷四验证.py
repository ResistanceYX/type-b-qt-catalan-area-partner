"""Independent round-252 actual-closure verifier; no project imports."""
from __future__ import annotations

import argparse
import collections
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-component-defect-four.json"
ROUND = 252
SECTION = 258
DELTA = 4
STAR = "10"
TAIL = collections.Counter({0: 2, 1: 3, 2: 4, 3: 3, 4: 2, 5: 1})
ACTUAL_ORDERS = tuple(range(6, 13))
DETAILED_ORDERS = tuple(range(6, 11))
SOURCE_LAW_ORDERS = tuple(range(1, 11))
RESIDUAL_LAW_ORDERS = tuple(range(2, 11))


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


def shifted(counter: collections.Counter, amount: int) -> collections.Counter:
    return collections.Counter({key + amount: value for key, value in counter.items()})


def convolve(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter()
    for a, u in left.items():
        for b, v in right.items():
            add_term(answer, a + b, u * v)
    return clean_counter(answer)


@lru_cache(maxsize=None)
def gaussian(N: int, k: int) -> collections.Counter:
    require(type(N) is int and N >= 0 and type(k) is int and k >= 0, (N, k))
    answer = collections.Counter()
    if k > N:
        return answer
    def build(parts: int, cap: int, total: int) -> None:
        if parts == 0:
            add_term(answer, total)
            return
        if parts == 1:
            for value in range(cap + 1):
                add_term(answer, total + value)
            return
        for value in range(cap, -1, -1):
            build(parts - 1, value, total + value)
    build(k, N - k, 0)
    return answer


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
    """Independent generation: filter and sort all balanced words."""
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
    require(raney_rebuild_depth_two(factors) == word, (word, factors))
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
    return {"D": word, "j": j, "a": a, "z": z, "y": image,
            "R": row["R"], "S": row["S"], "P": row["P"], "A": row["A"], "B": row["B"],
            "D_U": source_U, "target_exponent": target, "image_U": image_U,
            "D_L": row["D_L"], "D_R": row["D_R"], "H": row["H"],
            "residual": row["residual"]}


@dataclass(frozen=True)
class RationalTerm:
    """coefficient*q^q_power*z^z_power*w^w_power / denominators."""
    coefficient: int
    q_power: int
    z_power: int = 0
    w_power: int = 0
    z_denominator: tuple[int, ...] = ()
    w_denominator: tuple[int, ...] = ()


@lru_cache(maxsize=None)
def primitive_words(h: int) -> tuple[str, ...]:
    """Primitive Dyck words of semilength h, in lexicographic order."""
    require(type(h) is int and h >= 1, h)
    return tuple("1" + word + "0" for word in dyck_words(h - 1))


@lru_cache(maxsize=None)
def ordered_templates(excess: int) -> tuple[tuple[str, ...], ...]:
    """Ordered non-star templates whose component excesses sum to excess."""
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
    """Fixed-length primitive sequences, including stars, with exact excess."""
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
    left = b_values(F)
    right = b_values(G)
    dinv = sum(u - v in (0, 1) for u in left for v in right)
    return len(F) * len(G) // 4 - dinv


def sequence_defect(words) -> int:
    """Concatenation law: internal defects plus ordered cross defects."""
    words = tuple(words)
    return (sum(internal_defect(F) for F in words)
            + sum(non_dinv_cross(words[s], words[t])
                  for s in range(len(words)) for t in range(s + 1, len(words))))


def source_defect_local(word: str) -> int:
    """Star-relative form of the arbitrary-Dyck-word local defect law."""
    factors = dyck_components(word)
    c = len(factors)
    answer = 0
    for s, F in enumerate(factors, 1):
        if F == STAR:
            continue
        answer += (internal_defect(F) + (s - 1) * non_dinv_cross(STAR, F)
                   + (c - s) * non_dinv_cross(F, STAR))
    for s in range(c):
        for t in range(s + 1, c):
            F, G = factors[s], factors[t]
            if F == STAR or G == STAR:
                continue
            answer += (non_dinv_cross(F, G) - non_dinv_cross(F, STAR)
                       - non_dinv_cross(STAR, G))
    return answer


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


def phi_psi_difference(F: str, Z: tuple[str, ...]) -> int:
    B, R = Z[0][1:-1], Z[1:]
    return _phi(F, B, R) - _psi(F, B, R)


def omega(F: str, Z: tuple[str, ...]) -> int:
    """Omega(F;B,R), with Z=(1B0,F_{j+1},...,F_c)."""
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
    """Sum strict special-component positions and all intervening stars."""
    template = tuple(template)
    k = len(template)
    alpha = [non_dinv_cross(STAR, F) - non_dinv_cross(F, STAR) for F in template]
    b = sum(non_dinv_cross(F, STAR) for F in template) + eta(STAR)
    C = sum(
        internal_defect(F) - non_dinv_cross(STAR, F) + eta(F) - eta(STAR)
        for F in template
    )
    C += sum(
        non_dinv_cross(template[i], template[l])
        - non_dinv_cross(template[i], STAR) - non_dinv_cross(STAR, template[l])
        for i in range(k) for l in range(i + 1, k)
    )
    beta = [sum(alpha[i:]) for i in range(k)]
    # The baseline position of special component i is i, hence i*alpha_i.
    q_power = C + sum((i + 1) * alpha[i] for i in range(k)) + k * b
    denominator = (b,) + tuple(b + value for value in beta)
    return {"q_power": q_power, "denominator": denominator, "power": k}


def _decompositions():
    for total_excess in range(DELTA + 1):
        z_count = DELTA + 1 - total_excess
        r0 = z_count - 1
        for z_excess in range(total_excess + 1):
            for Z in explicit_sequences(z_count, z_excess):
                for p_excess in range(total_excess - z_excess + 1):
                    m_excess = total_excess - z_excess - p_excess
                    for A_P in ordered_templates(p_excess):
                        for A_M in ordered_templates(m_excess):
                            yield A_P, A_M, Z, r0


def _block_weights(A_P, A_M, Z):
    def cross(F):
        return sum(non_dinv_cross(F, G) for G in Z)

    p_middle_star = sum(non_dinv_cross(STAR, G) for G in A_M)
    m_prefix_star = sum(non_dinv_cross(F, STAR) for F in A_P)

    def eta_P(F):
        return cross(F) + (p_middle_star if F == STAR else 0)

    def eta_M(F):
        return cross(F) + (m_prefix_star if F == STAR else 0)

    constant = sequence_defect(Z) + sum(
        non_dinv_cross(F, G) for F in A_P for G in A_M
    )
    return constant, eta_P, eta_M


def generating_terms() -> tuple[RationalTerm, ...]:
    """Signed source-minus-actual terms; every actual z exponent is shifted."""
    terms = []
    decompositions = 0
    for A_P, A_M, Z, r0 in _decompositions():
        decompositions += 1
        constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
        P = position_data(A_P, eta_P)
        P_actual = position_data(A_P, lambda F: eta_P(F) + omega(F, Z))
        M = position_data(A_M, eta_M)
        common = dict(z_power=P["power"], w_power=M["power"],
                      w_denominator=M["denominator"])
        terms.append(RationalTerm(1, constant + P["q_power"] + M["q_power"],
                                  z_denominator=P["denominator"], **common))
        zpa0 = P_actual["denominator"]
        zpa = tuple(r0 + value for value in zpa0)
        terms.append(RationalTerm(-1, constant + P_actual["q_power"] + M["q_power"]
                                  + r0 * P_actual["power"],
                                  z_denominator=zpa, **common))
    require(decompositions == 256 and len(terms) == 512, (decompositions, len(terms)))
    return tuple(terms)


def source_base_terms() -> tuple[RationalTerm, ...]:
    """w^3 times the 126-block source base minus its Gaussian generating form."""
    terms = []
    decompositions = 0
    for A_P, A_M, Z, r0 in _decompositions():
        if A_P:
            continue
        decompositions += 1
        constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
        M = position_data(A_M, eta_M)
        # At algebraic a=0, take the z^0 coefficient of the empty prefix sum.
        require(position_data(A_P, eta_P)["power"] == 0, A_P)
        terms.append(RationalTerm(1, constant + M["q_power"],
                                  w_power=M["power"] + 3,
                                  w_denominator=M["denominator"]))
    require(decompositions == 126, decompositions)

    def emit(coefficient, q_power, w_power, denominator=()):
        if coefficient:
            terms.append(RationalTerm(coefficient, q_power, w_power=w_power,
                                      w_denominator=tuple(denominator)))

    # Subtract P_4(w)-I_4(w).
    emit(-1, 0, 0, range(5))
    for u in range(3):
        for power, coefficient in gaussian(u + 4, 4).items():
            emit(coefficient, power, u)
    # Subtract q[P_3(qw)-I_3(qw)].
    emit(-1, 1, 0, range(1, 5))
    for u in range(3):
        for power, coefficient in gaussian(u + 3, 3).items():
            emit(coefficient, power + 1 + u, u)
    # Subtract the three explicit correction expressions.
    emit(-1, 8, 3)
    emit(-1, 9, 3)
    emit(1, 15, 5, (3, 4))
    emit(1, 16, 5, (3, 4))
    for power, coefficient in TAIL.items():
        emit(coefficient, 8 + power, 3, (4,))
    require(len(terms) == 165, len(terms))
    return tuple(terms)


def term_bounds(terms: tuple[RationalTerm, ...]) -> dict:
    """Valid numerator degree bounds after clearing the common denominator."""
    use_z = any(term.z_power or term.z_denominator for term in terms)
    variables = (("z",) if use_z else ()) + ("w",)
    common = {name: tuple(range(DELTA + 1)) for name in variables}
    q_min = min(term.q_power for term in terms)
    q_max = -10**9
    degrees = {name: 0 for name in variables}
    for term in terms:
        q_top = term.q_power
        for name in variables:
            denominator = getattr(term, name + "_denominator")
            require(len(denominator) == len(set(denominator)),
                    (name, denominator, "multiplicity exceeds common denominator"))
            require(set(denominator) <= set(common[name]),
                    (name, denominator, "outside common denominator"))
            missing = tuple(value for value in common[name] if value not in denominator)
            q_top += sum(missing)
            power = getattr(term, name + "_power") + len(missing)
            degrees[name] = max(degrees[name], power)
        q_max = max(q_max, q_top)
    if use_z:
        # One spare interpolation line in each finite-variable direction keeps
        # the same strict 6x6 certificate used during exploration.
        degrees = {name: max(degree, DELTA + 1) for name, degree in degrees.items()}
    answer = {"q_min": q_min, "q_max": q_max}
    answer.update({name + "_degree": degree for name, degree in degrees.items()})
    answer["factors"] = {name: [[value, 1] for value in values]
                         for name, values in common.items()}
    return answer


def evaluate_exact_grid(terms: tuple[RationalTerm, ...], bounds: dict) -> dict:
    """Prove the cleared numerator zero by exact multivariate interpolation."""
    ranges = {"q": range(2, bounds["q_max"] + 3)}
    for name in ("z", "w"):
        if name + "_degree" in bounds:
            ranges[name] = range(2, bounds[name + "_degree"] + 3)
    digest = hashlib.sha256()
    cells = 0

    def evaluate(q, z, w):
        total = Fraction(0)
        for term in terms:
            numerator = (term.coefficient * q**term.q_power
                         * z**term.z_power * w**term.w_power)
            denominator = 1
            for exponent in term.z_denominator:
                denominator *= 1 - z * q**exponent
            for exponent in term.w_denominator:
                denominator *= 1 - w * q**exponent
            require(denominator != 0, (q, z, w, term, "zero denominator"))
            total += Fraction(numerator, denominator)
        return total

    if "z_degree" in bounds:
        iterator = ((q, z, w) for q in ranges["q"] for z in ranges["z"] for w in ranges["w"])
    else:
        iterator = ((q, 0, w) for q in ranges["q"] for w in ranges["w"])
    for q, z, w in iterator:
        value = evaluate(q, z, w)
        cell = {"q": q, "value": str(value)}
        if "z_degree" in bounds:
            cell["z"] = z
        cell["w"] = w
        digest.update(canonical_bytes(cell))
        require(value == 0, ("nonzero exact interpolation cell", cell))
        cells += 1
    return {"exact_rational_grid_cells": cells, "all_cells_zero": True,
            "grid_sha256": digest.hexdigest()}


def q_integer_laurent(n: int) -> collections.Counter:
    """[n]_q=(1-q^n)/(1-q), including the Laurent extension n<0."""
    require(type(n) is int, n)
    if n >= 0:
        return collections.Counter({i: 1 for i in range(n)})
    return collections.Counter({i: -1 for i in range(n, 0)})


def combine(*polynomials: collections.Counter) -> collections.Counter:
    """Signed addition; Counter's '+' would discard nonpositive coefficients."""
    answer = collections.Counter()
    for polynomial in polynomials:
        answer.update(polynomial)
    return clean_counter(answer)


def negate(polynomial: collections.Counter) -> collections.Counter:
    return collections.Counter({key: -value for key, value in polynomial.items() if value})


def multiply(*polynomials: collections.Counter) -> collections.Counter:
    answer = collections.Counter({0: 1})
    for polynomial in polynomials:
        answer = convolve(answer, polynomial)
    return answer


def closed_polynomial(m: int) -> collections.Counter:
    require(type(m) is int and m >= 5, m)
    correction = multiply(
        shifted(q_integer_laurent(m - 6), 3 * m - 6),
        collections.Counter({0: 1, 1: 1}),
    )
    answer = combine(
        gaussian(m + 2, 4),
        shifted(gaussian(m + 1, 3), m - 1),
        negate(correction),
        negate(shifted(TAIL, 4 * m - 12)),
    )
    require(answer and min(answer) >= 0, (m, sparse(answer), "negative final exponent"))
    expected = (m - 3) * (m + 2) * (m + 3) * (m + 4) // 24
    require(sum(answer.values()) == expected, (m, sum(answer.values()), expected))
    return answer


def closed_slice(m: int, a: int) -> collections.Counter:
    j = m - DELTA
    require(type(m) is int and m >= 6 and type(a) is int and 1 <= a < j, (m, a))
    base = m * (m - 1) // 2 + j
    answer = collections.Counter()
    for exponent, coefficient in closed_polynomial(m).items():
        add_term(answer, base + a - exponent, coefficient)
    return clean_counter(answer)


@lru_cache(maxsize=None)
def source_words(m: int) -> tuple[str, ...]:
    require(type(m) is int and m >= 5, m)
    return tuple(word for word in dyck_words(m) if components(word) >= m - DELTA)


def raw_source_polynomial(m: int) -> collections.Counter:
    C = m * (m - 1) // 2
    answer = collections.Counter()
    for word in source_words(m):
        add_term(answer, C - statistics(word)["U"])
    return answer


def laurent_boundary_certificate() -> dict:
    polynomial = closed_polynomial(5)
    raw = raw_source_polynomial(5)
    require(raw == polynomial, (5, "Laurent boundary"))
    require(sum(polynomial.values()) == 42, sparse(polynomial))
    return {
        "m": 5, "source_records": 42, "term_count": sum(polynomial.values()),
        "q_integer_input": -1, "laurent_rule": "[-1]_q=-q^(-1)",
        "minimum_final_exponent": min(polynomial),
        "source_polynomial": sparse(raw), "closed_polynomial": sparse(polynomial),
        "actual_nested_records": 0,
        "reason_no_actual_slice": "j=m-4=1 leaves no legal 1<=a<j",
        "algebraic_base_only": True,
    }


def actual_certificate(m: int, a: int, detailed: bool = False) -> dict:
    """Real nested images cross-check the arbitrary-order formal identity."""
    j = m - DELTA
    require(type(m) is int and m >= 6 and type(a) is int and 1 <= a < j, (m, a))
    C = m * (m - 1) // 2
    base = C + j
    source = collections.Counter()
    actual = collections.Counter()
    cut = collections.Counter()
    records = []
    digest = hashlib.sha256()
    for D in source_words(m):
        row = nested_certificate(D, j, a)
        ell = C - row["D_U"]
        predicted = residual_local(D, j, a)
        require(row["residual"] == predicted, (m, a, D, row["residual"], predicted))
        h = ell + predicted
        target = base + a - ell
        require((row["target_exponent"], row["image_U"]) == (target, base + a - h),
                (m, a, D, row, ell, h))
        add_term(source, target)
        add_term(actual, row["image_U"])
        add_term(cut, h)
        record = {
            **{key: row[key] for key in
               ("D", "j", "a", "y", "D_U", "target_exponent", "image_U",
                "D_L", "D_R", "H", "residual")},
            "predicted_residual": predicted, "source_defect": ell, "cut_defect": h,
        }
        digest.update(canonical_bytes(record))
        if detailed:
            records.append(record)
    closed = closed_slice(m, a)
    require(source == actual == closed, (m, a, "real nested actual equality"))
    require(cut == closed_polynomial(m), (m, a, "cut defect histogram"))
    return {
        "m": m, "j": j, "a": a, "base": base,
        "source_records": len(source_words(m)), "detailed": detailed,
        "records": records, "records_sha256": digest.hexdigest(),
        "source_polynomial": sparse(source), "actual_polynomial": sparse(actual),
        "closed_polynomial": sparse(closed), "cut_defect_polynomial": sparse(cut),
        "signed_defect": [],
        "replay_role": "finite cross-check of an arbitrary-order theorem",
        "arbitrary_order_proof_depends_on_this_replay": False,
    }


def actual_shift_replay(replay: list[dict]) -> list[dict]:
    groups = {(row["m"], row["a"]): row for row in replay}
    answer = []
    for m in ACTUAL_ORDERS:
        for a in range(1, m - DELTA - 1):
            left, right = groups[m, a], groups[m, a + 1]
            for kind in ("source", "actual", "closed"):
                first = collections.Counter(dict(left[kind + "_polynomial"]))
                second = collections.Counter(dict(right[kind + "_polynomial"]))
                require(shifted(first, 1) == second, (m, a, kind, "actual a-shift"))
            require(left["cut_defect_polynomial"] == right["cut_defect_polynomial"],
                    (m, a, "cut histogram"))
            answer.append({"m": m, "j": m - DELTA, "a": a, "next_a": a + 1,
                           "source_shift": True, "actual_shift": True,
                           "closed_shift": True, "cut_histogram_unchanged": True,
                           "finite_replay_of_proved_shift": True})
    return answer


def local_law_replay() -> dict:
    source_digest = hashlib.sha256()
    source_records = 0
    for m in SOURCE_LAW_ORDERS:
        C = m * (m - 1) // 2
        for D in dyck_words(m):
            ell = C - statistics(D)["U"]
            local = source_defect_local(D)
            direct = sequence_defect(dyck_components(D))
            require(ell == local == direct, (m, D, ell, local, direct))
            source_digest.update(canonical_bytes({"m": m, "D": D, "defect": ell}))
            source_records += 1

    residual_digest = hashlib.sha256()
    residual_records = 0
    omega_values = set()
    for m in RESIDUAL_LAW_ORDERS:
        for D in dyck_words(m):
            factors = dyck_components(D)
            for j in range(1, len(factors) + 1):
                Z = factors[j - 1:]
                for F in factors:
                    require(phi_psi_difference(F, Z) == phi_psi_difference(STAR, Z),
                            (m, D, j, F, "Phi-Psi difference"))
                for a in range(1, j):
                    actual = coordinate_residual(D, j, a)["residual"]
                    predicted = residual_local(D, j, a)
                    require(actual == predicted, (m, D, j, a, actual, predicted))
                    omega_values.update(omega(F, Z) for F in factors[:a])
                    residual_digest.update(canonical_bytes({
                        "m": m, "D": D, "j": j, "a": a, "residual": actual,
                    }))
                    residual_records += 1
    require(source_records == 23713 and residual_records == 66727,
            (source_records, residual_records))
    return {
        "source_defect_law": {
            "orders": list(SOURCE_LAW_ORDERS), "dyck_words": source_records,
            "all_coordinate_and_local_defects_match": True,
            "records_sha256": source_digest.hexdigest(),
            "arbitrary_order_coordinate_identity": True,
        },
        "residual_omega_law": {
            "orders": list(RESIDUAL_LAW_ORDERS), "double_mark_records": residual_records,
            "all_coordinate_and_local_residuals_match": True,
            "all_phi_psi_differences_match_star": True,
            "records_sha256": residual_digest.hexdigest(),
            "observed_omega_min": min(omega_values), "observed_omega_max": max(omega_values),
            "observed_range_is_not_a_general_bound": True,
            "arbitrary_order_coordinate_identity": True,
        },
    }


def _grid_certificate(terms, decompositions):
    bounds = term_bounds(terms)
    result = evaluate_exact_grid(terms, bounds)
    answer = {"decompositions": decompositions, "signed_terms": len(terms), **bounds, **result}
    return answer


def build_analysis() -> dict:
    actual_grid = _grid_certificate(generating_terms(), 256)
    require((actual_grid["q_min"], actual_grid["q_max"],
             actual_grid["z_degree"], actual_grid["w_degree"],
             actual_grid["exact_rational_grid_cells"]) == (0, 23, 5, 5, 864), actual_grid)
    base_grid = _grid_certificate(source_base_terms(), 126)
    require((base_grid["q_min"], base_grid["q_max"], base_grid["w_degree"],
             base_grid["exact_rational_grid_cells"]) == (0, 19, 8, 180), base_grid)

    local = local_law_replay()
    boundary = laurent_boundary_certificate()
    actual = [actual_certificate(m, a, m in DETAILED_ORDERS)
              for m in ACTUAL_ORDERS for a in range(1, m - DELTA)]
    shifts = actual_shift_replay(actual)
    detailed_records = sum(len(row["records"]) for row in actual)
    finite_records = sum(row["source_records"] for row in actual)
    require((len(actual), finite_records, detailed_records, len(shifts)) ==
            (28, 20426, 6146, 21), (len(actual), finite_records, detailed_records, len(shifts)))

    summary = {
        "source_actual_decompositions": actual_grid["decompositions"],
        "source_actual_signed_terms": actual_grid["signed_terms"],
        "source_actual_exact_grid_cells": actual_grid["exact_rational_grid_cells"],
        "base_decompositions": base_grid["decompositions"],
        "base_signed_terms": base_grid["signed_terms"],
        "base_exact_grid_cells": base_grid["exact_rational_grid_cells"],
        "source_law_dyck_words": local["source_defect_law"]["dyck_words"],
        "residual_law_double_mark_records": local["residual_omega_law"]["double_mark_records"],
        "finite_actual_orders": [min(ACTUAL_ORDERS), max(ACTUAL_ORDERS)],
        "finite_actual_groups": len(actual), "finite_actual_records": finite_records,
        "finite_detailed_records": detailed_records,
        "finite_actual_shift_cells": len(shifts),
        "arbitrary_order_source_defect_local_law_proved": True,
        "arbitrary_order_residual_omega_law_proved": True,
        "arbitrary_order_source_actual_vanishing_proved": True,
        "arbitrary_order_actual_a_shift_proved": True,
        "algebraic_zero_mark_is_not_nested_record": True,
        "cross_block_cancellation_is_not_a_recordwise_permutation": True,
        "general_delta_stratified_vanishing_proved": False,
        "general_fixed_numeric_mark_vanishing_proved": False,
        "general_fixed_middle_word_vanishing_proved": False,
        "general_component_defect_vanishing_proved": False,
        "component_defect_five_or_above_proved": False,
        "global_vanishing_proved": False, "common_target_value_proved": False,
        "original_problem_solved": False,
    }
    raw = {
        "round": ROUND, "section": SECTION, "delta": DELTA,
        "parameters": {
            "actual_orders_m": list(ACTUAL_ORDERS),
            "detailed_actual_orders_m": list(DETAILED_ORDERS),
            "source_law_orders_m": list(SOURCE_LAW_ORDERS),
            "residual_law_orders_m": list(RESIDUAL_LAW_ORDERS),
            "tail": sparse(TAIL),
        },
        "exact_formula": {
            "domain": "m>=6 and 1<=a<m-4; algebraic base a=0 is separate",
            "source_defect": "ell(D)=binomial(m,2)-U(D)",
            "local_cross": ("X(F,G)=|F||G|/4-#{(u,v) in b(F)x b(G):u-v in {0,1}}; "
                            "ell(LR)=ell(L)+ell(R)+X(L,R)"),
            "residual": ("r(D,j,a)=r0*a+sum_(1<=s<=a) Omega(F_s;B,R), "
                         "r0=c-j, Z=(F_j,...,F_c), F_j=1B0"),
            "position_generating_sum": ("G_(T,eta)(v)=q^(C+sum_i i*alpha_i)(v*q^b)^k/"
                                         "((1-v*q^b)*product_i(1-v*q^(b+beta_i)))"),
            "actual_denominator_shift": "zpa=tuple(r0+value for value in zpa0)",
            "closed_polynomial": ("K_m^(4)(q)={m+2 choose 4}_q+q^(m-1){m+1 choose 3}_q"
                                   "-q^(3m-6)(1+q)[m-6]_q-q^(4m-12)T(q)"),
            "tail": "T(q)=2+3q+4q^2+3q^3+2q^4+q^5",
            "laurent_rule": "[n]_q=(1-q^n)/(1-q), hence [-1]_q=-q^(-1)",
            "actual_slice": ("T_(m,m-4,a)=V_(m,m-4,a)=x^(binomial(m,2)+m-4+a)"
                              "K_m^(4)(x^(-1)) for every m>=6 and 1<=a<m-4"),
            "actual_shift": "V_(m,m-4,a+1)=x V_(m,m-4,a) for m>=7 and 1<=a<m-5",
            "term_count": ("K_m^(4)(1)=binomial(m+2,4)+binomial(m+1,3)-(2m+3)"
                            "=(m-3)(m+2)(m+3)(m+4)/24"),
            "proof": ("The 864-cell certificate proves source-actual equality for arbitrary "
                      "a,L after clearing nonzero denominators. The 180-cell certificate "
                      "proves the w^3-weighted algebraic base equal to the Gaussian form. "
                      "Grid sizes strictly exceed numerator degrees 23,5,5 and 19,8."),
            "general_fixed_middle_word_vanishing_proved": False,
            "global_vanishing_proved": False, "common_target_value_proved": False,
        },
        "source_actual_interpolation_certificate": actual_grid,
        "gaussian_base_interpolation_certificate": base_grid,
        "local_law_replay": local,
        "laurent_boundary": boundary,
        "finite_actual_replay": actual,
        "finite_actual_a_shift_replay": shifts,
        "verification_summary": summary,
        "scope_boundary": (
            "Arbitrary-order closure is proved for the real actual slice at j=m-4 and "
            "component defect four, together with its adjacent-a aggregate shift. The "
            "proof uses local non-dinv weights, 256 source/actual blocks, exact rational "
            "interpolation, and a 126-block algebraic a=0 Gaussian base; a=0 is not a "
            "nested-cycle record. Cancellation is across generating blocks, not a "
            "recordwise permutation. Real nested images and finite local-law replays are "
            "cross-checks, not proof premises. This does not prove general fixed-(j,a) "
            "or fixed-(j,a,S) vanishing, general Delta-U stratified lifting, component "
            "defect five or above, global vanishing, P_m=Q_(m,1)+Q_(m,2), candidates "
            "234.A-B, the arbitrary-k kernel, the four-branch recurrence, general "
            "marginals, a natural area partner, or the original problem. Round 251 and "
            "earlier witnesses are unchanged. No package, upload, full-repository test "
            "run, or round 253 is claimed."
        ),
    }
    return json.loads(canonical_bytes(raw))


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
    args = parser.parse_args(argv)
    require(not (args.write and args.verify), "choose only one of --write/--verify")
    result = build_analysis()
    if args.write:
        write_new(result)
    elif args.verify:
        verify_witness()
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
