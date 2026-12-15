"""Independent round-254 defect-six verifier; no project imports."""
from __future__ import annotations

import argparse
import collections
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-component-defect-six.json"
ROUND = 254
SECTION = 260
DELTA = 6
CERTIFICATE_DELTAS = tuple(range(7))
NORMAL_FORM_DELTAS = tuple(range(8))
ACTUAL_ORDERS = tuple(range(8, 13))
DETAILED_ORDERS = tuple(range(8, 11))
BASE_REPLAY_ORDERS = tuple(range(7, 13))
DEFECT_FIVE_BASE_REPLAY_ORDERS = tuple(range(6, 13))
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


def decompositions(delta: int):
    """Unified prefix/middle/explicit-suffix blocks at fixed component defect."""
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


def source_orbit_count(delta: int, m: int) -> int:
    require(type(delta) is int and delta >= 0 and type(m) is int and m >= delta + 1,
            (delta, m))
    first = math.comb(m + delta - 1, delta)
    second = math.comb(m + delta - 1, delta - 2) if delta >= 2 else 0
    answer = first - second
    product = ((m - delta + 1) * math.comb(m + delta, delta)) // (m + 1)
    require(answer == product, (delta, m, answer, product))
    return answer


def prefix_shift(template: tuple[str, ...], P: dict, Z: tuple[str, ...], r0: int):
    """Return s,H for q^Q/D(z) -> q^(Q+H)/D(zq^s)."""
    s = r0 + omega(STAR, Z)
    H = r0 * len(template) + sum(omega(F, Z) for F in template)
    require(type(P["q_power"]) is int and P["power"] == len(template), (template, P))
    return s, H


def normal_form_replay() -> dict:
    """Compare the shift normal form with both explicit position_data calls."""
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
            s, H = prefix_shift(A_P, P, Z, r0)
            require(P_actual["power"] == P["power"], (delta, A_P, Z, "power"))
            require(P_actual["q_power"] + r0 * len(A_P) == P["q_power"] + H,
                    (delta, A_P, Z, "q shift"))
            require(tuple(r0 + value for value in P_actual["denominator"]) ==
                    tuple(s + value for value in P["denominator"]),
                    (delta, A_P, Z, "denominator shift"))
            row = {"delta": delta, "block": count, "s": s, "H": H}
            digest.update(canonical_bytes(row))
            count += 1
        require(count == 4 ** delta, (delta, count))
        rows.append({"delta": delta, "blocks": count})
        total += count
    require(total == 21845, total)
    return {"orders": list(NORMAL_FORM_DELTAS), "rows": rows, "blocks": total,
            "all_explicit_double_substitutions_match_shift_normal_form": True,
            "rows_sha256": digest.hexdigest(),
            "arbitrary_template_theorem_replayed_not_proved_by_finite_rows": True}


def raw_generating_terms(delta: int) -> tuple[RationalTerm, ...]:
    """Raw signed terms, using the proved prefix shift normal form."""
    terms = []
    for A_P, A_M, Z, r0 in decompositions(delta):
        constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
        P = position_data(A_P, eta_P)
        M = position_data(A_M, eta_M)
        s, H = prefix_shift(A_P, P, Z, r0)
        zpa = tuple(s + value for value in P["denominator"])
        common = dict(z_power=P["power"], w_power=M["power"],
                      w_denominator=M["denominator"])
        terms.append(RationalTerm(1, constant + P["q_power"] + M["q_power"],
                                  z_denominator=P["denominator"], **common))
        terms.append(RationalTerm(-1, constant + P["q_power"] + M["q_power"] + H,
                                  z_denominator=zpa, **common))
    require(len(terms) == 2 * 4 ** delta, (delta, len(terms)))
    return tuple(terms)


def compress_terms(terms) -> tuple[RationalTerm, ...]:
    """Add coefficients of exactly identical rational monomials, then sort."""
    grouped = collections.Counter()
    for term in terms:
        key = (term.q_power, term.z_power, term.w_power,
               term.z_denominator, term.w_denominator)
        grouped[key] += term.coefficient
    answer = []
    for q_power, z_power, w_power, z_denominator, w_denominator in sorted(grouped):
        coefficient = grouped[(q_power, z_power, w_power, z_denominator, w_denominator)]
        if coefficient:
            answer.append(RationalTerm(coefficient, q_power, z_power, w_power,
                                       z_denominator, w_denominator))
    return tuple(answer)


def generating_terms(delta: int) -> tuple[RationalTerm, ...]:
    return compress_terms(raw_generating_terms(delta))


def rational_term_json(term: RationalTerm) -> dict:
    return {"coefficient": term.coefficient, "q_power": term.q_power,
            "z_power": term.z_power, "w_power": term.w_power,
            "z_denominator": list(term.z_denominator),
            "w_denominator": list(term.w_denominator)}


def terms_digest(terms) -> str:
    return hashlib.sha256(canonical_bytes([rational_term_json(term) for term in terms])).hexdigest()


def term_bounds(terms: tuple[RationalTerm, ...], delta: int) -> dict:
    common = {name: tuple(range(delta + 1)) for name in ("z", "w")}
    q_min = min((term.q_power for term in terms), default=0)
    q_max = -10 ** 9 if terms else 0
    degrees = {name: 0 for name in ("z", "w")}
    for term in terms:
        q_top = term.q_power
        for name in ("z", "w"):
            denominator = getattr(term, name + "_denominator")
            require(len(denominator) == len(set(denominator)),
                    (delta, name, denominator))
            require(set(denominator) <= set(common[name]),
                    (delta, name, denominator, "outside common denominator"))
            missing = tuple(value for value in common[name] if value not in denominator)
            q_top += sum(missing)
            degrees[name] = max(degrees[name],
                                getattr(term, name + "_power") + len(missing))
        q_max = max(q_max, q_top)
    degrees = {name: max(degree, delta + 1) for name, degree in degrees.items()}
    answer = {"q_min": q_min, "q_max": q_max, "q_degree": q_max - q_min,
              "factors": {name: [[value, 1] for value in values]
                          for name, values in common.items()}}
    answer.update({name + "_degree": degree for name, degree in degrees.items()})
    return answer


def evaluate_exact_grid(terms: tuple[RationalTerm, ...], bounds: dict) -> dict:
    """Direct Fraction addition by original denominator group; no global clearing."""
    groups = collections.defaultdict(list)
    for term in terms:
        groups[term.z_denominator, term.w_denominator].append(
            (term.coefficient, term.q_power, term.z_power, term.w_power))
    ranges = {"q": range(2, bounds["q_degree"] + 3),
              "z": range(2, bounds["z_degree"] + 3),
              "w": range(2, bounds["w_degree"] + 3)}
    digest = hashlib.sha256()
    cells = 0
    for q in ranges["q"]:
        for z in ranges["z"]:
            for w in ranges["w"]:
                value = Fraction(0)
                for (z_denominator, w_denominator), group_terms in groups.items():
                    numerator = 0
                    for coefficient, q_power, z_power, w_power in group_terms:
                        numerator += coefficient * q**q_power * z**z_power * w**w_power
                    denominator = 1
                    for exponent in z_denominator:
                        denominator *= 1 - z * q**exponent
                    for exponent in w_denominator:
                        denominator *= 1 - w * q**exponent
                    value += Fraction(numerator, denominator)
                require(value == 0, ("nonzero direct rational value", q, z, w, value))
                digest.update(canonical_bytes({"q": q, "z": z, "w": w, "value": "0"}))
                cells += 1
    expected = math.prod(len(values) for values in ranges.values())
    require(cells == expected, (cells, expected))
    return {"exact_integer_grid_cells": cells, "all_cells_zero": True,
            "evaluation": "exact zero grid over original rational terms; endpoint arithmetic exact",
            "grid_ranges": {name: [values.start, values.stop - 1]
                            for name, values in ranges.items()},
            "grid_sha256": digest.hexdigest()}


def grid_certificate(delta: int) -> dict:
    raw = raw_generating_terms(delta)
    terms = compress_terms(raw)
    bounds = term_bounds(terms, delta)
    result = evaluate_exact_grid(terms, bounds)
    return {"delta": delta, "decompositions": 4 ** delta,
            "raw_signed_terms": len(raw), "compressed_signed_terms": len(terms),
            "compressed_terms_sha256": terms_digest(terms), **bounds, **result,
            "arbitrary_a_L_identity_proved_by_interpolation": True}


@lru_cache(maxsize=None)
def raw_source_base_terms(delta: int) -> tuple[RationalTerm, ...]:
    """Source base blocks are exactly the unified blocks with empty A_P."""
    terms = []
    for A_P, A_M, Z, r0 in decompositions(delta):
        if A_P:
            continue
        del r0
        constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
        del eta_P
        M = position_data(A_M, eta_M)
        terms.append(RationalTerm(1, constant + M["q_power"],
                                  w_power=M["power"],
                                  w_denominator=M["denominator"]))
    expected = math.comb(2 * delta + 1, delta)
    require(len(terms) == expected, (delta, len(terms), expected))
    return tuple(terms)


@lru_cache(maxsize=None)
def source_base_terms(delta: int) -> tuple[RationalTerm, ...]:
    return compress_terms(raw_source_base_terms(delta))


@lru_cache(maxsize=None)
def denominator_coefficients(denominator: tuple[int, ...], degree: int) -> collections.Counter:
    """Coefficient of y^degree in product_r(1-yq^r)^(-1)."""
    require(type(degree) is int and degree >= 0, (denominator, degree))
    dp = {0: collections.Counter({0: 1})}
    for exponent in denominator:
        new = {}
        for used, polynomial in dp.items():
            for amount in range(degree - used + 1):
                target = used + amount
                if target not in new:
                    new[target] = collections.Counter()
                for power, coefficient in polynomial.items():
                    new[target][power + exponent * amount] += coefficient
        dp = new
    return clean_counter(dp.get(degree, collections.Counter()))


@lru_cache(maxsize=None)
def base_polynomial(delta: int, m: int) -> dict:
    """Coefficient of w^(m-delta-1) in the compressed defect-delta source base."""
    require(type(delta) is int and delta >= 0 and type(m) is int and m >= delta + 1,
            (delta, m))
    degree = m - delta - 1
    answer = collections.Counter()
    for term in source_base_terms(delta):
        remaining = degree - term.w_power
        if remaining < 0:
            continue
        coefficients = denominator_coefficients(term.w_denominator, remaining)
        for power, coefficient in coefficients.items():
            answer[term.q_power + power] += coefficient * term.coefficient
    answer = clean_counter(answer)
    require(answer and min(answer) >= 0, (delta, m, sparse(answer)))
    require(sum(answer.values()) == source_orbit_count(delta, m),
            (delta, m, sum(answer.values()), source_orbit_count(delta, m)))
    return sparse(answer)


@lru_cache(maxsize=None)
def source_words(delta: int, m: int) -> tuple[str, ...]:
    require(type(delta) is int and delta >= 0 and type(m) is int and m >= delta + 1,
            (delta, m))
    answer = tuple(D for D in dyck_words(m) if components(D) >= m - delta)
    require(len(answer) == source_orbit_count(delta, m), (delta, m, len(answer)))
    return answer


@lru_cache(maxsize=None)
def raw_source_polynomial(delta: int, m: int) -> dict:
    C = math.comb(m, 2)
    answer = collections.Counter()
    for D in source_words(delta, m):
        add_term(answer, C - statistics(D)["U"])
    return dict(sorted(answer.items()))


def base_replay_orders(delta: int) -> tuple[int, ...]:
    if delta == 5:
        return DEFECT_FIVE_BASE_REPLAY_ORDERS
    if delta == 6:
        return BASE_REPLAY_ORDERS
    return tuple(range(delta + 1, 13))


def base_certificate(delta: int) -> dict:
    raw_terms = raw_source_base_terms(delta)
    terms = source_base_terms(delta)
    replay = []
    for m in base_replay_orders(delta):
        closed = base_polynomial(delta, m)
        raw = collections.Counter(raw_source_polynomial(delta, m))
        require(raw == collections.Counter(dict(closed)), (delta, m, raw, closed))
        row = {"m": m, "raw_source_words": len(source_words(delta, m)),
               "raw_source_polynomial": sparse(raw), "closed_base_polynomial": closed}
        row["raw_source_coefficients_match"] = raw == collections.Counter(dict(closed))
        replay.append(row)
    return {"delta": delta, "source_base_start": delta + 1,
            "raw_blocks": len(raw_terms), "compressed_terms": len(terms),
            "raw_blocks_sha256": terms_digest(raw_terms), "terms_sha256": terms_digest(terms),
            "raw_to_compressed_is_exact_coefficient_aggregation": True,
            "source_orbit_formula": "binom(m+delta-1,delta)-binom(m+delta-1,delta-2)",
            "K_m(q)": f"[w^(m-{delta + 1})] S_{delta}(q,w), m>={delta + 1}",
            "source_base_terms": [rational_term_json(term) for term in terms],
            "base_replay_orders": list(base_replay_orders(delta)), "base_replay": replay,
            "arbitrary_order_certificate": True,
            "boundary": f"source base at m={delta + 1}; actual T theorem starts later"}


def closed_slice(delta: int, m: int, a: int) -> dict:
    j = m - delta
    require(type(m) is int and m >= delta + 2 and type(a) is int and 1 <= a < j,
            (delta, m, a))
    base = math.comb(m, 2) + j
    answer = collections.Counter()
    for exponent, coefficient in base_polynomial(delta, m):
        add_term(answer, base + a - exponent, coefficient)
    return sparse(clean_counter(answer))


def actual_certificate(delta: int, m: int, a: int, detailed: bool = False) -> dict:
    """Finite real nested images cross-check the arbitrary-order certificate."""
    j = m - delta
    require(type(m) is int and m >= delta + 2 and type(a) is int and 1 <= a < j,
            (delta, m, a))
    C = math.comb(m, 2)
    base = C + j
    source = collections.Counter()
    actual = collections.Counter()
    cut = collections.Counter()
    records = []
    digest = hashlib.sha256()
    words = source_words(delta, m)
    for D in words:
        row = nested_certificate(D, j, a)
        ell = C - row["D_U"]
        predicted = residual_local(D, j, a)
        require(row["residual"] == predicted, (delta, m, a, D, row["residual"], predicted))
        h = ell + predicted
        target = base + a - ell
        require((row["target_exponent"], row["image_U"]) == (target, base + a - h),
                (delta, m, a, D, row, ell, h))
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
    closed = closed_slice(delta, m, a)
    require(source == actual == collections.Counter(dict(closed)),
            (delta, m, a, "real nested actual equality"))
    require(cut == collections.Counter(dict(base_polynomial(delta, m))),
            (delta, m, a, "cut defect histogram"))
    return {
        "m": m, "j": j, "a": a, "base": base, "component_defect": delta,
        "source_records": len(words), "detailed": detailed,
        "records": records, "records_sha256": digest.hexdigest(),
        "source_polynomial": sparse(source), "actual_polynomial": sparse(actual),
        "closed_polynomial": closed, "cut_defect_polynomial": sparse(cut),
        "signed_defect": [],
        "replay_role": "finite cross-check of an arbitrary-order theorem",
        "arbitrary_order_proof_depends_on_this_replay": False,
    }


def actual_shift_replay(delta: int, replay: list[dict], orders: tuple[int, ...]) -> list[dict]:
    groups = {(row["m"], row["a"]): row for row in replay}
    answer = []
    for m in orders:
        for a in range(1, m - delta - 1):
            left, right = groups[m, a], groups[m, a + 1]
            for kind in ("source", "actual", "closed"):
                first = collections.Counter(dict(left[kind + "_polynomial"]))
                second = collections.Counter(dict(right[kind + "_polynomial"]))
                require(shifted(first, 1) == second, (delta, m, a, kind, "actual a-shift"))
            require(left["cut_defect_polynomial"] == right["cut_defect_polynomial"],
                    (delta, m, a, "cut histogram"))
            answer.append({"m": m, "j": m - delta, "a": a, "next_a": a + 1,
                           "source_shift": True, "actual_shift": True,
                           "closed_shift": True, "cut_histogram_unchanged": True,
                           "finite_replay_of_proved_shift": True})
    return answer


def build_analysis() -> dict:
    normal_form = normal_form_replay()
    grids = []
    for delta in CERTIFICATE_DELTAS:
        grids.append(grid_certificate(delta))
    base_five = base_certificate(5)
    require(base_five["raw_blocks"] == 462 and base_five["compressed_terms"] == 249,
            base_five)
    base_six = base_certificate(6)
    require(base_six["raw_blocks"] == 1716 and base_six["compressed_terms"] == 628,
            base_six)
    replay = []
    for m in ACTUAL_ORDERS:
        for a in range(1, m - DELTA):
            replay.append(actual_certificate(DELTA, m, a, m in DETAILED_ORDERS))
    shifts = actual_shift_replay(DELTA, replay, ACTUAL_ORDERS)
    raw_records = sum(row["source_records"] for row in replay)
    detailed_records = sum(len(row["records"]) for row in replay)
    require((len(replay), raw_records, detailed_records, len(shifts)) ==
            (15, 90657, 15925, 10), (len(replay), raw_records, detailed_records, len(shifts)))
    summary = {
        "prefix_shift_normal_form_for_arbitrary_template_proved": True,
        "exact_identical_term_compression_preserves_rational_function": True,
        "source_actual_zero_certificate_through_component_defect": 6,
        "defect_five_raw_and_compressed_base_terms": [462, 249],
        "defect_six_raw_and_compressed_base_terms": [1716, 628],
        "defect_six_actual_orders": [8, 12],
        "actual_slices": len(replay), "actual_raw_records": raw_records,
        "actual_detailed_records": detailed_records, "actual_shift_cells": len(shifts),
        "general_component_defect_vanishing_proved": False,
        "defect_seven_or_higher_actual_closed_form_proved": False,
        "short_Gaussian_actual_polynomial_proved": False,
        "original_problem_solved": False,
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {"schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "depth two prefix shift normal form, exact compression, defect five compression and defect six arbitrary-order identity/translation",
        "normal_form": normal_form, "grid_certificates": grids,
        "defect_five_compressed_base_certificate": base_five,
        "defect_six_base_certificate": base_six,
        "actual_slice_replay": replay, "actual_shift_replay": shifts,
        "summary": summary,
        "exact_formula": {
            "prefix_shift": "s=r0+Omega(star,Z); H=r0*k+sum_i Omega(F_i,Z); q^Q z^k prod_d(1-zq^d)^(-1) maps to q^(Q+H) z^k prod_d(1-zq^(d+s))^(-1)",
            "defect_six_source_orbit_count": "N_6(m)=binom(m+5,6)-binom(m+5,4)=(m-5)(m+2)(m+3)(m+4)(m+5)(m+6)/720",
            "defect_five_compressed_base": "K_m^(5)(q)=[w^(m-6)] S_5(q,w), m>=6, with 249 compressed terms",
            "defect_six_closed_T_and_V": "T_(m,m-6,a)=V_(m,m-6,a)=x^(binom(m,2)+m-6+a) K_m^(6)(x^(-1)), m>=8, 1<=a<m-6",
            "defect_six_base": "K_m^(6)(q)=[w^(m-7)] S_6(q,w), m>=7, with 628 compressed terms",
            "defect_six_aggregated_translation": "V_(m,m-6,a+1)=x V_(m,m-6,a), m>=9, 1<=a<m-7",
            "actual_grid_deltas": "0,1,2,3,4,5,6",
        },
        "scope_boundary": [
            "The shift normal form and exact aggregation hold for arbitrary component defect.",
            "Arbitrary component-defect source-actual vanishing remains unproved; the grids stop at defect six.",
            "The observed quadratic maximum-degree pattern is not promoted to a theorem.",
            "No short Gaussian formula, general fixed (j,a) or fixed (j,a,S), global zero-defect identity, or natural area partner is proved.",
            "The shared target value, P_m=Q_m1+Q_m2, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, and original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 254)),
        "safety_and_honesty": [
            "Branch 01 and every round <=253 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only explicit nested records and exact arithmetic are used.",
        ]}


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
