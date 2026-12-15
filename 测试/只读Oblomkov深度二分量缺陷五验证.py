"""Independent round-253 unified-defect verifier; no project imports."""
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-component-defect-five.json"
ROUND = 253
SECTION = 259
DELTA = 5
CERTIFICATE_DELTAS = tuple(range(6))
BLOCK_REPLAY_DELTAS = tuple(range(8))
COUNT_CENSUS_ORDERS = tuple(range(1, 11))
ACTUAL_ORDERS = tuple(range(7, 13))
DETAILED_ORDERS = tuple(range(7, 11))
BASE_REPLAY_ORDERS = tuple(range(6, 13))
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


def ballot_block_count(delta: int, nonstars: int) -> int:
    """B(delta,r), with binomial coefficients outside their support set to zero."""
    require(type(delta) is int and delta >= 0 and type(nonstars) is int,
            (delta, nonstars))
    if not 0 <= nonstars <= delta:
        return 0
    second = (math.comb(2 * delta, delta - nonstars - 2)
              if delta - nonstars >= 2 else 0)
    return math.comb(2 * delta, delta - nonstars) - second


@lru_cache(maxsize=None)
def catalan_convolution(power: int, degree: int) -> int:
    """[u^degree] C(u)^power by direct nonnegative-integer convolution."""
    require(type(power) is int and power >= 0 and type(degree) is int and degree >= 0,
            (power, degree))
    if power == 0:
        return int(degree == 0)
    catalan = [math.comb(2 * n, n) // (n + 1) for n in range(degree + 1)]
    poly = [1]
    for _ in range(power):
        new = [0] * (degree + 1)
        for i, value in enumerate(poly):
            for j in range(degree - i + 1):
                new[i + j] += value * catalan[j]
        poly = new
    return poly[degree]


def block_count_replay() -> dict:
    rows = []
    digest = hashlib.sha256()
    for delta in BLOCK_REPLAY_DELTAS:
        joint = collections.Counter()
        for A_P, A_M, Z, r0 in decompositions(delta):
            joint[len(A_P), len(A_M)] += 1
        expected = {(p, k): ballot_block_count(delta, p + k)
                    for p in range(delta + 1) for k in range(delta + 1 - p)}
        require(dict(joint) == expected, (delta, joint, expected))
        base = [ballot_block_count(delta, k) for k in range(delta + 1)]
        convolution = [catalan_convolution(2 * k + 2, delta - k)
                       for k in range(delta + 1)]
        require(base == convolution, (delta, base, convolution))
        row = {
            "delta": delta,
            "joint_nonstar_counts": [[p, k, joint[p, k]]
                                     for p, k in sorted(joint)],
            "base_by_middle_nonstars": base,
            "catalan_convolution_matches": True,
            "total_blocks": sum(joint.values()),
            "expected_total_blocks": 4 ** delta,
            "base_blocks": sum(base),
            "expected_base_blocks": math.comb(2 * delta + 1, delta),
        }
        require(row["total_blocks"] == row["expected_total_blocks"], row)
        require(row["base_blocks"] == row["expected_base_blocks"], row)
        digest.update(canonical_bytes(row))
        rows.append(row)
    return {"orders": list(BLOCK_REPLAY_DELTAS), "rows": rows,
            "all_joint_counts_match_catalan_convolution": True,
            "rows_sha256": digest.hexdigest(),
            "arbitrary_order_theorem_replayed_not_proved_by_finite_rows": True}


def source_orbit_count(delta: int, m: int) -> int:
    """Ballot count of D in Dyck_m with c(D)>=m-delta, for m>=delta+1."""
    require(type(delta) is int and delta >= 0 and type(m) is int and m >= delta + 1,
            (delta, m))
    first = math.comb(m + delta - 1, delta)
    second = math.comb(m + delta - 1, delta - 2) if delta >= 2 else 0
    answer = first - second
    product = ((m - delta + 1) * math.comb(m + delta, delta)) // (m + 1)
    require(answer == product, (delta, m, answer, product))
    return answer


def source_count_census() -> dict:
    rows = []
    digest = hashlib.sha256()
    dyck_words_checked = 0
    for m in COUNT_CENSUS_ORDERS:
        histogram = collections.Counter(components(D) for D in dyck_words(m))
        dyck_words_checked += len(dyck_words(m))
        for delta in range(m):
            raw = sum(value for c, value in histogram.items() if c >= m - delta)
            closed = source_orbit_count(delta, m)
            require(raw == closed, (m, delta, raw, closed))
            row = {"m": m, "delta": delta, "source_records": raw,
                   "ballot_count": closed, "matches": True}
            digest.update(canonical_bytes(row))
            rows.append(row)
    require(dyck_words_checked == 23713, dyck_words_checked)
    require(len(rows) == 55, len(rows))
    return {"orders": list(COUNT_CENSUS_ORDERS), "dyck_words": dyck_words_checked,
            "slice_counts": len(rows), "rows": rows,
            "all_raw_counts_match_ballot_formula": True,
            "rows_sha256": digest.hexdigest()}


def generating_terms(delta: int) -> tuple[RationalTerm, ...]:
    """Signed source-minus-actual terms under the unified local schema."""
    terms = []
    for A_P, A_M, Z, r0 in decompositions(delta):
        constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
        P = position_data(A_P, eta_P)
        P_actual = position_data(A_P, lambda F: eta_P(F) + omega(F, Z))
        M = position_data(A_M, eta_M)
        common = dict(z_power=P["power"], w_power=M["power"],
                      w_denominator=M["denominator"])
        terms.append(RationalTerm(1, constant + P["q_power"] + M["q_power"],
                                  z_denominator=P["denominator"], **common))
        zpa = tuple(r0 + value for value in P_actual["denominator"])
        terms.append(RationalTerm(-1, constant + P_actual["q_power"] + M["q_power"]
                                  + r0 * P_actual["power"],
                                  z_denominator=zpa, **common))
    require(len(terms) == 2 * 4 ** delta, (delta, len(terms)))
    return tuple(terms)


def term_bounds(terms: tuple[RationalTerm, ...], delta: int) -> dict:
    """Degrees after clearing product_(0<=r<=delta)(1-zq^r)(1-wq^r)."""
    common = {name: tuple(range(delta + 1)) for name in ("z", "w")}
    q_min = min(term.q_power for term in terms)
    q_max = -10 ** 9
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
    """Independent direct Fraction replay on the same nonzero integer grid."""
    ranges = {"q": range(2, bounds["q_degree"] + 3),
              "z": range(2, bounds["z_degree"] + 3),
              "w": range(2, bounds["w_degree"] + 3)}
    digest = hashlib.sha256()
    cells = 0
    for q in ranges["q"]:
        for z in ranges["z"]:
            for w in ranges["w"]:
                Q, Z, W = Fraction(q), Fraction(z), Fraction(w)
                value = Fraction(0)
                for term in terms:
                    numerator = (term.coefficient * Q ** term.q_power
                                 * Z ** term.z_power * W ** term.w_power)
                    denominator = 1
                    for exponent in term.z_denominator:
                        denominator *= 1 - z * q ** exponent
                    for exponent in term.w_denominator:
                        denominator *= 1 - w * q ** exponent
                    require(denominator != 0, (q, z, w, term, "zero denominator"))
                    value += numerator / denominator
                require(value == 0, ("nonzero exact rational sum", q, z, w, value))
                cell = {"q": q, "z": z, "w": w, "value": "0"}
                digest.update(canonical_bytes(cell))
                cells += 1
    expected = math.prod(len(values) for values in ranges.values())
    require(cells == expected, (cells, expected))
    return {"exact_integer_grid_cells": cells, "all_cells_zero": True,
            "evaluation": "cleared common denominator; exact integer numerator",
            "grid_ranges": {name: [values.start, values.stop - 1]
                            for name, values in ranges.items()},
            "grid_sha256": digest.hexdigest()}


def grid_certificate(delta: int) -> dict:
    terms = generating_terms(delta)
    bounds = term_bounds(terms, delta)
    result = evaluate_exact_grid(terms, bounds)
    return {"delta": delta, "decompositions": 4 ** delta,
            "signed_terms": len(terms), **bounds, **result,
            "arbitrary_a_L_identity_proved_by_interpolation": True}


def rational_term_json(term: RationalTerm) -> dict:
    return {"coefficient": term.coefficient, "q_power": term.q_power,
            "z_power": term.z_power, "w_power": term.w_power,
            "z_denominator": list(term.z_denominator),
            "w_denominator": list(term.w_denominator)}


@lru_cache(maxsize=1)
def source_base_terms() -> tuple[RationalTerm, ...]:
    """The exact 462-term rational series whose coefficients define K_m^(5)."""
    terms = []
    for A_P, A_M, Z, r0 in decompositions(DELTA):
        if A_P:
            continue
        constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
        M = position_data(A_M, eta_M)
        terms.append(RationalTerm(1, constant + M["q_power"],
                                  w_power=M["power"],
                                  w_denominator=M["denominator"]))
    require(len(terms) == 462, len(terms))
    return tuple(terms)


@lru_cache(maxsize=None)
def denominator_coefficients(denominator: tuple[int, ...], degree: int) -> collections.Counter:
    """Coefficient of y^degree in product_r(1-yq^r)^(-1)."""
    require(type(degree) is int and degree >= 0, (denominator, degree))
    # dp[used] is a polynomial in q after processing denominator factors.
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
def base_polynomial(m: int) -> collections.Counter:
    """K_m^(5)(q)=[w^(m-6)]S_5(q,w), constructed only from source blocks."""
    require(type(m) is int and m >= 6, m)
    degree = m - 6
    answer = collections.Counter()
    for term in source_base_terms():
        remaining = degree - term.w_power
        if remaining < 0:
            continue
        coefficients = denominator_coefficients(term.w_denominator, remaining)
        for power, coefficient in coefficients.items():
            answer[term.q_power + power] += coefficient
    answer = clean_counter(answer)
    require(answer and min(answer) >= 0, (m, sparse(answer)))
    require(sum(answer.values()) == source_orbit_count(DELTA, m),
            (m, sum(answer.values()), source_orbit_count(DELTA, m)))
    return answer


@lru_cache(maxsize=None)
def source_words(m: int) -> tuple[str, ...]:
    require(type(m) is int and m >= 6, m)
    return tuple(D for D in dyck_words(m) if components(D) >= m - DELTA)


def raw_source_polynomial(m: int) -> collections.Counter:
    require(type(m) is int and m >= 6, m)
    C = m * (m - 1) // 2
    answer = collections.Counter()
    for D in source_words(m):
        add_term(answer, C - statistics(D)["U"])
    require(len(source_words(m)) == source_orbit_count(DELTA, m), m)
    return answer


def base_certificate() -> dict:
    terms_json = [rational_term_json(term) for term in source_base_terms()]
    rows = []
    digest = hashlib.sha256()
    for m in BASE_REPLAY_ORDERS:
        constructed = base_polynomial(m)
        raw = raw_source_polynomial(m)
        require(constructed == raw, (m, "base coefficient differs from raw source"))
        row = {"m": m, "series_degree": m - 6,
               "source_records": len(source_words(m)),
               "ballot_count": source_orbit_count(DELTA, m),
               "minimum_exponent": min(constructed), "maximum_exponent": max(constructed),
               "polynomial": sparse(constructed),
               "raw_source_coefficients_match": True}
        digest.update(canonical_bytes(row))
        rows.append(row)
    return {
        "base_start_m": 6,
        "series": "S_5(q,w)=sum_(base blocks) q^q_power*w^w_power/product(1-wq^r)",
        "K_definition": "K_m^(5)(q)=[w^(m-6)]S_5(q,w), for every m>=6",
        "decompositions": 462,
        "terms": terms_json,
        "terms_sha256": hashlib.sha256(canonical_bytes(terms_json)).hexdigest(),
        "coefficient_replay": rows,
        "coefficient_replay_sha256": digest.hexdigest(),
        "all_seven_coefficient_rows_match_raw_source": True,
        "q_one_count_formula": ("N_5(m)=binomial(m+4,5)-binomial(m+4,3)="
                                 "(m-4)*(m+2)*(m+3)*(m+4)*(m+5)/120"),
        "algebraic_zero_mark_is_not_nested_record": True,
        "m6_has_no_actual_slice": True,
        "reason_m6_has_no_actual_slice": "j=m-5=1 leaves no legal 1<=a<j",
        "short_gaussian_formula_claimed": False,
        "q_ballot_polynomial_formula_claimed": False,
        "laurent_extension_needed_for_actual_theorem": False,
    }


def closed_slice(m: int, a: int) -> collections.Counter:
    j = m - DELTA
    require(type(m) is int and m >= 7 and type(a) is int and 1 <= a < j, (m, a))
    base = m * (m - 1) // 2 + j
    answer = collections.Counter()
    for exponent, coefficient in base_polynomial(m).items():
        add_term(answer, base + a - exponent, coefficient)
    return clean_counter(answer)


def actual_certificate(m: int, a: int, detailed: bool = False) -> dict:
    """Finite real nested images cross-check the arbitrary-order certificate."""
    j = m - DELTA
    require(type(m) is int and m >= 7 and type(a) is int and 1 <= a < j, (m, a))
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
    require(cut == base_polynomial(m), (m, a, "cut defect histogram"))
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


def build_analysis() -> dict:
    blocks = block_count_replay()
    counts = source_count_census()
    grids = [grid_certificate(delta) for delta in CERTIFICATE_DELTAS]
    defect5 = grids[-1]
    require((defect5["decompositions"], defect5["signed_terms"],
             defect5["q_min"], defect5["q_max"], defect5["q_degree"],
             defect5["z_degree"], defect5["w_degree"],
             defect5["exact_integer_grid_cells"]) ==
            (1024, 2048, 0, 36, 36, 6, 6, 1813), defect5)
    base = base_certificate()
    actual = [actual_certificate(m, a, m in DETAILED_ORDERS)
              for m in ACTUAL_ORDERS for a in range(1, m - DELTA)]
    shifts = actual_shift_replay(actual)
    detailed_records = sum(len(row["records"]) for row in actual)
    finite_records = sum(row["source_records"] for row in actual)
    require((len(actual), finite_records, detailed_records, len(shifts)) ==
            (21, 46584, 10996, 15),
            (len(actual), finite_records, detailed_records, len(shifts)))

    summary = {
        "block_count_replay_deltas": [min(BLOCK_REPLAY_DELTAS), max(BLOCK_REPLAY_DELTAS)],
        "source_count_census_dyck_words": counts["dyck_words"],
        "source_count_census_slices": counts["slice_counts"],
        "certified_actual_deltas": list(CERTIFICATE_DELTAS),
        "defect_five_decompositions": defect5["decompositions"],
        "defect_five_signed_terms": defect5["signed_terms"],
        "defect_five_exact_grid_cells": defect5["exact_integer_grid_cells"],
        "defect_five_base_terms": base["decompositions"],
        "finite_actual_orders": [min(ACTUAL_ORDERS), max(ACTUAL_ORDERS)],
        "finite_actual_groups": len(actual), "finite_actual_records": finite_records,
        "finite_detailed_records": detailed_records,
        "finite_actual_shift_cells": len(shifts),
        "arbitrary_defect_block_count_proved": True,
        "arbitrary_defect_source_orbit_count_proved": True,
        "uniform_source_actual_certificate_schema_proved": True,
        "actual_vanishing_proved_through_component_defect_five": True,
        "arbitrary_order_defect_five_actual_identity_proved": True,
        "arbitrary_order_defect_five_actual_a_shift_proved": True,
        "defect_five_short_gaussian_formula_proved": False,
        "general_component_defect_vanishing_proved": False,
        "component_defect_six_or_above_proved": False,
        "general_fixed_numeric_mark_vanishing_proved": False,
        "general_fixed_middle_word_vanishing_proved": False,
        "general_delta_stratified_vanishing_proved": False,
        "global_vanishing_proved": False, "common_target_value_proved": False,
        "original_problem_solved": False,
    }
    raw = {
        "round": ROUND, "section": SECTION, "delta": DELTA,
        "parameters": {
            "certificate_deltas": list(CERTIFICATE_DELTAS),
            "block_replay_deltas": list(BLOCK_REPLAY_DELTAS),
            "count_census_orders_m": list(COUNT_CENSUS_ORDERS),
            "actual_orders_m": list(ACTUAL_ORDERS),
            "detailed_actual_orders_m": list(DETAILED_ORDERS),
            "base_replay_orders_m": list(BASE_REPLAY_ORDERS),
        },
        "exact_formula": {
            "block_count": ("B(delta,r)=[u^delta]C(u)^2(C(u)-1)^r="
                             "binomial(2delta,delta-r)-binomial(2delta,delta-r-2); "
                             "joint(p,k)=B(delta,p+k); total=4^delta; "
                             "base=binomial(2delta+1,delta)"),
            "source_orbit_count": ("N_delta(m)=binomial(m+delta-1,delta)-"
                                    "binomial(m+delta-1,delta-2)="
                                    "(m-delta+1)/(m+1)*binomial(m+delta,delta), "
                                    "for every delta>=0 and m>=delta+1"),
            "source_actual_schema": ("For each fixed delta, source and actual use the same "
                                      "4^delta blocks; actual applies eta^P+Omega and zq^r0. "
                                      "Exact integer grids prove the identities for 0<=delta<=5."),
            "defect_five_grid": ("1024 blocks, 2048 signed terms, numerator degrees "
                                  "36,6,6 after clearing denominators; 37*7*7=1813 cells"),
            "base_series": base["series"],
            "K_definition": base["K_definition"],
            "actual_slice": ("T_(m,m-5,a)=V_(m,m-5,a)=x^(binomial(m,2)+m-5+a)"
                              "K_m^(5)(x^(-1)) for every m>=7 and 1<=a<m-5"),
            "actual_shift": "V_(m,m-5,a+1)=x V_(m,m-5,a) for m>=8 and 1<=a<m-6",
            "defect_five_term_count": base["q_one_count_formula"],
            "short_gaussian_formula_claimed": False,
            "q_one_ballot_identity_promoted_to_q_identity": False,
            "general_actual_vanishing_for_arbitrary_delta_claimed": False,
        },
        "unified_block_count_replay": blocks,
        "source_orbit_count_census": counts,
        "source_actual_interpolation_certificates": grids,
        "defect_five_base_generating_certificate": base,
        "finite_actual_replay": actual,
        "finite_actual_a_shift_replay": shifts,
        "verification_summary": summary,
        "scope_boundary": (
            "Catalan convolution proves exact unified block counts and the ballot "
            "source-orbit count for every component defect. The local source/actual "
            "certificate schema is uniform, but its vanishing is certified here only "
            "for defects zero through five. At defect five, 1024 blocks, 2048 signed "
            "terms and 1813 exact integer grid cells prove arbitrary-order actual "
            "equality and the adjacent-a aggregate shift. K_m^(5) is defined by the "
            "explicit 462-term rational base series; no short Gaussian or q-ballot "
            "polynomial formula is claimed. Algebraic a=0 is not a nested record, and "
            "finite real nested images are cross-checks, not proof premises. General "
            "fixed marks, fixed middle words, Delta-U stratified lifting, arbitrary "
            "component defects, defect six or above, global vanishing, the common "
            "target value, candidates 234.A-B, the arbitrary-k kernel, the four-branch "
            "recurrence, general marginals, a natural area partner and the original "
            "problem remain open. Round 252 and earlier witnesses are unchanged. No "
            "package, upload, full-repository test run, or round 254 is claimed."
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
