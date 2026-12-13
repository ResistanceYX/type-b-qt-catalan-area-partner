"""Independent standard-library verifier for round 233; no project imports.

The arbitrary-order certificate uses only exact integer Laurent-polynomial
arithmetic.  With y=x^d, every position sum is a geometric rational function;
the two marked configuration formulas and the previously proved next layer
have exactly zero numerator difference for d>=5.  Orders d<=4 are checked
directly from the Raney classification.  No saved target or solver is used.
"""
from __future__ import annotations

import argparse
import collections
from fractions import Fraction
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import sys


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sparse(counter: collections.Counter) -> list[list[int]]:
    return [[key, counter[key]] for key in sorted(counter)]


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
def minimum_cuts(word: str) -> tuple[int, ...]:
    h = heights(word)
    lowest = min(h)
    return tuple(index for index, value in enumerate(h) if value == lowest)


@lru_cache(maxsize=None)
def zero_cuts(word: str) -> tuple[int, ...]:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple[str, ...]:
    require(depth(word) == 0, word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


@lru_cache(maxsize=None)
def raney_decomposition(word: str) -> tuple[str, ...]:
    h = heights(word)
    d = -min(h)
    if d == 0:
        return (word,)
    cuts = [h.index(-k) - 1 for k in range(1, d + 1)]
    for k in range(d, 0, -1):
        cuts.append(max(i for i, bit in enumerate(word)
                        if bit == "1" and h[i] == -k and h[i + 1] == -k + 1))
    cuts.sort()
    factors = []
    previous = 0
    for cut in cuts:
        factors.append(word[previous:cut])
        previous = cut + 1
    factors.append(word[previous:])
    require(len(factors) == 2 * d + 1, (word, d, cuts, factors))
    require(all(depth(factor) == 0 for factor in factors), (word, factors))
    return tuple(factors)


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple[str, ...]:
    return tuple(word for word in words(n) if depth(word) == 0)


def raney_rebuild(factors) -> str:
    factors = tuple(factors)
    require(len(factors) % 2 == 1, factors)
    d = (len(factors) - 1) // 2
    require(all(depth(factor) == 0 for factor in factors), factors)
    if d == 0:
        return factors[0]
    answer = ""
    for i in range(d):
        answer += factors[i] + "0"
    answer += factors[d]
    for i in range(d):
        answer += "1" + factors[d + i + 1]
    return answer


@lru_cache(maxsize=None)
def return_decomposition_certificate(word: str) -> dict:
    d = depth(word)
    require(d >= 1, word)
    h = heights(word)
    tau = h.index(-d)
    s = h.index(1 - d)
    factor = word[s:tau - 1]
    require(depth(factor) == 0, (word, factor))
    zeros = zero_cuts(factor)
    M = sum(value == 1 - d for value in b_values(word))
    return {"M": M, "components": len(zeros) - 1, "D": factor}


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-codepth-three-raney.json"
ROUND = 233
SECTION = 239
EXPLICIT_ORDERS = tuple(range(3, 18))
EXHAUSTIVE_ORDERS = tuple(range(3, 10))
OPERATOR_DEPTHS = tuple(range(0, 7))
DYCK_MARKER_ORDERS = tuple(range(0, 9))


def closed_next_layer(m: int) -> collections.Counter:
    """Independent co-depth-two formula from round 231."""
    d = m - 2
    answer = collections.Counter()
    add(answer, d * d)
    add(answer, d * d + 2 * d + 1, d + 1)
    for r in range(1, d + 1):
        add(answer, d * d + 2 * r - 1, r + 1)
        add(answer, d * d + 2 * r, r + 1)
    for s in range(1, d + 1):
        add(answer, d * d + 2 * d + 2 * s, d + 1 - s)
        add(answer, d * d + 2 * d + 2 * s + 1, d + 1 - s)
    return +answer


def add(target: collections.Counter, exponent: int, coefficient: int = 1) -> None:
    target[exponent] += coefficient


def dyck_coordinates(word: str) -> tuple[int, ...]:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    answer = []
    zeros = 0
    for bit in word:
        if bit == "0":
            zeros += 1
        else:
            answer.append(len(answer) + 1 - zeros)
    return tuple(answer)


def coordinate_shift(d: int, i: int) -> int:
    require(type(d) is int and d >= 0 and 0 <= i <= 2 * d, (d, i))
    return -i if i <= d else i - 2 * d


def inserted_coordinates(d: int, i: int, block: str) -> tuple[int, ...]:
    shift = coordinate_shift(d, i)
    return tuple(shift + value for value in dyck_coordinates(block))


def single_increment(d: int, i: int, block: str) -> int:
    """Exact U increment from one Dyck block inserted in the empty skeleton."""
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


def configuration_increment(d: int, factors) -> int:
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    for factor in factors:
        dyck_coordinates(factor)
    answer = sum(single_increment(d, i, factor) for i, factor in enumerate(factors))
    answer += sum(pair_cross(d, i, factors[i], j, factors[j])
                  for i in range(len(factors)) for j in range(i + 1, len(factors)))
    return answer


def configuration_U(d: int, factors) -> int:
    return d * d + configuration_increment(d, factors)


def configuration_markers(d: int, factors) -> dict:
    factors = tuple(factors)
    require(len(factors) == 2 * d + 1, (d, factors))
    central = factors[d]
    returned = factors[d - 1] if d >= 1 else None
    return {
        "alpha": len(dyck_components(central)) + 1,
        "M": 1 + dyck_coordinates(central).count(1) if d >= 1 else None,
        "c": len(dyck_components(returned)) if d >= 1 else None,
        "D": returned,
    }


def factor_configurations(d: int, total: int):
    """Generate all Raney configurations with prescribed total Dyck semilength."""
    require(type(d) is int and d >= 0 and type(total) is int and total >= 0, (d, total))
    factors = [""] * (2 * d + 1)

    def visit(position: int, remaining: int):
        if position == len(factors):
            if remaining == 0:
                yield tuple(factors)
            return
        for size in range(remaining + 1):
            for block in dyck_words(size):
                factors[position] = block
                yield from visit(position + 1, remaining - size)
        factors[position] = ""

    yield from visit(0, total)


# Exact rational functions in x, y=x^d and formal coefficients in d.  A
# numerator key (a,b,h) denotes x^a y^b d^h.  A denominator key B denotes
# 1-x^B.  No floating point, external symbolic package, or solver is used.
def _clean_numerator(terms) -> dict:
    answer = {}
    for key, value in terms.items():
        require(type(key) is tuple and len(key) == 3, key)
        require(all(type(entry) is int for entry in key), key)
        require(key[2] >= 0 and type(value) is int, (key, value))
        if value:
            answer[key] = answer.get(key, 0) + value
    return {key: value for key, value in answer.items() if value}


def _times_denominator(terms, denominator) -> dict:
    answer = dict(terms)
    for B, multiplicity in denominator.items():
        for _ in range(multiplicity):
            product = {}
            for (a, b, h), value in answer.items():
                product[(a, b, h)] = product.get((a, b, h), 0) + value
                product[(a + B, b, h)] = product.get((a + B, b, h), 0) - value
            answer = _clean_numerator(product)
    return answer


def _clean_counter(poly: collections.Counter) -> collections.Counter:
    # Unary +Counter would discard negative coefficients and is invalid here.
    return collections.Counter({key: value for key, value in poly.items() if value})


def _divide_laurent_factor(poly: collections.Counter, B: int) -> collections.Counter:
    """Divide exactly by 1-x^B, ascending from the least Laurent exponent."""
    require(type(B) is int and B > 0, B)
    if not poly:
        return collections.Counter()
    lo, hi = min(poly), max(poly)
    quotient = collections.Counter()
    for exponent in range(lo, hi + 1):
        value = poly.get(exponent, 0) + quotient.get(exponent - B, 0)
        if value:
            quotient[exponent] = value
    for exponent in range(lo, hi + B + 1):
        remainder = (poly.get(exponent, 0) - quotient.get(exponent, 0)
                     + quotient.get(exponent - B, 0))
        require(remainder == 0, ("nonexact Laurent division", B, exponent, remainder))
    return _clean_counter(quotient)


class Rat:
    __slots__ = ("num", "den")

    def __init__(self, num=None, den=None):
        self.num = _clean_numerator({} if num is None else num)
        self.den = {}
        for B, multiplicity in ({} if den is None else den).items():
            require(type(B) is int and B > 0 and type(multiplicity) is int
                    and multiplicity >= 0, (B, multiplicity))
            if multiplicity:
                self.den[B] = self.den.get(B, 0) + multiplicity
        if not self.num:
            self.den = {}

    @staticmethod
    def coerce(value):
        return value if isinstance(value, Rat) else integer_rat(value)

    def __add__(self, other):
        other = Rat.coerce(other)
        if not self.num:
            return other
        if not other.num:
            return self
        denominator = {B: max(self.den.get(B, 0), other.den.get(B, 0))
                       for B in set(self.den) | set(other.den)}
        left_missing = {B: denominator.get(B, 0) - self.den.get(B, 0)
                        for B in denominator}
        right_missing = {B: denominator.get(B, 0) - other.den.get(B, 0)
                         for B in denominator}
        left = _times_denominator(self.num, left_missing)
        right = _times_denominator(other.num, right_missing)
        terms = dict(left)
        for key, value in right.items():
            terms[key] = terms.get(key, 0) + value
        return Rat(terms, denominator)

    __radd__ = __add__

    def __neg__(self):
        return Rat({key: -value for key, value in self.num.items()}, self.den)

    def __sub__(self, other):
        return self + (-Rat.coerce(other))

    def __rsub__(self, other):
        return Rat.coerce(other) - self

    def __mul__(self, other):
        other = Rat.coerce(other)
        if not self.num or not other.num:
            return ZERO
        terms = {}
        for left, value in self.num.items():
            for right, other_value in other.num.items():
                key = tuple(left[k] + right[k] for k in range(3))
                terms[key] = terms.get(key, 0) + value * other_value
        denominator = {B: self.den.get(B, 0) + other.den.get(B, 0)
                       for B in set(self.den) | set(other.den)}
        return Rat(terms, denominator)

    __rmul__ = __mul__

    def __pow__(self, exponent: int):
        require(type(exponent) is int, exponent)
        if exponent < 0:
            require(not self.den and len(self.num) == 1, "only monomial inversion")
            (a, b, h), value = next(iter(self.num.items()))
            require(h == 0 and value in (-1, 1), (a, b, h, value))
            inverse = Rat({(-a, -b, 0): value})
            return inverse ** (-exponent)
        answer = ONE
        factor = self
        while exponent:
            if exponent & 1:
                answer = answer * factor
            exponent >>= 1
            if exponent:
                factor = factor * factor
        return answer

    def scale(self, factor: int):
        """Substitute (x,y)->(x^factor,y^factor)."""
        require(type(factor) is int and factor >= 1, factor)
        return Rat({(factor * a, factor * b, h): value
                    for (a, b, h), value in self.num.items()},
                   {factor * B: multiplicity for B, multiplicity in self.den.items()})

    def evaluate(self, d: int) -> collections.Counter:
        """Set y=x^d and formal d to an integer; divide exactly in Z[x,x^-1]."""
        require(type(d) is int and d >= 0, d)
        poly = collections.Counter()
        for (a, b, h), value in self.num.items():
            poly[a + b * d] += value * d**h
        poly = _clean_counter(poly)
        for B, multiplicity in sorted(self.den.items()):
            for _ in range(multiplicity):
                poly = _divide_laurent_factor(poly, B)
        return _clean_counter(poly)

    def signature(self) -> dict:
        return {
            "numerator_xa_yb_dh_coefficient": [
                [a, b, h, self.num[(a, b, h)]] for a, b, h in sorted(self.num)
            ],
            "denominator_1_minus_xB_multiplicity": [
                [B, self.den[B]] for B in sorted(self.den)
            ],
        }


def integer_rat(value: int) -> Rat:
    require(type(value) is int, value)
    return Rat({(0, 0, 0): value}) if value else Rat()


def monomial(x_exponent=0, y_exponent=0, d_exponent=0, coefficient=1) -> Rat:
    return Rat({(x_exponent, y_exponent, d_exponent): coefficient})


ZERO = integer_rat(0)
ONE = integer_rat(1)
X = monomial(1)
Y = monomial(y_exponent=1)
FORMAL_D = monomial(d_exponent=1)


def G(A: int, B: int, C: int, L: int, U: int) -> Rat:
    """sum_(t=L)^(d+U) x^(A*d+B*t+C), with y=x^d and B>0."""
    require(all(type(value) is int for value in (A, B, C, L, U)) and B > 0,
            (A, B, C, L, U))
    return Rat({
        (C + B * L, A, 0): 1,
        (C + B * (U + 1), A + B, 0): -1,
    }, {B: 1})


def V(A: int, B: int, C: int, k: int) -> Rat:
    """x^(A*d+B*(d+k)+C)."""
    return monomial(B * k + C, A + B)


def interval(c: int) -> Rat:
    """The quantum integer [c]_x=1+...+x^(c-1)."""
    require(type(c) is int and c >= 0, c)
    return sum((monomial(j) for j in range(c)), ZERO)


zC = Y**2
zP = G(0, 2, 1, 0, -1)
zR = G(0, 2, 0, 0, -1)
A = zP + zC + zR
A2 = A.scale(2)
A3 = A.scale(3)


def zp(k: int) -> Rat:
    return V(0, 2, 1, k)


def zr(k: int) -> Rat:
    return V(0, 2, 0, k)


SEMILENGTH_TWO = ("1100", "1010")
SEMILENGTH_THREE = ("111000", "110100", "110010", "101100", "101010")
COMPONENTS = {
    "1100": 1, "1010": 2, "111000": 1, "110100": 1,
    "110010": 2, "101100": 2, "101010": 3,
}


@lru_cache(maxsize=None)
def single_sum(D: str) -> Rat:
    if D == "1100":
        return X + G(0, 4, 0, 1, -1) + Y**4 * X**-1 + ONE + G(0, 4, -1, 1, -1)
    if D == "1010":
        return G(0, 4, 3, 0, -1) + Y**4 * X + G(0, 4, 1, 0, -1)
    if D == "111000":
        return (X + X**4 + G(0, 6, -3, 2, -1) + Y**6 * X**-4
                + ONE + X**3 + G(0, 6, -4, 2, -1))
    if D == "110100":
        return X**2 + G(0, 6, 0, 1, -1) + Y**6 * X**-1 + X + G(0, 6, -1, 1, -1)
    if D == "110010":
        return X**4 + G(0, 6, 3, 1, -1) + Y**6 * X + X**2 + G(0, 6, 1, 1, -1)
    if D == "101100":
        return X**3 + G(0, 6, 2, 1, -1) + Y**6 + X + G(0, 6, 0, 1, -1)
    if D == "101010":
        return G(0, 6, 6, 0, -1) + Y**6 * X**3 + G(0, 6, 3, 0, -1)
    raise ValueError(D)


def uC(D: str) -> Rat:
    exponent = {
        "1100": -1, "1010": 1, "111000": -4, "110100": -1,
        "110010": 1, "101100": 0, "101010": 3,
    }[D]
    power = 4 if len(D) == 4 else 6
    return Y**power * X**exponent


def uP(D: str, k: int) -> Rat:
    C = {"1100": 0, "1010": 3, "111000": -3, "110100": 0,
         "110010": 3, "101100": 2, "101010": 6}[D]
    return V(0, len(D), C, k)


def uR(D: str, k: int) -> Rat:
    C = {"1100": -1, "1010": 1, "111000": -4, "110100": -1,
         "110010": 1, "101100": 0, "101010": 3}[D]
    return V(0, len(D), C, k)


H = G(0, 4, 4, 0, -2) + G(0, 4, 3, 0, -2) + Y**4 * X**-1 + G(0, 4, 1, 0, -1)
K3 = (G(0, 6, 5, 0, -2) + G(0, 6, 7, 0, -2)
      + Y**6 * X**-2 + Y**6 * X**-1
      + G(0, 6, 2, 0, -1) + G(0, 6, 1, 0, -1)
      + G(0, 6, 4, 0, -2) + G(0, 6, 5, 0, -2))
S2 = (G(0, 6, 0, 1, -1) + X**4 + X**6 + X**3
      + G(0, 6, 0, 1, -2) + G(0, 6, 2, 1, -2) + 2 * G(0, 6, 3, 1, -2)
      + G(0, 6, 4, 1, -2) + G(0, 6, 6, 1, -2)
      + Y**6 * X**-6 + Y**6 * X**-4 + Y**6 * X**-3)
S3 = G(0, 6, 0, 1, -1)
# Divide the elementary-symmetric numerator by six using integer coefficients.
_e3_raw = A**3 - 3 * A * A2 + 2 * A3
require(all(value % 6 == 0 for value in _e3_raw.num.values()), "e3 integrality")
e3 = Rat({key: value // 6 for key, value in _e3_raw.num.items()}, _e3_raw.den)
S1 = A * H - K3
triple10 = e3 + (X - 1) * S1 + (X - 1)**2 * S2 + (X - 1)**3 * S3


def weight_params(D: str, typ: str, region):
    """Parameters (A,B,C) for x^(A*d+B*t+C), split at labels 0,1."""
    if typ == "P":
        if region == 0:
            return (0, 0, {"1100": 1, "1010": 3, "111000": 1,
                           "110100": 2, "110010": 4, "101100": 3, "101010": 6}[D])
        if region == 1:
            return (0, 0, {"1100": 4, "1010": 7, "111000": 4,
                           "110100": 6, "110010": 9, "101100": 8, "101010": 12}[D])
        return {"1100": (0, 4, 0), "1010": (0, 4, 3),
                "111000": (0, 6, -3), "110100": (0, 6, 0),
                "110010": (0, 6, 3), "101100": (0, 6, 2),
                "101010": (0, 6, 6)}[D]
    require(typ == "R", typ)
    if region == 0:
        return (0, 0, {"1100": 0, "1010": 1, "111000": 0,
                       "110100": 1, "110010": 2, "101100": 1, "101010": 3}[D])
    if region == 1:
        return (0, 0, {"1100": 3, "1010": 5, "111000": 3,
                       "110100": 5, "110010": 7, "101100": 6, "101010": 9}[D])
    return {"1100": (0, 4, -1), "1010": (0, 4, 1),
            "111000": (0, 6, -4), "110100": (0, 6, -1),
            "110010": (0, 6, 1), "101100": (0, 6, 0),
            "101010": (0, 6, 3)}[D]


def parameter_monomial(params, k: int) -> Rat:
    A0, B, C = params
    return Y**A0 * X**(B * k + C)


def relation_sum(D: str, typ: str, U: int, offset_and_params) -> Rat:
    """Sum a relation over labels 0,1 and generic labels 2..d+U."""
    out = ZERO
    for region in (0, 1, "g"):
        terms = offset_and_params(region)
        if region == 0:
            for A0, B, C in terms:
                out += Y**A0 * X**C
        elif region == 1:
            for A0, B, C in terms:
                out += Y**A0 * X**(B + C)
        else:
            for A0, B, C in terms:
                out += G(A0, B, C, 2, U)
    return out


@lru_cache(maxsize=None)
def Rg(D: str) -> Rat:
    out = ZERO

    def pp(region):
        A0, B, C = weight_params(D, "P", region)
        return [(A0, B + 2, C + 3)]

    out += relation_sum(D, "P", -2, pp)
    # The opposite orientation on the same prefix-adjacent edges.
    out += parameter_monomial(weight_params(D, "P", 1), 1) * X
    A0, B, C = weight_params(D, "P", "g")
    out += Y**A0 * X**(2 * B + C + 3)
    out += G(A0, B + 2, B + C + 1, 2, -2)
    # Prefix-center edge in both orientations.
    out += uP(D, -1) * zC + uC(D) * zp(-1)

    def pr0p(region):
        A0, B, C = weight_params(D, "P", region)
        return [(A0, B + 2, C)]

    out += relation_sum(D, "P", -1, pr0p)

    def pr0r(region):
        A0, B, C = weight_params(D, "R", region)
        return [(A0, B + 2, C + 1)]

    out += relation_sum(D, "R", -1, pr0r)

    def pr1p(region):
        A0, B, C = weight_params(D, "P", region)
        return [(A0, B + 2, C + 2)]

    out += relation_sum(D, "P", -2, pr1p)
    out += parameter_monomial(weight_params(D, "R", 1), 1) * X
    A0, B, C = weight_params(D, "R", "g")
    out += Y**A0 * X**(2 * B + C + 3)
    out += G(A0, B + 2, B + C + 1, 2, -2)
    return out


@lru_cache(maxsize=1)
def Rk_and_Rgk():
    rk = ZERO
    rgk = ZERO
    # 1100 at P_i crossing 10 at P_(i-1).
    rk += parameter_monomial(weight_params("1100", "P", 1), 1) * X
    A0, B, C = weight_params("1100", "P", "g")
    rk += Y**A0 * X**(2 * B + C + 3)
    rk += G(A0, B + 2, B + C + 1, 2, -2)
    rgk += rk
    # 1100 at P_i crossing 10 at P_(i-2).
    rk += G(A0, B + 2, 2 * B + C + 1, 0, -3)

    def pk0(region):
        A0, B, C = weight_params("1100", "P", region)
        return [(A0, B + 2, C)]

    value = relation_sum("1100", "P", -1, pk0)
    rk += value
    rgk += value
    # 1100 at P_i crossing 10 at R_(i-1).
    rk += parameter_monomial(weight_params("1100", "P", 1), 1)
    rk += Y**A0 * X**(2 * B + C + 2)
    rk += G(A0, B + 2, B + C, 2, -2)
    # 1100 at R_i crossing 10 at P_(i-1), also a g-edge.
    value = parameter_monomial(weight_params("1100", "R", 1), 1) * X
    Ar, Br, Cr = weight_params("1100", "R", "g")
    value += Y**Ar * X**(2 * Br + Cr + 3)
    value += G(Ar, Br + 2, Br + Cr + 1, 2, -2)
    rk += value
    rgk += value
    # 1100 at R_i crossing 10 at P_(i-2).
    rk += G(Ar, Br + 2, 2 * Br + Cr + 1, 0, -3)
    # 1100 at R_i crossing 10 at R_(i-1).
    value = parameter_monomial(weight_params("1100", "R", 1), 1)
    value += Y**Ar * X**(2 * Br + Cr + 2)
    value += G(Ar, Br + 2, Br + Cr, 2, -2)
    rk += value
    # Central 1100 crossing its three predecessor positions.
    rk += uC("1100") * (zp(-1) + zp(-2) + zr(-1))
    rgk += uC("1100") * zp(-1)
    return rk, rgk


Rk1100, Rgk1100 = Rk_and_Rgk()


@lru_cache(maxsize=None)
def diag(D: str) -> Rat:
    out = ZERO

    def pp(region):
        A0, B, C = weight_params(D, "P", region)
        return [(A0, B + 2, C + 1)]

    out += relation_sum(D, "P", -1, pp)

    def rr(region):
        A0, B, C = weight_params(D, "R", region)
        return [(A0, B + 2, C)]

    out += relation_sum(D, "R", -1, rr)
    return out + uC(D) * zC


@lru_cache(maxsize=None)
def pair_sum(D: str) -> Rat:
    base = single_sum(D) * A - diag(D)
    rg = Rg(D)
    if D == "1010":
        return base + (X**2 - 1) * rg
    require(D == "1100", D)
    return base + (X - 1) * (rg + Rk1100) + (X - 1)**2 * Rgk1100


@lru_cache(maxsize=1)
def layer_formula() -> Rat:
    """Normalized co-depth-three layer P_d, valid symbolically for d>=5."""
    single3 = sum((single_sum(D) for D in SEMILENGTH_THREE), ZERO)
    return single3 + pair_sum("1100") + pair_sum("1010") + triple10


def exact_integer_quotient(value: Rat, divisor: int) -> Rat:
    require(type(divisor) is int and divisor > 0, divisor)
    require(all(coefficient % divisor == 0 for coefficient in value.num.values()),
            ("nonintegral numerator", divisor))
    return Rat({key: coefficient // divisor for key, coefficient in value.num.items()},
               value.den)


def pair_g_subset(excluded) -> Rat:
    """Two ordinary 10 blocks outside the excluded near-center vertices."""
    excluded = set(excluded)

    def z(vertex):
        typ, k = vertex
        return zp(k) if typ == "P" else zr(k) if typ == "R" else zC

    def neighbors(vertex):
        typ, k = vertex
        if typ == "C":
            return {("P", -1)}
        if typ == "P":
            answer = {("P", k - 1), ("P", k + 1), ("R", k), ("R", k + 1)}
            if k == -1:
                answer.add(("C", 0))
            # P_d is C and R_d does not exist; remove formal nonvertices.
            return {w for w in answer if not (w[0] in ("P", "R") and w[1] >= 0)}
        return {("P", k), ("P", k - 1)}

    edges = set()
    for vertex in excluded:
        for other in neighbors(vertex):
            if other != vertex:
                edges.add(frozenset((vertex, other)))
    AW = A - sum((z(vertex) for vertex in excluded), ZERO)
    A2W = A2 - sum((z(vertex)**2 for vertex in excluded), ZERO)
    edge_correction = ZERO
    for edge in edges:
        if len(edge) == 2:
            left, right = tuple(edge)
            edge_correction += z(left) * z(right)
    HW = H - edge_correction
    unordered = exact_integer_quotient(AW**2 - A2W, 2)
    return unordered + (X - 1) * HW


def alpha_central3() -> Rat:
    return sum((uC(D) * X * interval(COMPONENTS[D])
                for D in SEMILENGTH_THREE), ZERO)


def sum_q_cross_BC(D: str) -> Rat:
    base = A - zC
    if D == "1010":
        return base + (X**2 - 1) * zp(-1)
    return (base + (X**2 - 1) * zp(-1)
            + (X - 1) * zp(-2) + (X - 1) * zr(-1))


def sum_q_cross_CB(D: str) -> Rat:
    base = single_sum(D) - uC(D)
    if D == "1010":
        return base + (X**2 - 1) * uP(D, -1)
    return base + (X - 1) * uP(D, -1)


def alpha_triple_center() -> Rat:
    excluded = {("C", 0), ("P", -1)}
    BO = pair_g_subset(excluded)
    AO = A - zC - zp(-1)
    return BO + X * zp(-1) * (AO + (X - 1) * (zp(-2) + zr(-1)))


@lru_cache(maxsize=1)
def alpha_extra_formula() -> Rat:
    answer = alpha_central3()
    for D in SEMILENGTH_TWO:
        c = COMPONENTS[D]
        answer += uC(D) * X * interval(c) * sum_q_cross_BC(D)
        answer += X * zC * sum_q_cross_CB(D)
    return answer + X * zC * alpha_triple_center()


def sum_q_cross_BS(D: str) -> Rat:
    base = A - zp(-1)
    if D == "1010":
        return base + (X**2 - 1) * (zp(-2) + zC + zr(-1))
    return (base + (X**2 - 1) * (zp(-2) + zr(-1)) + (X - 1) * zC
            + (X - 1) * (zp(-3) + zr(-2)))


def sum_B_cross_to_S_excluding_SC(D: str) -> Rat:
    base = single_sum(D) - uP(D, -1) - uC(D)
    if D == "1010":
        return base + (X**2 - 1) * (uP(D, -2) + uR(D, -1))
    return base + (X - 1) * (uP(D, -2) + uR(D, -1))


@lru_cache(maxsize=1)
def return_extra_formula() -> Rat:
    answer = ZERO
    for D in SEMILENGTH_THREE:
        c = COMPONENTS[D]
        answer += uC(D) * (X**c - 1) + uP(D, -1) * X * interval(c)
    for D in SEMILENGTH_TWO:
        c = COMPONENTS[D]
        answer += uC(D) * (X**c - 1) * sum_q_cross_BC(D)
        answer += uC(D) * X**(c + 1) * zp(-1) * X**2
        answer += uP(D, -1) * X * interval(c) * sum_q_cross_BS(D)
        answer += (uP(D, -1) * interval(c + 1) * (X - 1) * zC
                   * (X if D == "1100" else X**2))
        outside = sum_B_cross_to_S_excluding_SC(D)
        answer += X * zp(-1) * outside
        answer += (X - 1) * zC * (single_sum(D) - uP(D, -1) - uC(D))
    S = ("P", -1)
    C = ("C", 0)
    t1 = ("P", -2)
    t2 = ("R", -1)
    BO = pair_g_subset({S, C})
    BW = pair_g_subset({S, C, t1, t2})
    AO = A - zp(-1) - zC
    AW = AO - zp(-2) - zr(-1)
    TS = (BW + X * zp(-2) * (AW + (X - 1) * (zp(-3) + zr(-2)))
          + X * zr(-1) * AW + X**3 * zp(-2) * zr(-1))
    answer += X * zp(-1) * TS
    answer += (X - 1) * zC * BO
    answer += ((X + X**2 - 1) * zp(-1) * zC * X
               * (AO + (X - 1) * (zp(-2) + zr(-1))))
    return answer


@lru_cache(maxsize=1)
def target_extra_formula() -> Rat:
    """x^(2d+1)(L_(d+1)+x^(2d+3)K_(d+1)), from Theorem 237.1."""
    sum0 = G(0, 2, 1, 0, 0)
    numerator = X - (FORMAL_D + 2) * Y**2 * X**3 + (FORMAL_D + 1) * Y**2 * X**5
    sum1 = numerator * Rat({(0, 0, 0): 1}, {2: 2})
    L = ONE + (ONE + X) * (sum1 + sum0)
    K = FORMAL_D + 2 + (ONE + X) * ((FORMAL_D + 2) * sum0 - sum1)
    return Y**2 * X * (L + Y**2 * X**3 * K)


def expression_record(name: str, value: Rat) -> dict:
    signature = value.signature()
    return {
        "name": name, "numerator_terms": len(value.num),
        "denominator_factors": [[B, value.den[B]] for B in sorted(value.den)],
        "signature_sha256": hashlib.sha256(canonical_bytes(signature)).hexdigest(),
    }


@lru_cache(maxsize=1)
def symbolic_certificate() -> dict:
    layer = layer_formula()
    alpha = alpha_extra_formula()
    returned = return_extra_formula()
    target = target_extra_formula()
    differences = {
        "alpha_minus_return": alpha - returned,
        "alpha_minus_target": alpha - target,
        "return_minus_target": returned - target,
    }
    for name, difference in differences.items():
        require(not difference.num, (name, difference.signature()))
    return {
        "valid_for": "all integer d>=5, with y=x^d and formal coefficient d",
        "arithmetic": "exact integer Laurent numerators and products of 1-x^B; no solver",
        "expressions": [
            expression_record("layer", layer),
            expression_record("alpha_extra", alpha),
            expression_record("return_extra", returned),
            expression_record("target_extra", target),
        ],
        "zero_numerator_differences": [
            {"name": name, "numerator_terms": len(difference.num), "is_zero": not difference.num}
            for name, difference in differences.items()
        ],
        "low_order_base": "d=0,1,2,3,4 are proved separately by the exhaustive Raney configuration classification",
        "finite_census_is_proof_premise": False,
    }


def shifted(counter: collections.Counter, amount: int) -> collections.Counter:
    return collections.Counter({exponent + amount: coefficient
                                for exponent, coefficient in counter.items() if coefficient})


@lru_cache(maxsize=None)
def direct_marked_layers(d: int):
    """Direct configuration sums; also the proof for the five exceptional orders."""
    require(type(d) is int and d >= 0, d)
    layer = collections.Counter()
    alpha_marked = collections.Counter()
    return_marked = collections.Counter()
    for factors in factor_configurations(d, 3):
        U = configuration_U(d, factors)
        markers = configuration_markers(d, factors)
        central = factors[d]
        require(dyck_coordinates(central).count(1) == len(dyck_components(central)),
                (d, factors, central))
        add(layer, U)
        for mark in range(markers["alpha"]):
            add(alpha_marked, U + mark)
        if d >= 1:
            require(markers["M"] == markers["alpha"], (d, factors, markers))
            for mark in range(markers["c"] + 1):
                add(return_marked, U + markers["M"] - 1 + mark)
    return +layer, +alpha_marked, +return_marked


@lru_cache(maxsize=None)
def closed_layer(m: int) -> collections.Counter:
    """Exact Q_(m,m-3), using the symbolic formula for d>=5 and base cases below."""
    require(type(m) is int and m >= 3, m)
    d = m - 3
    if d <= 4:
        return direct_marked_layers(d)[0]
    normalized = layer_formula().evaluate(d)
    require(all(coefficient > 0 for coefficient in normalized.values()), (m, normalized))
    return shifted(normalized, d * d)


@lru_cache(maxsize=None)
def closed_alpha_marked(m: int) -> collections.Counter:
    require(type(m) is int and m >= 3, m)
    d = m - 3
    if d <= 4:
        return direct_marked_layers(d)[1]
    normalized = layer_formula().evaluate(d) + alpha_extra_formula().evaluate(d)
    require(all(coefficient > 0 for coefficient in normalized.values()), (m, normalized))
    return shifted(normalized, d * d)


@lru_cache(maxsize=None)
def closed_return_marked(m: int) -> collections.Counter:
    require(type(m) is int and m >= 4, m)
    d = m - 3
    if d <= 4:
        return direct_marked_layers(d)[2]
    normalized = layer_formula().evaluate(d) + return_extra_formula().evaluate(d)
    require(all(coefficient > 0 for coefficient in normalized.values()), (m, normalized))
    return shifted(normalized, d * d)


@lru_cache(maxsize=1)
def dyck_marker_census() -> dict:
    checked = 0
    for order in DYCK_MARKER_ORDERS:
        for word in dyck_words(order):
            nu = dyck_coordinates(word).count(1)
            components = len(dyck_components(word))
            require(nu == components, (word, nu, components))
            checked += 1
    return {
        "semilengths": list(DYCK_MARKER_ORDERS), "dyck_words_checked": checked,
        "nu_equals_primitive_components": True,
        "arbitrary_order_proof": "Each primitive Dyck component has exactly one up-step ending at height one, namely its first step.",
        "finite_census_is_proof_premise": False,
    }


@lru_cache(maxsize=None)
def explicit_certificate(m: int) -> dict:
    """Independent word-by-word certificate from the co-depth-three classification."""
    require(type(m) is int and m >= 3, m)
    d = m - 3
    rows = []
    layer = collections.Counter()
    alpha_marked = collections.Counter()
    return_marked = collections.Counter()
    for factors in factor_configurations(d, 3):
        word = raney_rebuild(factors)
        stats = statistics(word)
        alpha = len(minimum_cuts(word))
        markers = configuration_markers(d, factors)
        require(len(word) == 2 * m and depth(word) == d, (m, word))
        require(raney_decomposition(word) == factors, (word, factors))
        require(stats["U"] == configuration_U(d, factors), (word, stats, factors))
        require(alpha == markers["alpha"], (word, alpha, markers))
        add(layer, stats["U"])
        for mark in range(alpha):
            add(alpha_marked, stats["U"] + mark)
        checked = {
            "word": word, "U": stats["U"], "alpha": alpha,
            "factor_indices": [i for i, factor in enumerate(factors) if factor],
        }
        if d >= 1:
            returned = return_decomposition_certificate(word)
            require(returned["M"] == markers["M"] == alpha, (word, returned, markers, alpha))
            require(returned["components"] == markers["c"], (word, returned, markers))
            require(returned["D"] == markers["D"], (word, returned, markers))
            for mark in range(returned["components"] + 1):
                add(return_marked, stats["U"] + returned["M"] - 1 + mark)
            checked.update({"M": returned["M"], "c": returned["components"],
                            "return_D": returned["D"]})
        rows.append(checked)
    expected_count = m * (2 * m - 5) * (2 * m - 1) // 3
    require(len(rows) == expected_count, (m, len(rows), expected_count))
    require(len({row["word"] for row in rows}) == expected_count, m)
    direct = direct_marked_layers(d)
    require((layer, alpha_marked, return_marked) == direct,
            (m, "word and configuration censuses differ"))
    next_layer = closed_next_layer(m)
    target = layer + next_layer
    require(layer == closed_layer(m), (m, "layer", sparse(layer), sparse(closed_layer(m))))
    require(alpha_marked == target == closed_alpha_marked(m), (m, "alpha identity"))
    if d >= 1:
        require(return_marked == target == closed_return_marked(m), (m, "return identity"))
    return {
        "m": m, "d": d, "word_count": len(rows), "words": rows,
        "Q_d": sparse(layer), "Q_next": sparse(next_layer),
        "closed_Q_d": sparse(closed_layer(m)),
        "alpha_marked": sparse(alpha_marked),
        "return_marked": sparse(return_marked) if d >= 1 else None,
        "target_Q_d_plus_Q_next": sparse(target),
        "alpha_candidate_proved_at_codepth_three": True,
        "return_candidate_proved_at_codepth_three": d >= 1,
        "proof_branch": "direct exceptional base" if d <= 4 else "symbolic zero-numerator certificate",
    }


def exhaustive_census(m: int) -> dict:
    """Finite no-omission check; never a premise of the arbitrary-order proof."""
    expected = explicit_certificate(m)
    expected_words = {row["word"] for row in expected["words"]}
    actual_words = set()
    next_words = set()
    actual_layer = collections.Counter()
    actual_next = collections.Counter()
    M_alpha_checks = 0
    for word in words(m):
        current_depth = depth(word)
        if current_depth >= 1:
            returned = return_decomposition_certificate(word)
            require(returned["M"] == len(minimum_cuts(word)), (word, returned))
            M_alpha_checks += 1
        if current_depth == m - 3:
            actual_words.add(word)
            add(actual_layer, statistics(word)["U"])
        elif current_depth == m - 2:
            next_words.add(word)
            add(actual_next, statistics(word)["U"])
    require(actual_words == expected_words,
            (m, actual_words.symmetric_difference(expected_words)))
    require(actual_layer == closed_layer(m), (m, "actual layer"))
    require(actual_next == closed_next_layer(m), (m, "actual next layer"))
    digest = hashlib.sha256()
    for word in sorted(actual_words):
        digest.update(word.encode() + b"\n")
    return {
        "m": m, "balanced_words": len(words(m)),
        "codepth_three_words": len(actual_words),
        "codepth_two_words": len(next_words),
        "positive_depth_M_alpha_checks": M_alpha_checks,
        "word_set_matches": True, "Q_matches": True, "next_Q_matches": True,
        "M_equals_alpha_matches": True,
        "sorted_word_sha256": digest.hexdigest(),
    }


def build_analysis() -> dict:
    symbolic = symbolic_certificate()
    marker_census = dyck_marker_census()
    explicit = [explicit_certificate(m) for m in EXPLICIT_ORDERS]
    exhaustive = [exhaustive_census(m) for m in EXHAUSTIVE_ORDERS]
    return {
        "metadata": {
            "witness_kind": "oblomkov-codepth-three-raney-round233-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-12",
            "title": "Exact co-depth-three U layers and both proved q-Raney identities",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "external_symbolic_package_used_in_certificate": False,
            "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
            "dyck_nu_equals_components_proved": True,
            "positive_depth_M_equals_alpha_proved": True,
            "codepth_three_classification_and_U_proved": True,
            "alpha_q_Raney_codepth_three_proved": True,
            "return_q_Raney_codepth_three_proved": True,
            "general_q_Raney_identities_proved": False,
        },
        "arbitrary_order_results": {
            "dyck_coordinate_one_count": "For every Dyck word D, nu(D)=#{r:b_r(D)=1}=c(D), the number of primitive components.",
            "M_equals_alpha": "For every balanced word of positive depth, M=1+nu(D_d)=1+c(D_d)=alpha in canonical Raney coordinates.",
            "classification": "At order m and depth d=m-3, the total Dyck semilength is three: one semilength-three block, one semilength-two block with one 10, or three distinct 10 blocks. There are m(2m-5)(2m-1)/3 words.",
            "closed_layer": "P_d=x^(-d^2)Q_(d+3,d) is the exact sum of five single-block sums, two ordered-pair sums and the three-10 elementary/wedge/triangle sum. For d>=5 its rational-function form is certified in Z[x,x^-1,y,d]; d<=4 are direct classified base cases.",
            "alpha_identity": "Candidate 234.A at d=m-3 equals Q_(m,d)+Q_(m,d+1); alpha_extra-target_extra has empty exact numerator for d>=5.",
            "return_identity": "For m>=4, candidate 234.B at d=m-3 equals the same target; return_extra=alpha_extra and return_extra-target_extra also have empty exact numerators.",
            "target_formula": "target_extra=x^(2d+1)(L_(d+1)+x^(2d+3)K_(d+1)), with L_e=1+(1+x)sum_(r=1..e)(r+1)x^(2r-1) and K_e=e+1+(1+x)sum_(s=1..e)(e+1-s)x^(2s-1).",
            "proof_location": "文档/定理/Oblomkov余深度三Raney闭包.md, Theorems 239.1--239.4",
        },
        "symbolic_zero_certificate": symbolic,
        "dyck_marker_census": marker_census,
        "explicit_certificates": explicit,
        "exhaustive_censuses": exhaustive,
        "evidence_summary": {
            "explicit_orders": list(EXPLICIT_ORDERS),
            "explicit_codepth_three_words": sum(row["word_count"] for row in explicit),
            "exceptional_base_orders": list(range(3, 8)),
            "symbolic_orders": "d>=5, equivalently m>=8",
            "exhaustive_orders": list(EXHAUSTIVE_ORDERS),
            "exhaustive_balanced_words": sum(row["balanced_words"] for row in exhaustive),
            "exhaustive_codepth_three_words": sum(row["codepth_three_words"] for row in exhaustive),
            "exhaustive_codepth_two_words": sum(row["codepth_two_words"] for row in exhaustive),
            "positive_depth_M_alpha_checks": sum(row["positive_depth_M_alpha_checks"] for row in exhaustive),
            "arbitrary_order_theorem_depends_on_finite_census": False,
            "general_q_Raney_identities_remain_unproved": True,
            "target_two_step_recurrence_remains_unproved": True,
        },
        "scope_boundary": "Only co-depth three and the two general marker identities nu=c and M=alpha are added. Fixed positive depth, general co-depth, the four-branch recursion, the general marginal, and the original problem remain open. No update package, upload, full-repository test run, or next round is authorized.",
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
