"""Independent round-268 verifier using only the Python standard library.

No project module is imported.  The delta-four catalog, direct coordinates,
external residuals, X,C,Y,A,S,B,R band formulas, strict simplex sums, and the
trivariate z-free zero-numerator proof are recomputed here.  The canonical
schema matches the main construction for byte-for-byte comparison.  The result
is the arbitrary-legal-b polynomial transport and Laurent closed form, not a
record permutation, an adjacent-b cycle basis, or a delta>=5 statement.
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

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-three-delta-four-general-b-band-transport.json"
ROUND = 268
SECTION = 274
REPLAY_ORDERS = tuple(range(6, 19))
STAR = "10"
DOUBLE = "1100"
SEMI_THREE = ("110100", "111000")
SEMI_FOUR = ("11010100", "11011000", "11100100", "11101000", "11110000")


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sparse(values: collections.Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def update_digest(digest, payload) -> None:
    digest.update(canonical_bytes(payload))


def counter(rows=()) -> collections.Counter:
    answer = collections.Counter()
    for exponent, coefficient in rows:
        answer[exponent] += coefficient
    return collections.Counter({key: value for key, value in answer.items() if value})


def difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = counter(left.items())
    answer.subtract(right)
    return counter(answer.items())


def shifted_counter(values: collections.Counter, amount: int) -> collections.Counter:
    return counter((key + amount, value) for key, value in values.items())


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
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


def components(word: str) -> int:
    return len(dyck_components(word))


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple[str, ...]:
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ("",)
    answer = []
    for left_size in range(n):
        for left in dyck_words(left_size):
            for right in dyck_words(n - 1 - left_size):
                answer.append("1" + left + "0" + right)
    return tuple(sorted(answer))


def parameters(m: int, b: int) -> tuple[int, int]:
    require(type(m) is int and m >= 6 and type(b) is int, (m, b))
    a = m - 4
    require(1 <= b < a, (m, b))
    gamma = m * (m - 1) // 2 + 2 * m - 7 + b
    return a, gamma


def catalog_size(m: int) -> int:
    require(type(m) is int and m >= 6, m)
    return (m ** 3 + 6 * m ** 2 + 5 * m - 12) // 6


@lru_cache(maxsize=None)
def catalog(m: int) -> tuple[tuple, ...]:
    """The complete delta=4 catalog, keyed by block types, positions, and t."""
    require(type(m) is int and m >= 6, m)
    answer = []
    answer.extend(("S", t) for t in range(4))
    answer.extend(("W", s, t) for s in range(m - 1) for t in range(3))
    answer.extend(("A", kind, s, t) for kind in range(2)
                  for s in range(m - 2) for t in range(2))
    answer.extend(("WW", s, u, t) for s in range(m - 2)
                  for u in range(s + 1, m - 2) for t in range(2))
    answer.extend(("P", kind, s) for kind in range(5) for s in range(m - 3))
    answer.extend(("M", kind, s, u) for kind in range(2)
                  for s in range(m - 3) for u in range(m - 3) if s != u)
    answer.extend(("WWW", s, u, v)
                  for s, u, v in itertools.combinations(range(m - 3), 3))
    answer = tuple(answer)
    require(len(answer) == catalog_size(m), (m, len(answer), catalog_size(m)))
    require(len(set(answer)) == len(answer), m)
    require(tuple(sum(1 for key in answer if key[0] == family)
                  for family in ("S", "W", "A", "WW")) ==
            (4, 3 * (m - 1), 4 * (m - 2), (m - 2) * (m - 3)), m)
    return answer


@lru_cache(maxsize=None)
def catalog_set(m: int) -> frozenset:
    return frozenset(catalog(m))


def record_key(key: tuple) -> str:
    return ":".join(str(value) for value in key)


def replace_components(count: int, replacements: dict[int, str]) -> str:
    factors = [STAR] * count
    for position, word in replacements.items():
        factors[position] = word
    return "".join(factors)


@lru_cache(maxsize=None)
def record_word(key: tuple, m: int) -> tuple[str, int]:
    require(key in catalog_set(m), (m, key))
    a = m - 4
    family = key[0]
    if family == "S":
        return STAR * m, a + 1 + key[1]
    if family == "W":
        _, s, t = key
        return replace_components(m - 1, {s: DOUBLE}), a + 1 + t
    if family == "A":
        _, kind, s, t = key
        return replace_components(m - 2, {s: SEMI_THREE[kind]}), a + 1 + t
    if family == "WW":
        _, s, u, t = key
        return replace_components(m - 2, {s: DOUBLE, u: DOUBLE}), a + 1 + t
    if family == "P":
        _, kind, s = key
        return replace_components(m - 3, {s: SEMI_FOUR[kind]}), a + 1
    if family == "M":
        _, kind, s, u = key
        return replace_components(m - 3, {s: SEMI_THREE[kind], u: DOUBLE}), a + 1
    _, s, u, v = key
    return replace_components(m - 3, {s: DOUBLE, u: DOUBLE, v: DOUBLE}), a + 1


def key_t(key: tuple) -> int:
    if key[0] in ("S", "W", "A", "WW"):
        return key[-1]
    return 0


@lru_cache(maxsize=None)
def ell_defect(word: str) -> int:
    m = len(word) // 2
    return m * (m - 1) // 2 - statistics(word)["U"]


@lru_cache(maxsize=None)
def source_offset(key: tuple, m: int) -> int:
    word, _ = record_word(key, m)
    return key_t(key) - ell_defect(word)


@lru_cache(maxsize=None)
def direct_normal_form(word: str, j: int, a: int, b: int) -> dict:
    factors = dyck_components(word)
    require(type(j) is int and type(a) is int and type(b) is int and
            1 <= b < a < j <= len(factors), (word, j, a, b))
    X = "".join(factors[:b - 1])
    C = factors[b - 1][1:-1]
    Y = "".join(factors[b:a - 1])
    A = factors[a - 1][1:-1]
    S = "".join(factors[a:j - 1])
    B = factors[j - 1][1:-1]
    R = "".join(factors[j:])
    P = X + "1" + C + "0" + Y
    z2 = R + "0" + S + "0" + P + "1" + A + "1" + B
    z3 = R + "0" + S + "0" + Y + "0" + X + "1" + C + "1" + A + "1" + B
    UD, U2, U3 = statistics(word)["U"], statistics(z2)["U"], statistics(z3)["U"]
    return {"UD": UD, "U2": U2, "U3": U3, "z2": z2, "z3": z3,
            "residual": U2 + b - U3}


def penalty_step(value: int) -> int:
    return 2 * int(value <= 0) + int(value == 1)


@lru_cache(maxsize=None)
def external_residuals(word: str, j: int, a: int, b: int) -> tuple:
    """Return r2,r3 and DL,DR,H for the two generalized Raney cycles."""
    factors = dyck_components(word)
    require(type(j) is int and type(a) is int and type(b) is int and
            1 <= b < a < j <= len(factors), (word, j, a, b))
    X = "".join(factors[:b - 1])
    C = factors[b - 1][1:-1]
    A = factors[a - 1][1:-1]
    S = "".join(factors[a:j - 1])
    B = factors[j - 1][1:-1]
    R = "".join(factors[j:])
    P = "".join(factors[:a - 1])
    p_coordinates = b_values(P)
    a_coordinates = b_values(A)

    # Depth one -> depth two: external factors (R, P(1A0)S, B), d=1.
    left = collections.Counter(b_values(R))
    right = collections.Counter({0: 1})
    right.update(b_values(B))
    DL2 = (sum(left[value - 2] - left[value] for value in p_coordinates)
           + sum(left[value - 1] - left[value + 1] for value in a_coordinates)
           + left[-1] - left[1])
    DR2 = (sum(right[value - 3] - right[value - 1] for value in p_coordinates)
           + sum(right[value - 2] - right[value] for value in a_coordinates)
           + right[-2] - right[0])
    H2 = (sum(penalty_step(value - 1) for value in p_coordinates)
          + sum(penalty_step(value) for value in a_coordinates) + penalty_step(0))
    r2 = a - DL2 - DR2 - H2

    # Depth two -> depth three: external factors (R,S,P,A,B), d=2.
    left = collections.Counter(b_values(R))
    left.update(shifted_counter(collections.Counter(b_values(S)), -1))
    right = collections.Counter({-1: 1, 0: 1})
    right.update(shifted_counter(collections.Counter(b_values(A)), -1))
    right.update(b_values(B))
    x_coordinates = b_values(X)
    c_coordinates = b_values(C)
    DL3 = (sum(left[value - 3] - left[value - 1] for value in x_coordinates)
           + sum(left[value - 2] - left[value] for value in c_coordinates)
           + left[-2] - left[0])
    DR3 = (sum(right[value - 4] - right[value - 2] for value in x_coordinates)
           + sum(right[value - 3] - right[value - 1] for value in c_coordinates)
           + right[-3] - right[-1])
    H3 = (sum(penalty_step(value - 2) for value in x_coordinates)
          + sum(penalty_step(value - 1) for value in c_coordinates) + penalty_step(-1))
    r3 = b - DL3 - DR3 - H3
    return r2, r3, DL2, DR2, H2, DL3, DR3, H3


@lru_cache(maxsize=None)
def record_certificate(m: int, key: tuple, b: int) -> dict:
    a, gamma = parameters(m, b)
    word, j = record_word(key, m)
    normal = direct_normal_form(word, j, a, b)
    external = external_residuals(word, j, a, b)
    r2, r3 = external[:2]
    direct_r2 = normal["UD"] + j + a - normal["U2"]
    direct_r3 = normal["residual"]
    require((r2, r3) == (direct_r2, direct_r3),
            (m, key, b, "external/direct residual mismatch", external, normal))
    source = normal["UD"] + j + a + b
    actual = normal["U3"]
    sigma = source_offset(key, m)
    alpha = actual - gamma
    require(source - gamma == sigma, (m, key, b, "source offset"))
    require(sigma == key_t(key) - ell_defect(word), (m, key, "sigma coordinate"))
    require(sigma - alpha == r2 + r3, (m, key, b, "residual decomposition"))
    c = components(word)
    t = j - a - 1
    normalized2 = r2 - a * (c - j)
    normalized3 = r3 - b * t
    return {
        "key": record_key(key), "D": word, "j": j, "a": a, "b": b, "t": t,
        "z2": normal["z2"], "z3": normal["z3"],
        "source_x": source, "depth_two_shifted_x": normal["U2"] + b,
        "actual_x": actual, "source_offset": sigma, "actual_offset": alpha,
        "source_minus_actual": r2 + r3,
        "depth_two_residual": r2, "third_cycle_residual": r3,
        "normalized_depth_two_residual": normalized2,
        "normalized_third_cycle_residual": normalized3,
        "depth_two_DL_DR_H": list(external[2:5]),
        "third_cycle_DL_DR_H": list(external[5:8]),
    }


def source_polynomial(m: int, b: int) -> collections.Counter:
    _, gamma = parameters(m, b)
    return counter((gamma + source_offset(key, m), 1) for key in catalog(m))


def actual_coordinate_polynomial(m: int, b: int) -> collections.Counter:
    _, gamma = parameters(m, b)
    answer = collections.Counter()
    for key in catalog(m):
        word, j = record_word(key, m)
        r2, r3 = external_residuals(word, j, m - 4, b)[:2]
        answer[gamma + source_offset(key, m) - r2 - r3] += 1
    return counter(answer.items())


def band_location(position: int, a: int, t: int, b: int) -> tuple | str:
    """Locate a component in X,C,Y,A,S,B,R for the cut at b-1."""
    if position < b - 1:
        return "X"
    if position == b - 1:
        return ("C", 0)
    if position <= a - 2:
        return "Y"
    if position == a - 1:
        return ("A", -1)
    if position < a + t:
        return ("S", position - a)
    if position == a + t:
        return ("B", t)
    return ("R", position - a)


def key_positions(key: tuple) -> tuple[int, ...]:
    family = key[0]
    if family == "S":
        return ()
    if family in ("W", "A"):
        return (key[-2],)
    if family == "P":
        return (key[-1],)
    if family == "WW":
        return (key[-3], key[-2])
    if family == "M":
        return (key[-2], key[-1])
    if family == "WWW":
        return key[-3:]
    raise VerificationError(key)


def band_signature(key: tuple, a: int, b: int) -> tuple:
    """Return (family,kind,t,locations,order) and independent X,Y positions."""
    family = key[0]
    t = key_t(key)
    if family == "S":
        return (family, None, t, (), None), ()
    positions = key_positions(key)
    located = [band_location(position, a, t, b) for position in positions]
    independent = tuple(position for position, location in zip(positions, located)
                        if location in ("X", "Y"))
    locations = tuple(located)
    order = None
    if family == "M" and locations in (("X", "X"), ("Y", "Y")):
        order = "<" if positions[0] < positions[1] else ">"
    kind = key[1] if family in ("A", "P", "M") else None
    return (family, kind, t, locations, order), independent


# Actual offsets.  A tuple (c0,ca,cb,w1,...,wk) means
# c0+ca*a+cb*b+sum(wi*pi), with independent X,Y positions in key order.
# Each entry is the direct substitution of its band into Section 272.3.
# Finite fitting used during exploration is not part of this construction.
ACTUAL_BAND_RULES = {
    ('A', 0, 0, ('X',), None): (0, -1, 0, -2),
    ('A', 0, 0, ('Y',), None): (0, -1, 0, -2),
    ('A', 0, 0, (('A', -1),), None): (2, -3, 0),
    ('A', 0, 0, (('B', 0),), None): (-2, -3, 0),
    ('A', 0, 0, (('C', 0),), None): (2, -1, -2),
    ('A', 0, 0, (('R', 1),), None): (-4, -3, 0),
    ('A', 0, 1, ('X',), None): (3, 0, -1, -2),
    ('A', 0, 1, ('Y',), None): (1, 0, -1, -2),
    ('A', 0, 1, (('A', -1),), None): (3, -2, -1),
    ('A', 0, 1, (('B', 1),), None): (-3, -2, -1),
    ('A', 0, 1, (('C', 0),), None): (5, 0, -3),
    ('A', 0, 1, (('S', 0),), None): (-1, -2, -1),
    ('A', 1, 0, ('X',), None): (1, -2, 0, -1),
    ('A', 1, 0, ('Y',), None): (-1, -2, 0, -1),
    ('A', 1, 0, (('A', -1),), None): (0, -3, 0),
    ('A', 1, 0, (('B', 0),), None): (-4, -3, 0),
    ('A', 1, 0, (('C', 0),), None): (2, -2, -1),
    ('A', 1, 0, (('R', 1),), None): (-5, -3, 0),
    ('A', 1, 1, ('X',), None): (3, -1, -1, -1),
    ('A', 1, 1, ('Y',), None): (-1, -1, -1, -1),
    ('A', 1, 1, (('A', -1),), None): (0, -2, -1),
    ('A', 1, 1, (('B', 1),), None): (-4, -2, -1),
    ('A', 1, 1, (('C', 0),), None): (4, -1, -2),
    ('A', 1, 1, (('S', 0),), None): (-3, -2, -1),
    ('M', 0, 0, ('X', 'X'), '<'): (3, 0, 0, -2, -1),
    ('M', 0, 0, ('X', 'X'), '>'): (3, 0, 0, -2, -1),
    ('M', 0, 0, ('X', 'Y'), None): (2, 0, 0, -2, -1),
    ('M', 0, 0, ('X', ('A', -1)), None): (1, -1, 0, -2),
    ('M', 0, 0, ('X', ('B', 0)), None): (-1, -1, 0, -2),
    ('M', 0, 0, ('X', ('C', 0)), None): (4, 0, -1, -2),
    ('M', 0, 0, ('Y', 'X'), None): (1, 0, 0, -2, -1),
    ('M', 0, 0, ('Y', 'Y'), '<'): (0, 0, 0, -2, -1),
    ('M', 0, 0, ('Y', 'Y'), '>'): (0, 0, 0, -2, -1),
    ('M', 0, 0, ('Y', ('A', -1)), None): (1, -1, 0, -2),
    ('M', 0, 0, ('Y', ('B', 0)), None): (-3, -1, 0, -2),
    ('M', 0, 0, ('Y', ('C', 0)), None): (2, 0, -1, -2),
    ('M', 0, 0, (('A', -1), 'X'), None): (1, -2, 0, -1),
    ('M', 0, 0, (('A', -1), 'Y'), None): (2, -2, 0, -1),
    ('M', 0, 0, (('A', -1), ('B', 0)), None): (-1, -3, 0),
    ('M', 0, 0, (('A', -1), ('C', 0)), None): (2, -2, -1),
    ('M', 0, 0, (('B', 0), 'X'), None): (-3, -2, 0, -1),
    ('M', 0, 0, (('B', 0), 'Y'), None): (-4, -2, 0, -1),
    ('M', 0, 0, (('B', 0), ('A', -1)), None): (-3, -3, 0),
    ('M', 0, 0, (('B', 0), ('C', 0)), None): (-2, -2, -1),
    ('M', 0, 0, (('C', 0), 'X'), None): (5, 0, -2, -1),
    ('M', 0, 0, (('C', 0), 'Y'), None): (4, 0, -2, -1),
    ('M', 0, 0, (('C', 0), ('A', -1)), None): (3, -1, -2),
    ('M', 0, 0, (('C', 0), ('B', 0)), None): (1, -1, -2),
    ('M', 1, 0, ('X', 'X'), '<'): (3, -1, 0, -1, -1),
    ('M', 1, 0, ('X', 'X'), '>'): (2, -1, 0, -1, -1),
    ('M', 1, 0, ('X', 'Y'), None): (2, -1, 0, -1, -1),
    ('M', 1, 0, ('X', ('A', -1)), None): (2, -2, 0, -1),
    ('M', 1, 0, ('X', ('B', 0)), None): (-1, -2, 0, -1),
    ('M', 1, 0, ('X', ('C', 0)), None): (4, -1, -1, -1),
    ('M', 1, 0, ('Y', 'X'), None): (-1, -1, 0, -1, -1),
    ('M', 1, 0, ('Y', 'Y'), '<'): (-1, -1, 0, -1, -1),
    ('M', 1, 0, ('Y', 'Y'), '>'): (-2, -1, 0, -1, -1),
    ('M', 1, 0, ('Y', ('A', -1)), None): (0, -2, 0, -1),
    ('M', 1, 0, ('Y', ('B', 0)), None): (-3, -2, 0, -1),
    ('M', 1, 0, ('Y', ('C', 0)), None): (0, -1, -1, -1),
    ('M', 1, 0, (('A', -1), 'X'), None): (-1, -2, 0, -1),
    ('M', 1, 0, (('A', -1), 'Y'), None): (-1, -2, 0, -1),
    ('M', 1, 0, (('A', -1), ('B', 0)), None): (-2, -3, 0),
    ('M', 1, 0, (('A', -1), ('C', 0)), None): (0, -2, -1),
    ('M', 1, 0, (('B', 0), 'X'), None): (-4, -2, 0, -1),
    ('M', 1, 0, (('B', 0), 'Y'), None): (-5, -2, 0, -1),
    ('M', 1, 0, (('B', 0), ('A', -1)), None): (-4, -3, 0),
    ('M', 1, 0, (('B', 0), ('C', 0)), None): (-3, -2, -1),
    ('M', 1, 0, (('C', 0), 'X'), None): (3, -1, -1, -1),
    ('M', 1, 0, (('C', 0), 'Y'), None): (3, -1, -1, -1),
    ('M', 1, 0, (('C', 0), ('A', -1)), None): (3, -2, -1),
    ('M', 1, 0, (('C', 0), ('B', 0)), None): (0, -2, -1),
    ('P', 0, 0, ('X',), None): (3, 0, 0, -3),
    ('P', 0, 0, ('Y',), None): (0, 0, 0, -3),
    ('P', 0, 0, (('A', -1),), None): (3, -3, 0),
    ('P', 0, 0, (('B', 0),), None): (-3, -3, 0),
    ('P', 0, 0, (('C', 0),), None): (6, 0, -3),
    ('P', 1, 0, ('X',), None): (2, -1, 0, -2),
    ('P', 1, 0, ('Y',), None): (-2, -1, 0, -2),
    ('P', 1, 0, (('A', -1),), None): (0, -3, 0),
    ('P', 1, 0, (('B', 0),), None): (-5, -3, 0),
    ('P', 1, 0, (('C', 0),), None): (4, -1, -2),
    ('P', 2, 0, ('X',), None): (3, -1, 0, -2),
    ('P', 2, 0, ('Y',), None): (-1, -1, 0, -2),
    ('P', 2, 0, (('A', -1),), None): (1, -3, 0),
    ('P', 2, 0, (('B', 0),), None): (-4, -3, 0),
    ('P', 2, 0, (('C', 0),), None): (5, -1, -2),
    ('P', 3, 0, ('X',), None): (3, -2, 0, -1),
    ('P', 3, 0, ('Y',), None): (-2, -2, 0, -1),
    ('P', 3, 0, (('A', -1),), None): (-1, -3, 0),
    ('P', 3, 0, (('B', 0),), None): (-5, -3, 0),
    ('P', 3, 0, (('C', 0),), None): (4, -2, -1),
    ('P', 4, 0, ('X',), None): (0, -2, 0, -1),
    ('P', 4, 0, ('Y',), None): (-4, -2, 0, -1),
    ('P', 4, 0, (('A', -1),), None): (-3, -3, 0),
    ('P', 4, 0, (('B', 0),), None): (-6, -3, 0),
    ('P', 4, 0, (('C', 0),), None): (1, -2, -1),
    ('W', None, 0, ('X',), None): (-1, -2, 0, -1),
    ('W', None, 0, ('Y',), None): (0, -2, 0, -1),
    ('W', None, 0, (('A', -1),), None): (1, -3, 0),
    ('W', None, 0, (('B', 0),), None): (-1, -3, 0),
    ('W', None, 0, (('C', 0),), None): (0, -2, -1),
    ('W', None, 0, (('R', 1),), None): (-2, -3, 0),
    ('W', None, 0, (('R', 2),), None): (-3, -3, 0),
    ('W', None, 1, ('X',), None): (1, -1, -1, -1),
    ('W', None, 1, ('Y',), None): (1, -1, -1, -1),
    ('W', None, 1, (('A', -1),), None): (2, -2, -1),
    ('W', None, 1, (('B', 1),), None): (-1, -2, -1),
    ('W', None, 1, (('C', 0),), None): (2, -1, -2),
    ('W', None, 1, (('R', 2),), None): (-2, -2, -1),
    ('W', None, 1, (('S', 0),), None): (0, -2, -1),
    ('W', None, 2, ('X',), None): (3, 0, -2, -1),
    ('W', None, 2, ('Y',), None): (2, 0, -2, -1),
    ('W', None, 2, (('A', -1),), None): (3, -1, -2),
    ('W', None, 2, (('B', 2),), None): (-1, -1, -2),
    ('W', None, 2, (('C', 0),), None): (4, 0, -3),
    ('W', None, 2, (('S', 0),), None): (1, -1, -2),
    ('W', None, 2, (('S', 1),), None): (0, -1, -2),
    ('WW', None, 0, ('X', 'X'), None): (0, -1, 0, -1, -1),
    ('WW', None, 0, ('X', 'Y'), None): (0, -1, 0, -1, -1),
    ('WW', None, 0, ('X', ('A', -1)), None): (0, -2, 0, -1),
    ('WW', None, 0, ('X', ('B', 0)), None): (-2, -2, 0, -1),
    ('WW', None, 0, ('X', ('C', 0)), None): (1, -1, -1, -1),
    ('WW', None, 0, ('X', ('R', 1)), None): (-3, -2, 0, -1),
    ('WW', None, 0, ('Y', 'Y'), None): (0, -1, 0, -1, -1),
    ('WW', None, 0, ('Y', ('A', -1)), None): (1, -2, 0, -1),
    ('WW', None, 0, ('Y', ('B', 0)), None): (-2, -2, 0, -1),
    ('WW', None, 0, ('Y', ('R', 1)), None): (-3, -2, 0, -1),
    ('WW', None, 0, (('A', -1), ('B', 0)), None): (-1, -3, 0),
    ('WW', None, 0, (('A', -1), ('R', 1)), None): (-2, -3, 0),
    ('WW', None, 0, (('B', 0), ('R', 1)), None): (-3, -3, 0),
    ('WW', None, 0, (('C', 0), 'Y'), None): (1, -1, -1, -1),
    ('WW', None, 0, (('C', 0), ('A', -1)), None): (1, -2, -1),
    ('WW', None, 0, (('C', 0), ('B', 0)), None): (-1, -2, -1),
    ('WW', None, 0, (('C', 0), ('R', 1)), None): (-2, -2, -1),
    ('WW', None, 1, ('X', 'X'), None): (3, 0, -1, -1, -1),
    ('WW', None, 1, ('X', 'Y'), None): (2, 0, -1, -1, -1),
    ('WW', None, 1, ('X', ('A', -1)), None): (2, -1, -1, -1),
    ('WW', None, 1, ('X', ('B', 1)), None): (-1, -1, -1, -1),
    ('WW', None, 1, ('X', ('C', 0)), None): (4, 0, -2, -1),
    ('WW', None, 1, ('X', ('S', 0)), None): (0, -1, -1, -1),
    ('WW', None, 1, ('Y', 'Y'), None): (1, 0, -1, -1, -1),
    ('WW', None, 1, ('Y', ('A', -1)), None): (2, -1, -1, -1),
    ('WW', None, 1, ('Y', ('B', 1)), None): (-2, -1, -1, -1),
    ('WW', None, 1, ('Y', ('S', 0)), None): (0, -1, -1, -1),
    ('WW', None, 1, (('A', -1), ('B', 1)), None): (-1, -2, -1),
    ('WW', None, 1, (('A', -1), ('S', 0)), None): (1, -2, -1),
    ('WW', None, 1, (('C', 0), 'Y'), None): (3, 0, -2, -1),
    ('WW', None, 1, (('C', 0), ('A', -1)), None): (3, -1, -2),
    ('WW', None, 1, (('C', 0), ('B', 1)), None): (0, -1, -2),
    ('WW', None, 1, (('C', 0), ('S', 0)), None): (1, -1, -2),
    ('WW', None, 1, (('S', 0), ('B', 1)), None): (-2, -2, -1),
    ('WWW', None, 0, ('X', 'X', 'X'), None): (3, 0, 0, -1, -1, -1),
    ('WWW', None, 0, ('X', 'X', 'Y'), None): (2, 0, 0, -1, -1, -1),
    ('WWW', None, 0, ('X', 'X', ('A', -1)), None): (1, -1, 0, -1, -1),
    ('WWW', None, 0, ('X', 'X', ('B', 0)), None): (-1, -1, 0, -1, -1),
    ('WWW', None, 0, ('X', 'X', ('C', 0)), None): (4, 0, -1, -1, -1),
    ('WWW', None, 0, ('X', 'Y', 'Y'), None): (1, 0, 0, -1, -1, -1),
    ('WWW', None, 0, ('X', 'Y', ('A', -1)), None): (1, -1, 0, -1, -1),
    ('WWW', None, 0, ('X', 'Y', ('B', 0)), None): (-2, -1, 0, -1, -1),
    ('WWW', None, 0, ('X', ('A', -1), ('B', 0)), None): (-2, -2, 0, -1),
    ('WWW', None, 0, ('X', ('C', 0), 'Y'), None): (3, 0, -1, -1, -1),
    ('WWW', None, 0, ('X', ('C', 0), ('A', -1)), None): (2, -1, -1, -1),
    ('WWW', None, 0, ('X', ('C', 0), ('B', 0)), None): (0, -1, -1, -1),
    ('WWW', None, 0, ('Y', 'Y', 'Y'), None): (0, 0, 0, -1, -1, -1),
    ('WWW', None, 0, ('Y', 'Y', ('A', -1)), None): (1, -1, 0, -1, -1),
    ('WWW', None, 0, ('Y', 'Y', ('B', 0)), None): (-3, -1, 0, -1, -1),
    ('WWW', None, 0, ('Y', ('A', -1), ('B', 0)), None): (-2, -2, 0, -1),
    ('WWW', None, 0, (('C', 0), 'Y', 'Y'), None): (2, 0, -1, -1, -1),
    ('WWW', None, 0, (('C', 0), 'Y', ('A', -1)), None): (2, -1, -1, -1),
    ('WWW', None, 0, (('C', 0), 'Y', ('B', 0)), None): (-1, -1, -1, -1),
    ('WWW', None, 0, (('C', 0), ('A', -1), ('B', 0)), None): (-1, -2, -1),
}
require(len(ACTUAL_BAND_RULES) == 172, "general actual band rule count")


def location_rank(location) -> tuple:
    if location == "X":
        return (0, 0)
    if location == "Y":
        return (2, 0)
    name, offset = location
    return ({"C": 1, "A": 3, "S": 4, "B": 5, "R": 6}[name], offset)


def source_band_coefficients(pattern: tuple) -> tuple[int, ...]:
    """Source coefficients from sigma=t-ell(D), including C at p=b-1."""
    family, kind, t, locations, order = pattern
    if family == "S":
        return (t, 0, 0)
    if family == "W":
        constant, coefficient_a, weights = t - 1, 0, [-1]
    elif family == "A" and kind == 0:
        constant, coefficient_a, weights = t - 2, 0, [-2]
    elif family == "A":
        constant, coefficient_a, weights = t - 4, -1, [-1]
    elif family == "WW":
        constant, coefficient_a, weights = t - 2, 0, [-1, -1]
    elif family == "P":
        constant, coefficient_a, weights = (
            (-3, 0, [-3]), (-5, -1, [-2]), (-4, -1, [-2]),
            (-5, -2, [-1]), (-6, -2, [-1]),
        )[kind]
    elif family == "M" and kind == 0:
        constant, coefficient_a, weights = -3, 0, [-2, -1]
    elif family == "M":
        after = (order == ">" if order is not None else
                 location_rank(locations[0]) > location_rank(locations[1]))
        constant, coefficient_a, weights = -4 - int(after), -1, [-1, -1]
    elif family == "WWW":
        constant, coefficient_a, weights = -3, 0, [-1, -1, -1]
    else:
        raise VerificationError(pattern)
    coefficient_b = 0
    independent = []
    for location, weight in zip(locations, weights):
        if location in ("X", "Y"):
            independent.append(weight)
        elif location == ("C", 0):
            # The selected component has position b-1, so w*p=w*b-w.
            coefficient_b += weight
            constant -= weight
        else:
            _, offset = location
            coefficient_a += weight
            constant += weight * offset
    return (constant, coefficient_a, coefficient_b, *independent)


def band_coefficients(pattern: tuple, side: str) -> tuple[int, ...]:
    if side == "source":
        return source_band_coefficients(pattern)
    if side == "actual":
        if pattern[0] == "S":
            t = pattern[2]
            return (t, t - 3, -t)
        return ACTUAL_BAND_RULES[pattern]
    raise VerificationError(side)


def evaluate_band(coefficients: tuple[int, ...], a: int, b: int,
                  independent: tuple[int, ...]) -> int:
    require(len(coefficients) == len(independent) + 3, (coefficients, independent))
    return (coefficients[0] + coefficients[1] * a + coefficients[2] * b
            + sum(weight * position for weight, position in
                  zip(coefficients[3:], independent)))


def all_band_rules() -> dict:
    answer = {pattern: (source_band_coefficients(pattern), actual)
              for pattern, actual in ACTUAL_BAND_RULES.items()}
    for t in range(4):
        pattern = ("S", None, t, (), None)
        answer[pattern] = ((t, 0, 0), (t, t - 3, -t))
    require(len(answer) == 176, "complete general band rule count")
    return answer


def polynomial_multiply(left: dict, right: dict) -> dict:
    answer = collections.Counter()
    for exponent, coefficient in left.items():
        for other, value in right.items():
            answer[exponent + other] += coefficient * value
    return {key: value for key, value in answer.items() if value}


def polynomial_shift(poly: dict, amount: int, factor: int = 1) -> dict:
    return {exponent + amount: factor * coefficient
            for exponent, coefficient in poly.items() if factor * coefficient}


def simplex_terms(weights: tuple[int, ...] | list[int]) -> list:
    """Terms for sum_{1<=p1<...<pk<=N} x^(sum wi*pi).

    A term (num,den,w) represents num(x)/prod_(d in den)(1-x^d) times
    (x^w)^N.  The exact recursion adds one strictly increasing coordinate.
    """
    terms = [({0: 1}, collections.Counter(), 0)]
    for k, weight in enumerate(weights, 1):
        require(weight != 0, "zero simplex weight")
        new_terms = []
        for numerator, denominator, prefix in terms:
            z = prefix + weight
            require(z != 0, "unit simplex denominator")
            new_denominator = denominator + collections.Counter({z: 1})
            new_terms.append((polynomial_shift(
                numerator, (k - 1) * prefix + k * weight), new_denominator, 0))
            new_terms.append((polynomial_shift(numerator, weight, -1),
                              new_denominator, z))
        terms = new_terms
    return terms


def rational_terms(side: str) -> list:
    """Expand all bands in x, y=x^a, z=x^b.

    X positions are p'=p+1 with 1<=p'<=b-1, so N_X=b-1.
    Y positions are q=p-b+1 with 1<=q<=a-b-1, so N_Y=a-b-1.
    Each term is (num,den,exponent_x,exponent_y,exponent_z).
    """
    answer = []
    for pattern, coefficients in all_band_rules().items():
        family, _, _, locations, order = pattern
        coefficient = coefficients[0 if side == "source" else 1]
        if family == "S":
            constant, coefficient_a, coefficient_b = coefficient
            answer.append(({constant: 1}, collections.Counter(),
                           0, coefficient_a, coefficient_b))
            continue
        constant, coefficient_a, coefficient_b, *weights = coefficient
        independent_locations = [location for location in locations
                                 if location in ("X", "Y")]
        require(len(independent_locations) == len(weights), pattern)
        xweights, yweights = [], []
        for location, weight in zip(independent_locations, weights):
            (xweights if location == "X" else yweights).append(weight)
        if order == ">":
            # Strict simplex sums use increasing positions, not key order.
            if locations == ("X", "X"):
                xweights.reverse()
            if locations == ("Y", "Y"):
                yweights.reverse()
        cbase = constant - sum(xweights) - sum(yweights)
        cb2 = coefficient_b + sum(yweights)
        for nx, dx, wx in simplex_terms(xweights):
            for ny, dy, wy in simplex_terms(yweights):
                # (x^wx)^(b-1)=z^wx*x^(-wx) and
                # (x^wy)^(a-b-1)=y^wy*z^(-wy)*x^(-wy).
                answer.append((polynomial_multiply(nx, ny), dx + dy,
                               cbase - wx - wy, coefficient_a + wy,
                               cb2 + wx - wy))
    return answer


def common_denominator(*term_sets: list) -> collections.Counter:
    answer = collections.Counter()
    for terms in term_sets:
        for _, denominator, _, _, _ in terms:
            for degree, multiplicity in denominator.items():
                answer[degree] = max(answer[degree], multiplicity)
    return answer


def cleared_numerator(terms: list, denominator: collections.Counter) -> dict:
    answer = collections.Counter()
    for numerator, local_denominator, exponent_x, exponent_y, exponent_z in terms:
        poly = numerator
        for degree, multiplicity in denominator.items():
            for _ in range(multiplicity - local_denominator[degree]):
                poly = polynomial_multiply(poly, {0: 1, degree: -1})
        for exponent, coefficient in poly.items():
            answer[(exponent + exponent_x, exponent_y, exponent_z)] += coefficient
    return counter(answer.items())


def sparse_trivariate(values: dict) -> list:
    return [[exponent_x, exponent_y, exponent_z, coefficient]
            for (exponent_x, exponent_y, exponent_z), coefficient
            in sorted(values.items()) if coefficient]


BASE_NUMERATOR_XY = [
    [-14, -3, -1], [-12, -3, 3], [-11, -3, -1], [-11, -2, 1],
    [-9, -3, -3], [-9, -2, -2], [-8, -3, 1], [-7, -3, 2],
    [-6, -3, -1], [-6, -2, 2], [-6, -1, -1], [-5, -2, -1],
    [-5, -1, 1], [-3, -1, 1], [-2, -1, -1],
    [1, 0, 1], [2, 0, -2], [3, 0, 1],
]


def symbolic_transport_certificate() -> dict:
    """Prove arbitrary-a,b transport by exact trivariate numerator zero."""
    source_terms = rational_terms("source")
    actual_terms = rational_terms("actual")
    denominator = common_denominator(source_terms, actual_terms)
    source = cleared_numerator(source_terms, denominator)
    actual = cleared_numerator(actual_terms, denominator)
    defect = collections.Counter(source)
    defect.subtract(actual)
    defect = counter(defect.items())
    require(denominator == collections.Counter({-1: 3, -2: 1, -3: 1}),
            denominator)
    require(len(source) == len(actual) == 18, (len(source), len(actual)))
    require(source == actual and not defect, "trivariate transport identity")
    require(all(exponent_z == 0 for _, _, exponent_z in source), "source z dependence")
    require(all(exponent_z == 0 for _, _, exponent_z in actual), "actual z dependence")
    common = sparse_trivariate(source)
    common_xy = [[exponent_x, exponent_y, coefficient]
                 for exponent_x, exponent_y, exponent_z, coefficient in common]
    require(common_xy == BASE_NUMERATOR_XY, "round-267 numerator mismatch")
    source_z = {key: value for key, value in source.items() if key[2]}
    actual_z = {key: value for key, value in actual.items() if key[2]}
    return {
        "variables": {"x": "Laurent offset variable", "y": "x^a", "z": "x^b"},
        "simplex_domain": ("X: p'=p+1, 1<=p'<=b-1; Y: q=p-b+1, "
                           "1<=q<=a-b-1; tied bands are monomials in x,y,z"),
        "simplex_lengths": {"N_X": "b-1", "N_Y": "a-b-1"},
        "simplex_recursion": "F_k=c*m^(k-1)*q^k/(1-m*q)-c*q/(1-m*q)*(m*q)^N",
        "common_denominator_factors": [[degree, multiplicity]
                                        for degree, multiplicity in sorted(denominator.items())],
        "source_rational_terms": len(source_terms),
        "actual_rational_terms": len(actual_terms),
        "source_numerator_terms": len(source),
        "actual_numerator_terms": len(actual),
        "source_z_exponents": sorted({key[2] for key in source}),
        "actual_z_exponents": sorted({key[2] for key in actual}),
        "common_numerator_xyz_coefficients": common,
        "common_numerator_xy_coefficients": common_xy,
        "source_nonzero_z_xyz_coefficients": sparse_trivariate(source_z),
        "actual_nonzero_z_xyz_coefficients": sparse_trivariate(actual_z),
        "source_minus_actual_xyz_coefficients": sparse_trivariate(defect),
        "base_numerator_xy_match": True,
        "common_numerator_sha256": hashlib.sha256(canonical_bytes(common)).hexdigest(),
        "arbitrary_a_b_identity_proved": True,
        "finite_polynomial_fitting_used": False,
        "solver_used": False,
    }


def pattern_id(pattern: tuple) -> str:
    return json.dumps(pattern, ensure_ascii=False, separators=(",", ":"))


def band_rule_catalog() -> dict:
    rows = []
    for pattern, (source, actual) in sorted(all_band_rules().items(),
                                            key=lambda item: pattern_id(item[0])):
        rows.append({"band": pattern_id(pattern), "family": pattern[0],
                     "kind": pattern[1], "t": pattern[2],
                     "independent_dimensions": len(source) - 3,
                     "source_coefficients": list(source),
                     "actual_coefficients": list(actual)})
    digest = hashlib.sha256(canonical_bytes(rows)).hexdigest()
    families = collections.Counter(row["family"] for row in rows)
    return {"rules": len(rows), "nonstar_actual_rules": len(ACTUAL_BAND_RULES),
            "family_rules": dict(sorted(families.items())),
            "rows": rows, "rows_sha256": digest,
            "coefficient_meaning": ("c0+ca*a+cb*b+sum(ci*pi), where pi are independent "
                                    "X,Y positions in key order")}


def record_band_certificate(m: int, key: tuple, b: int) -> dict:
    a, gamma = parameters(m, b)
    direct = record_certificate(m, key, b)
    pattern, independent = band_signature(key, a, b)
    source_coefficients = band_coefficients(pattern, "source")
    actual_coefficients = band_coefficients(pattern, "actual")
    source = evaluate_band(source_coefficients, a, b, independent)
    actual = evaluate_band(actual_coefficients, a, b, independent)
    require(source == direct["source_offset"],
            (m, key, b, "source band", source, direct))
    require(actual == direct["actual_offset"],
            (m, key, b, "actual band", actual, direct))
    require(source - actual == direct["depth_two_residual"] + direct["third_cycle_residual"],
            (m, key, b, "residual decomposition"))
    return {
        "key": record_key(key), "D": direct["D"], "j": direct["j"],
        "a": a, "b": b, "t": direct["t"], "band": pattern_id(pattern),
        "independent_XY_positions": list(independent),
        "source_coefficients": list(source_coefficients),
        "actual_coefficients": list(actual_coefficients),
        "source_offset": source, "actual_offset": actual,
        "source_x": gamma + source, "actual_x": gamma + actual,
        "depth_two_residual": direct["depth_two_residual"],
        "third_cycle_residual": direct["third_cycle_residual"],
        "direct_z3": direct["z3"],
    }


def actual_general_band_polynomial(m: int, b: int) -> collections.Counter:
    _, gamma = parameters(m, b)
    return counter((gamma + record["actual_offset"], 1)
                   for record in (record_band_certificate(m, key, b)
                                  for key in catalog(m)))


def cell_replay(m: int, b: int, include_records: bool = False) -> dict:
    a, gamma = parameters(m, b)
    source = collections.Counter()
    actual = collections.Counter()
    rows = []
    digest = hashlib.sha256()
    for key in catalog(m):
        certificate = record_band_certificate(m, key, b)
        source[certificate["source_x"]] += 1
        actual[certificate["actual_x"]] += 1
        compact = [certificate["key"], certificate["source_offset"],
                   certificate["actual_offset"]]
        update_digest(digest, compact)
        if include_records:
            rows.append(certificate)
    source = counter(source.items())
    actual = counter(actual.items())
    expected_source = source_polynomial(m, b)
    expected_actual = actual_coordinate_polynomial(m, b)
    require(source == expected_source, (m, b, "catalog source"))
    require(actual == expected_actual, (m, b, "external actual"))
    defect = difference(source, actual)
    require(not defect, (m, b, "general cell defect", defect))
    source_offsets = counter((exponent - gamma, coefficient)
                             for exponent, coefficient in source.items())
    actual_offsets = counter((exponent - gamma, coefficient)
                             for exponent, coefficient in actual.items())
    return {
        "m": m, "a": a, "b": b, "gamma": gamma, "records": catalog_size(m),
        "source_x": sparse(source), "actual_x": sparse(actual),
        "source_minus_actual_x": sparse(defect),
        "source_offsets": sparse(source_offsets), "actual_offsets": sparse(actual_offsets),
        "direct_coordinate_records_checked": catalog_size(m),
        "general_transport_proved_for_all_a_b_by_symbolic_certificate": True,
        "record_permutation_constructed": False,
        "records_sha256": digest.hexdigest(), "record_rows": rows,
    }


def build_analysis() -> dict:
    symbolic = symbolic_transport_certificate()
    band_catalog = band_rule_catalog()
    cells = [cell_replay(m, b, include_records=False)
             for m in REPLAY_ORDERS for b in range(1, m - 4)]
    records = sum(row["records"] for row in cells)
    require(len(cells) == 91 and records == 67340, (len(cells), records))
    require(all(not row["source_minus_actual_x"] for row in cells), "general replay defect")
    order_rows = []
    for m in REPLAY_ORDERS:
        group = [row for row in cells if row["m"] == m]
        first = group[0]
        require(all(row["source_offsets"] == first["source_offsets"] and
                    row["actual_offsets"] == first["actual_offsets"] for row in group),
                (m, "normalized b dependence"))
        order_rows.append({"m": m, "a": m - 4, "legal_b": list(range(1, m - 4)),
                           "coordinate_cells": len(group),
                           "records": sum(row["records"] for row in group),
                           "normalized_offset_histograms_b_independent": True,
                           "source_actual_defect_empty": True})
    return {
        "round": ROUND, "documentation_section": SECTION,
        "construction": "delta-four general-b band formulas and exact trivariate simplex-sum transport",
        "proof_scope": {
            "band_formulas": "176 source/actual bands, including 172 nonstar actual rules, cover the complete Section 272 catalog for every legal b",
            "symbolic_transport": "with y=x^a,z=x^b, N_X=b-1,N_Y=a-b-1, source and actual 355-term simplex sums have the same z-free 18-term numerator after clearing the common denominator",
            "proved": "T3_(m,m-4,b)=V3_(m,m-4,b)=x^(binomial(m,2)+2m-7+b)*P(x,x^(m-4))/Delta(x) for every m>=6 and 1<=b<m-4",
            "adjacent_b": "source and actual normalized offset generating functions are independent of b, hence both full polynomials satisfy multiplication by x when b increases by one",
            "not_proved": "delta>=5, arbitrary fixed inner pairs, T_(m,3)=Q_(m,3), candidate d=2 targets, a record-level general-b permutation, and an adjacent-b cycle basis remain unproved or unconstructed",
        },
        "band_rule_catalog": band_catalog,
        "symbolic_transport_certificate": symbolic,
        "coordinate_replay": {"orders": list(REPLAY_ORDERS), "order_rows": order_rows,
                              "cells": cells, "coordinate_cells": len(cells),
                              "coordinate_records": records,
                              "record_rows_retained": False},
        "summary": {
            "band_rules": band_catalog["rules"],
            "nonstar_actual_band_rules": band_catalog["nonstar_actual_rules"],
            "coordinate_cells": len(cells), "coordinate_records": records,
            "symbolic_rational_terms_per_side": symbolic["source_rational_terms"],
            "symbolic_common_numerator_terms": symbolic["source_numerator_terms"],
            "symbolic_difference_terms": len(symbolic["source_minus_actual_xyz_coefficients"]),
            "symbolic_nonzero_z_terms": (len(symbolic["source_nonzero_z_xyz_coefficients"])
                                         + len(symbolic["actual_nonzero_z_xyz_coefficients"])),
            "delta_four_base_band_formulas_all_orders_proved": True,
            "delta_four_general_band_formulas_all_orders_proved": True,
            "delta_four_b_one_transport_all_orders_proved": True,
            "delta_four_arbitrary_b_transport_all_orders_proved": True,
            "delta_four_actual_b_independence_all_orders_proved": True,
            "delta_four_adjacent_b_shift_all_orders_proved": True,
            "delta_four_short_common_Laurent_closed_form_proved": True,
            "delta_four_base_record_permutation_constructed": False,
            "delta_four_general_record_permutation_constructed": False,
            "delta_four_adjacent_b_cycle_basis_constructed": False,
            "extreme_delta_four_or_higher_transport_all_orders_proved": False,
            "arbitrary_delta_transport_all_orders_proved": False,
            "fixed_inner_pair_transport_all_orders_proved": False,
            "depth_three_source_transport_all_orders_proved": False,
            "candidate234A_depth_two_proved": False,
            "candidate234B_depth_two_proved": False,
            "candidate234_general_depth_proved": False,
            "arbitrary_k_kernel_formula_proved": False,
            "target_four_branch_recursion_proved": False,
            "general_marginal_proved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
            "finite_checks_are_not_arbitrary_order_proof": True,
            "arbitrary_order_proof_is_symbolic_identity": True,
            "reads_saved_target_to_construct": False,
            "solver_used_to_construct": False,
            "third_party_pdf_or_full_text_saved": False,
            "package_created": False, "branch01_touched": False,
            "previous_witness_overwritten": False, "force_used": False,
            "main_merged": False, "uploaded": False, "next_round_started": False,
        },
    }


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), (str(path), "noncanonical JSON"))
    require(saved == build_analysis(), (str(path), "fresh construction mismatch"))
    return {"verified": True, "round": ROUND, "documentation_section": SECTION,
            "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}


def write_new(analysis: dict, path: Path = DEFAULT_WITNESS) -> dict:
    require(not path.exists(), (str(path), "refuse to overwrite an existing witness"))
    raw = canonical_bytes(analysis)
    require(json.loads(raw) == analysis, "JSON round trip")
    path.write_bytes(raw)
    require(path.read_bytes() == raw, (str(path), "write mismatch"))
    return {"written": True, "path": str(path), "bytes": len(raw),
            "sha256": hashlib.sha256(raw).hexdigest()}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--write-new", action="store_true")
    args = parser.parse_args()
    require(not (args.verify and args.write_new), "choose at most one action")
    if args.verify:
        result = verify_witness()
        print(json.dumps(result, ensure_ascii=False, sort_keys=True))
        return
    analysis = build_analysis()
    if args.write_new:
        result = write_new(analysis)
        print(json.dumps(result, ensure_ascii=False, sort_keys=True))
        return
    sys.stdout.buffer.write(canonical_bytes(analysis))


if __name__ == "__main__":
    main()
