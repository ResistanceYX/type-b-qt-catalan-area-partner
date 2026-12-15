"""Independent round-265 verifier using only the Python standard library.

No project module is imported.  Dyck words, coordinates, U, the G triangle,
source sums, direct depth-three blocks, catalog coverage, and the explicit
base/step permutations are recomputed here.  The canonical object intentionally
has the same schema as the main construction for byte-for-byte comparison.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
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


def sparse(values: collections.Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def update_digest(digest, payload) -> None:
    digest.update(canonical_bytes(payload))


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


def components(word: str) -> int:
    return len(dyck_components(word))


@lru_cache(maxsize=None)
def ell_component_polynomial(n: int, c: int) -> tuple:
    require(type(n) is int and type(c) is int and n >= 0 and c >= 0, (n, c))
    if n == 0:
        return ((0, 1),) if c == 0 else ()
    if not 1 <= c <= n:
        return ()
    values = collections.Counter()
    for exponent, coefficient in ell_component_polynomial(n - 1, c - 1):
        values[exponent + n - c] += coefficient
    for exponent, coefficient in ell_component_polynomial(n, c + 1):
        values[exponent + 1] += coefficient
    return tuple(sorted((exponent, coefficient)
                        for exponent, coefficient in values.items() if coefficient))


def counter(rows=()) -> collections.Counter:
    answer = collections.Counter()
    for exponent, coefficient in rows:
        answer[exponent] += coefficient
    return collections.Counter({key: value for key, value in answer.items() if value})


def difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = counter(left.items())
    answer.subtract(right)
    return counter(answer.items())


def inner_pair_source_closed_form(m: int, a: int, b: int) -> collections.Counter:
    require(type(m) is int and type(a) is int and type(b) is int and
            m >= 0 and 1 <= b < a, (m, a, b))
    answer = collections.Counter()
    shift = m * (m - 1) // 2 + 2 * a + 1 + b
    for C in range(a + 1, m + 1):
        for defect, coefficient in ell_component_polynomial(m, C):
            for t in range(C - a):
                answer[shift - defect + t] += coefficient
    return counter(answer.items())


def inner_pair_source_direct(m: int, a: int, b: int) -> collections.Counter:
    require(type(m) is int and type(a) is int and type(b) is int and
            m >= 0 and 1 <= b < a, (m, a, b))
    answer = collections.Counter()
    for D in dyck_words(m):
        UD = statistics(D)["U"]
        for j in range(a + 1, components(D) + 1):
            answer[UD + j + a + b] += 1
    return counter(answer.items())


@lru_cache(maxsize=None)
def bounded_excess_source(m: int, delta: int, b: int) -> collections.Counter:
    require(type(m) is int and type(delta) is int and type(b) is int and
            m >= 3 and 1 <= delta <= m - 2 and 1 <= b < m - delta,
            (m, delta, b))
    answer = collections.Counter()
    shift = m * (m - 1) // 2 + 2 * m - 2 * delta + 1 + b
    for excess in range(delta):
        for defect, coefficient in ell_component_polynomial(m, m - excess):
            for t in range(delta - excess):
                answer[shift - defect + t] += coefficient
    return counter(answer.items())


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-three-delta-three-explicit-transport.json"
ROUND = 265
SECTION = 271
TRANSPORT_ORDERS = tuple(range(5, 36))
CATALOG_ORDERS = tuple(range(5, 13))
DIRECT_ORDERS = tuple(range(5, 11))


def parameters(m: int, b: int) -> tuple[int, int]:
    require(type(m) is int and m >= 5 and type(b) is int, (m, b))
    a = m - 3
    require(1 <= b < a, (m, b))
    gamma = m * (m - 1) // 2 + 2 * m - 5 + b
    return a, gamma


@lru_cache(maxsize=None)
def catalog(a: int) -> tuple[tuple, ...]:
    """Keys S_h, W_(h,s), and E_(s,t) for the full delta=3 catalog."""
    require(type(a) is int and a >= 2, a)
    stars = tuple(("S", h) for h in range(3))
    doubles = tuple(("W", h, s) for s in range(a + 2) for h in range(2))
    pairs = tuple(("E", s, t) for t in range(a + 2) for s in range(t + 1)
                  if (s, t) != (a + 1, a + 1))
    answer = stars + doubles + pairs
    require(len(answer) == (a + 3) * (a + 6) // 2, (a, len(answer)))
    require(len(set(answer)) == len(answer), a)
    return answer


@lru_cache(maxsize=None)
def catalog_set(a: int) -> frozenset:
    return frozenset(catalog(a))


def record_key(key: tuple) -> str:
    if key[0] == "S":
        return "S" + str(key[1])
    if key[0] == "W":
        return "W" + str(key[1]) + ":" + str(key[2])
    return "E" + str(key[1]) + "," + str(key[2])


def record_word(key: tuple, a: int) -> tuple[str, int]:
    """Return the source Dyck word and outer mark represented by a key."""
    require(key in catalog_set(a), (a, key))
    m = a + 3
    if key[0] == "S":
        return "10" * m, m - 2 + key[1]
    if key[0] == "W":
        h, s = key[1:]
        return "10" * s + "1100" + "10" * (m - s - 2), m - 2 + h
    s, t = key[1:]
    if t == a + 1:
        word = "10" * s + "111000" + "10" * (m - s - 3)
    elif s == t:
        word = "10" * s + "110100" + "10" * (m - s - 3)
    else:
        word = "".join("1100" if i in (s, t) else "10" for i in range(a + 1))
    return word, m - 2


def source_offset(key: tuple) -> int:
    if key[0] == "S":
        return key[1]
    if key[0] == "W":
        return -key[2] - 1 + key[1]
    return -key[1] - key[2] - 2


def actual_offset(key: tuple, a: int, b: int) -> int:
    require(key in catalog_set(a) and type(b) is int and 1 <= b < a, (a, b, key))
    if key[0] == "S":
        return (-2 * a, 1 - a - b, 2 - 2 * b)[key[1]]
    if key[0] == "W":
        h, s = key[1:]
        if h == 0:
            return -a - s if s < a else -a - 1 - s
        if s < b:
            return 2 - b - s
        if s < a:
            return 1 - b - s
        return -s - b
    s, t = key[1:]
    if t <= a:
        if t < a - 1:
            return -s - t + int(s < b) + int(t < b)
        if t == a - 1:
            return -s - a + 1
        return -s - a - 2 + int(s < b)
    if s < b:
        return -a + 2 - s
    if s < a:
        return -a - 1 - s
    return -2 * a - 3


def residual_formula(key: tuple, a: int, b: int) -> tuple[int, int]:
    require(key in catalog_set(a) and 1 <= b < a, (a, b, key))
    if key[0] == "S":
        h = key[1]
        return a * (2 - h), b * h
    if key[0] == "W":
        h, s = key[1:]
        if h == 0:
            return (a - 1 if s < a else a), 0
        return (-1 if s < a else 0), (b - 1 if s < b else b)
    s, t = key[1:]
    if t <= a:
        r2 = -2 if t < a else 0
        if t < a - 1:
            r3 = -int(s < b) - int(t < b)
        elif t == a - 1:
            r3 = 0
        else:
            r3 = -int(s < b)
        return r2, r3
    return (-2 if s < a else 0), (-3 if s < b else 0)


def source_exponent_formula(m: int, key: tuple, b: int) -> int:
    a, gamma = parameters(m, b)
    require(key in catalog_set(a), (m, key))
    return gamma + source_offset(key)


def actual_exponent_formula(m: int, key: tuple, b: int) -> int:
    a, gamma = parameters(m, b)
    return gamma + actual_offset(key, a, b)


def depth_two_residual_formula(m: int, key: tuple, b: int) -> int:
    a, _ = parameters(m, b)
    return residual_formula(key, a, b)[0]


def third_residual_formula(m: int, key: tuple, b: int) -> int:
    a, _ = parameters(m, b)
    return residual_formula(key, a, b)[1]


def direct_normal_form(D: str, j: int, a: int, b: int) -> dict:
    factors = dyck_components(D)
    require(type(j) is int and type(a) is int and type(b) is int and
            1 <= b < a < j <= len(factors), (D, j, a, b))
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
    UD, U2, U3 = statistics(D)["U"], statistics(z2)["U"], statistics(z3)["U"]
    return {"UD": UD, "U2": U2, "U3": U3, "z2": z2, "z3": z3,
            "residual": U2 + b - U3}


def record_certificate(m: int, key: tuple, b: int) -> dict:
    a, gamma = parameters(m, b)
    D, j = record_word(key, a)
    normal = direct_normal_form(D, j, a, b)
    source = normal["UD"] + j + a + b
    actual = normal["U3"]
    r2 = normal["UD"] + j + a - normal["U2"]
    r3 = normal["residual"]
    expected = (gamma + source_offset(key), gamma + actual_offset(key, a, b),
                *residual_formula(key, a, b))
    require((source, actual, r2, r3) == expected,
            (m, b, key, (source, actual, r2, r3), expected))
    require(source - actual == r2 + r3, (m, b, key, "residual decomposition"))
    return {"key": record_key(key), "D": D, "j": j, "a": a, "b": b,
            "z2": normal["z2"], "z3": normal["z3"],
            "source_x": source, "actual_x": actual,
            "source_minus_actual": source - actual,
            "depth_two_residual": r2, "third_cycle_residual": r3}


def closed_form_offset(a: int) -> collections.Counter:
    """L_a+T_a, independent of b, as a Laurent-polynomial coefficient counter."""
    require(type(a) is int and a >= 2, a)
    answer = collections.Counter({2: 1, 1: 1, 0: 2, -a - 2: 1})
    for k in range(1, a + 2):
        answer[-k] += 2
    for t in range(a + 2):
        for s in range(t + 1):
            if (s, t) != (a + 1, a + 1):
                answer[-s - t - 2] += 1
    return counter(answer.items())


def delta_three_closed_form(m: int, b: int) -> collections.Counter:
    a, gamma = parameters(m, b)
    return counter((gamma + exponent, coefficient)
                   for exponent, coefficient in closed_form_offset(a).items())


def source_polynomial(m: int, b: int) -> collections.Counter:
    a, gamma = parameters(m, b)
    return counter((gamma + source_offset(key), 1) for key in catalog(a))


def actual_polynomial(m: int, b: int) -> collections.Counter:
    a, gamma = parameters(m, b)
    return counter((gamma + actual_offset(key, a, b), 1) for key in catalog(a))


def require_bijection(permutation: dict, a: int) -> None:
    keys = catalog_set(a)
    require(set(permutation) == keys, (a, "permutation domain"))
    require(set(permutation.values()) == keys, (a, "permutation codomain"))
    require(len(permutation) == len(keys) and len(set(permutation.values())) == len(keys),
            (a, "not bijective"))


@lru_cache(maxsize=None)
def base_permutation(a: int) -> dict:
    """Source key -> actual key at b=1, preserving the offset exactly."""
    require(type(a) is int and a >= 2, a)
    permutation = {}
    # First consume every triangular source pair.  The remaining source and
    # actual keys are precisely the star/one-double part and the pair left edge.
    for r in range(a + 2):
        for u in range(r + 1):
            if (u, r) == (a + 1, a + 1):
                continue
            if r <= a - 3:
                target = ("E", u + 1, r + 1)
            elif r == a - 2:
                target = ("E", u + 1, a - 1)
            elif r == a - 1:
                target = ("W", 0, u + 1) if u < a - 1 else ("S", 0)
            elif r == a:
                if u < a - 1:
                    target = ("E", u + 1, a + 1)
                else:
                    target = ("W", 0, a) if u == a - 1 else ("W", 0, a + 1)
            else:
                target = ("E", u + 1, a) if u < a else ("E", a, a + 1)
            permutation[("E", u, r)] = target
    permutation.update({("S", 2): ("E", 0, 0),
                        ("S", 1): ("W", 1, 0),
                        ("S", 0): ("S", 2)})
    if a == 2:
        permutation.update({
            ("W", 1, 0): ("E", 0, 3),
            ("W", 1, 1): ("W", 1, 1),
            ("W", 0, 0): ("E", 0, 1),
            ("W", 1, 2): ("S", 1),
            ("W", 0, 1): ("W", 0, 0),
            ("W", 1, 3): ("E", 0, 2),
            ("W", 0, 2): ("W", 1, 2),
            ("W", 0, 3): ("W", 1, 3),
        })
    else:
        permutation[("W", 1, 0)] = ("E", 0, 1)
        for k in range(1, a):
            permutation[("W", 1, k)] = ("W", 1, k)
            if k <= a - 3:
                target = ("E", 0, k + 1)
            elif k == a - 2:
                target = ("E", 0, a + 1)
            else:
                target = ("E", 0, a - 1)
            permutation[("W", 0, k - 1)] = target
        permutation.update({
            ("W", 1, a): ("S", 1),
            ("W", 0, a - 1): ("W", 0, 0),
            ("W", 1, a + 1): ("E", 0, a),
            ("W", 0, a): ("W", 1, a),
            ("W", 0, a + 1): ("W", 1, a + 1),
        })
    require_bijection(permutation, a)
    for source, actual in permutation.items():
        require(source_offset(source) == actual_offset(actual, a, 1),
                (a, "base", source, actual,
                 source_offset(source), actual_offset(actual, a, 1)))
    return permutation


@lru_cache(maxsize=None)
def step_permutation(a: int, b: int) -> dict:
    """Old actual key at b -> new actual key at b+1 with the same offset."""
    require(type(a) is int and type(b) is int and a >= 3 and 1 <= b < a - 1,
            (a, b))
    permutation = {key: key for key in catalog(a)}
    for s in range(b):
        permutation[("W", 1, s)] = ("E", s, b)
        permutation[("E", s, b)] = ("W", 1, s)
    permutation[("S", 2)] = ("E", b, b)
    permutation[("E", b, b)] = ("S", 2)
    for t in range(b + 1, a - 1):
        permutation[("W", 1, t)] = ("E", b, t)
        permutation[("E", b, t)] = ("W", 1, t)
    permutation[("W", 1, a + 1)] = ("E", b, a)
    permutation[("E", b, a)] = ("W", 1, a + 1)
    # The remaining four values form one cycle, not four independent swaps.
    permutation[("W", 1, a - 1)] = ("E", b, a + 1)
    permutation[("S", 1)] = ("W", 1, a - 1)
    permutation[("W", 1, a)] = ("S", 1)
    permutation[("E", b, a + 1)] = ("W", 1, a)
    require_bijection(permutation, a)
    for old, new in permutation.items():
        require(actual_offset(old, a, b) == actual_offset(new, a, b + 1),
                (a, b, "step", old, new,
                 actual_offset(old, a, b), actual_offset(new, a, b + 1)))
    return permutation


def transport_permutation(a: int, b: int) -> dict:
    require(type(a) is int and type(b) is int and a >= 2 and 1 <= b < a,
            (a, b))
    permutation = base_permutation(a)
    for old_b in range(1, b):
        step = step_permutation(a, old_b)
        permutation = {source: step[actual] for source, actual in permutation.items()}
    require_bijection(permutation, a)
    for source, actual in permutation.items():
        require(source_offset(source) == actual_offset(actual, a, b),
                (a, b, "composite", source, actual))
    return permutation


def permutation_rows(permutation: dict, a: int, b: int, mode: str) -> list[dict]:
    rows = []
    if mode == "step":
        ordered = sorted(permutation, key=record_key)
        for old in ordered:
            new = permutation[old]
            rows.append({"old_key": record_key(old), "new_key": record_key(new),
                         "old_actual_offset": actual_offset(old, a, b),
                         "new_actual_offset": actual_offset(new, a, b + 1)})
    else:
        ordered = sorted(permutation, key=record_key)
        for source in ordered:
            actual = permutation[source]
            rows.append({"source_key": record_key(source), "actual_key": record_key(actual),
                         "source_offset": source_offset(source),
                         "actual_offset": actual_offset(actual, a, b)})
    return rows


@lru_cache(maxsize=None)
def base_certificate(a: int) -> dict:
    permutation = base_permutation(a)
    rows = permutation_rows(permutation, a, 1, "base")
    digest = hashlib.sha256()
    for row in rows:
        require(row["source_offset"] == row["actual_offset"], (a, row))
        update_digest(digest, row)
    return {"m": a + 3, "a": a, "records": len(rows),
            "bijective": True, "offset_preserving": True,
            "permutation_sha256": digest.hexdigest()}


@lru_cache(maxsize=None)
def step_certificate(a: int, b: int) -> dict:
    permutation = step_permutation(a, b)
    rows = permutation_rows(permutation, a, b, "step")
    digest = hashlib.sha256()
    for row in rows:
        require(row["old_actual_offset"] == row["new_actual_offset"], (a, b, row))
        update_digest(digest, row)
    return {"m": a + 3, "a": a, "b": b, "next_b": b + 1,
            "records": len(rows), "bijective": True, "offset_preserving": True,
            "permutation_sha256": digest.hexdigest()}


def cell_replay(m: int, b: int, permutation: dict | None = None,
                include_records: bool = False) -> dict:
    a, gamma = parameters(m, b)
    if permutation is None:
        permutation = transport_permutation(a, b)
    require_bijection(permutation, a)
    source, actual = collections.Counter(), collections.Counter()
    residuals, depth_two_residuals, third_cycle_residuals = (collections.Counter()
                                                               for _ in range(3))
    pair_digest, record_digest = hashlib.sha256(), hashlib.sha256()
    record_rows = []
    for source_key in sorted(permutation, key=record_key):
        actual_key = permutation[source_key]
        source_value = gamma + source_offset(source_key)
        actual_value = gamma + actual_offset(actual_key, a, b)
        require(source_value == actual_value,
                (m, b, "transport", source_key, actual_key, source_value, actual_value))
        source[source_value] += 1
        actual[actual_value] += 1
        pair_row = {"source_key": record_key(source_key),
                    "actual_key": record_key(actual_key),
                    "source_offset": source_offset(source_key),
                    "actual_offset": actual_offset(actual_key, a, b),
                    "source_x": source_value, "actual_x": actual_value}
        update_digest(pair_digest, pair_row)
        if include_records:
            D, j = record_word(actual_key, a)
            normal = direct_normal_form(D, j, a, b)
            require(normal["U3"] == actual_value,
                    (m, b, actual_key, normal["U3"], actual_value))
            pair_row.update({"D": D, "j": j, "z2": normal["z2"], "z3": normal["z3"]})
            record_rows.append(pair_row)
    for key in sorted(catalog(a), key=record_key):
        source_value = source_offset(key)
        actual_value = actual_offset(key, a, b)
        r2, r3 = residual_formula(key, a, b)
        require(source_value - actual_value == r2 + r3,
                (m, b, key, "residual", source_value, actual_value, r2, r3))
        residuals[r2 + r3] += 1
        depth_two_residuals[r2] += 1
        third_cycle_residuals[r3] += 1
        update_digest(record_digest, {"key": record_key(key),
                                      "source_offset": source_value,
                                      "actual_offset": actual_value,
                                      "depth_two_residual": r2,
                                      "third_cycle_residual": r3})
    source, actual = counter(source.items()), counter(actual.items())
    closed = delta_three_closed_form(m, b)
    bounded = bounded_excess_source(m, 3, b)
    gaussian = inner_pair_source_closed_form(m, a, b)
    require(source == actual == closed == bounded == gaussian,
            (m, b, "five-way polynomial comparison"))
    answer = {
        "m": m, "delta": 3, "a": a, "b": b, "records": len(catalog(a)),
        "source_x": sparse(source), "actual_x": sparse(actual),
        "closed_form_x": sparse(closed), "bounded_excess_source_x": sparse(bounded),
        "G_source_x": sparse(gaussian),
        "source_minus_actual_x": sparse(difference(source, actual)),
        "residual_histogram": sparse(residuals),
        "depth_two_residual_histogram": sparse(depth_two_residuals),
        "third_cycle_residual_histogram": sparse(third_cycle_residuals),
        "residual_decomposition_verified": True,
        "explicit_record_permutation_verified": True,
        "permutation_steps_composed": b - 1,
        "records_sha256": record_digest.hexdigest(),
        "transport_permutation_sha256": pair_digest.hexdigest(),
    }
    if include_records:
        answer["record_rows"] = record_rows
    return answer


@lru_cache(maxsize=None)
def order_replay(m: int) -> tuple:
    require(type(m) is int and m >= 5, m)
    a = m - 3
    permutation = base_permutation(a)
    base = base_certificate(a)
    cells, steps = [], []
    for b in range(1, a):
        if b > 1:
            steps.append(step_certificate(a, b - 1))
            step = step_permutation(a, b - 1)
            permutation = {source: step[actual] for source, actual in permutation.items()}
        cells.append(cell_replay(m, b, permutation))
    return tuple(cells), base, tuple(steps)


def source_replay() -> dict:
    rows = []
    digest = hashlib.sha256()
    for m in DIRECT_ORDERS:
        a = m - 3
        for b in range(1, a):
            direct = inner_pair_source_direct(m, a, b)
            bounded = bounded_excess_source(m, 3, b)
            gaussian = inner_pair_source_closed_form(m, a, b)
            closed = delta_three_closed_form(m, b)
            catalog_source = source_polynomial(m, b)
            require(direct == bounded == gaussian == closed == catalog_source,
                    (m, b, "source replay"))
            row = {"m": m, "a": a, "b": b, "records": sum(direct.values()),
                   "source_direct_x": sparse(direct),
                   "bounded_excess_x": sparse(bounded), "G_closed_x": sparse(gaussian),
                   "triangular_closed_x": sparse(closed),
                   "direct_minus_closed_x": sparse(difference(direct, closed))}
            update_digest(digest, row)
            rows.append(row)
    require(len(rows) == 21 and sum(row["records"] for row in rows) == 1015,
            "source replay totals")
    return {"orders": list(DIRECT_ORDERS), "cells": len(rows),
            "records": sum(row["records"] for row in rows), "rows": rows,
            "rows_sha256": digest.hexdigest()}


def catalog_coverage_replay() -> dict:
    rows = []
    digest = hashlib.sha256()
    for m in CATALOG_ORDERS:
        a = m - 3
        direct = {(D, j) for D in dyck_words(m)
                  for j in range(a + 1, components(D) + 1)}
        represented = {record_word(key, a) for key in catalog(a)}
        require(direct == represented and len(catalog(a)) == len(direct),
                (m, len(direct), len(represented), len(catalog(a))))
        row = {"m": m, "a": a, "legal_D_j_pairs": len(direct),
               "catalog_D_j_pairs": len(represented), "exact_coverage": True,
               "pairs": sorted([D, j] for D, j in sorted(direct))}
        update_digest(digest, row)
        rows.append(row)
    require(sum(row["legal_D_j_pairs"] for row in rows) == 412,
            "catalog coverage total")
    return {"orders": list(CATALOG_ORDERS), "rows": rows,
            "legal_D_j_pairs": sum(row["legal_D_j_pairs"] for row in rows),
            "rows_sha256": digest.hexdigest()}


def direct_coordinate_replay() -> dict:
    rows = []
    total = 0
    for m in DIRECT_ORDERS:
        a = m - 3
        digest = hashlib.sha256()
        records = 0
        for b in range(1, a):
            for key in catalog(a):
                certificate = record_certificate(m, key, b)
                update_digest(digest, certificate)
                records += 1
        rows.append({"m": m, "a": a, "cells": a - 1, "records": records,
                     "source_actual_residual_formulas_verified": True,
                     "records_sha256": digest.hexdigest()})
        total += records
    require(total == 1015, total)
    return {"orders": list(DIRECT_ORDERS), "cells": sum(row["cells"] for row in rows),
            "records": total, "rows": rows}


def explicit_examples() -> dict:
    smallest = cell_replay(5, 1, include_records=True)
    largest_b = cell_replay(7, 3, include_records=True)
    require(smallest["records"] == 20 and largest_b["records"] == 35,
            "explicit example sizes")
    require([exponent for exponent, _ in smallest["source_x"]] == list(range(9, 19)),
            smallest["source_x"])
    first_step_rows = permutation_rows(step_permutation(3, 1), 3, 1, "step")
    require(len(first_step_rows) == 27, len(first_step_rows))
    return {"smallest_delta_three_cell": smallest,
            "largest_b_m_seven_cell": largest_b,
            "first_b_step": {"m": 6, "a": 3, "b": 1, "next_b": 2,
                             "rows": first_step_rows,
                             "certificate": step_certificate(3, 1)},
            "base_a_two_has_dedicated_left_edge_permutation": True}


def build_analysis() -> dict:
    cells, order_rows, base_rows, step_rows = [], [], [], []
    for m in TRANSPORT_ORDERS:
        order_cells, base, steps = order_replay(m)
        cells.extend(order_cells)
        base_rows.append(base)
        step_rows.extend(steps)
        order_rows.append({"m": m, "cells": len(order_cells),
                           "records": sum(row["records"] for row in order_cells),
                           "all_source_actual_defects_empty":
                               all(not row["source_minus_actual_x"] for row in order_cells)})
    totals = {"transport_cells": len(cells),
              "transport_records": sum(row["records"] for row in cells),
              "base_orders": len(base_rows),
              "base_records": sum(row["records"] for row in base_rows),
              "step_rows": len(step_rows),
              "step_records": sum(row["records"] for row in step_rows)}
    require(totals == {"transport_cells": 496, "transport_records": 187240,
                       "base_orders": 31, "base_records": 8370,
                       "step_rows": 465, "step_records": 178870}, totals)
    require(all(not row["source_minus_actual_x"] for row in cells), "transport defects")
    source = source_replay()
    coverage = catalog_coverage_replay()
    direct = direct_coordinate_replay()
    return {
        "round": ROUND, "documentation_section": SECTION,
        "construction": "triangular delta=3 catalog with explicit base and adjacent-b record permutations",
        "proof_scope": {
            "catalog": "S_h, W_(h,s), and triangular E_(s,t) give every legal delta=3 source record exactly once",
            "common_value": "x^gamma(L_a+T_a), gamma=binom(m,2)+2m-5+b, a=m-3, with L_a=x^2+x+2+2sum_(1<=k<=a+1)x^-k+x^(-a-2) and T_a=x^-2 sum_(0<=s<=t<=a+1,(s,t)!=(a+1,a+1))x^(-s-t)",
            "base": "an explicit source-to-actual bijection at b=1 preserves every offset",
            "step": "an explicit actual-to-actual bijection from b to b+1 preserves every offset; composition proves every legal b",
            "residuals": "every catalog key has a closed r2,r3 table and source_offset-actual_offset=r2+r3",
            "not_proved": "delta>=4, arbitrary fixed inner pairs, T_(m,3)=Q_(m,3), and the d=2 candidate targets remain unproved",
        },
        "transport_replay": {"orders": list(TRANSPORT_ORDERS), "order_rows": order_rows,
                             "totals": totals, "cells": cells},
        "base_permutation_replay": {"orders": list(TRANSPORT_ORDERS), "rows": base_rows,
                                    "records": totals["base_records"]},
        "step_permutation_replay": {"rows": step_rows, "records": totals["step_records"]},
        "source_replay": source,
        "catalog_coverage": coverage,
        "direct_coordinate_replay": direct,
        "explicit_examples": explicit_examples(),
        "summary": {
            **totals,
            "source_cells_checked": source["cells"],
            "source_records_checked": source["records"],
            "catalog_D_j_pairs_checked": coverage["legal_D_j_pairs"],
            "direct_coordinate_cells_checked": direct["cells"],
            "direct_coordinate_records_checked": direct["records"],
            "delta_three_catalog_all_orders_proved": True,
            "delta_three_source_actual_transport_all_orders_proved": True,
            "delta_three_explicit_record_permutation_all_orders_proved": True,
            "delta_three_residual_table_all_orders_proved": True,
            "extreme_delta_one_through_three_transport_all_orders_proved": True,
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
