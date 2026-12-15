"""Independent round-251 actual-closure verifier; no project imports."""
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-component-defect-three-actual.json"
ROUND = 251
SECTION = 257
ALGEBRA_ORDERS = tuple(range(2, 33))
DETAILED_ORDERS = tuple(range(2, 11))
ACTUAL_ORDERS = tuple(range(5, 13))
RESIDUAL_ORDERS = tuple(range(5, 19))
GROUPS = ("X", "Y", "Z", "U", "V")
PRIMITIVE_4 = ("11010100", "11011000", "11100100", "11101000", "11110000")
PRIMITIVE_WEIGHT = dict(zip(PRIMITIVE_4, (3, 3, 3, 3, 2)))



# Independent utility: VerificationError
class VerificationError(ValueError):
    pass


# Independent utility: require
def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


# Independent utility: canonical_bytes
def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


# Independent utility: sparse
def sparse(counter: collections.Counter) -> list[list[int]]:
    return [[key, counter[key]] for key in sorted(counter) if counter[key]]


# Independent utility: update_digest
def update_digest(digest, payload) -> None:
    digest.update(canonical_bytes(payload))


# Independent utility: words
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


# Independent utility: heights
@lru_cache(maxsize=None)
def heights(word: str) -> tuple[int, ...]:
    values = [0]
    for bit in word:
        values.append(values[-1] + (1 if bit == "1" else -1))
    return tuple(values)


# Independent utility: depth
@lru_cache(maxsize=None)
def depth(word: str) -> int:
    return -min(heights(word))


# Independent utility: b_values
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


# Independent utility: statistics
@lru_cache(maxsize=None)
def statistics(word: str) -> dict:
    b = b_values(word)
    dinv = sum(b[i] - b[j] in (0, 1)
               for i in range(len(b)) for j in range(i + 1, len(b)))
    minus = sum(1 - 2 * value for value in b if value <= 0)
    return {"dinv1": dinv, "A_minus": minus, "U": dinv + minus}


# Independent utility: dyck_words
@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple[str, ...]:
    """Independent generation: filter and sort all balanced words."""
    require(type(n) is int and n >= 0, n)
    return tuple(sorted(word for word in words(n) if depth(word) == 0))


# Independent utility: zero_cuts
@lru_cache(maxsize=None)
def zero_cuts(word: str) -> tuple[int, ...]:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


# Independent utility: dyck_components
@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple[str, ...]:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


# Independent utility: components
def components(word: str) -> int:
    return len(dyck_components(word))


# Independent utility: raney_depth_one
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


# Independent utility: primitive_cycle
def primitive_cycle(word: str, j: int) -> str:
    factors = dyck_components(word)
    require(type(j) is int and 1 <= j <= len(factors), (word, j))
    inside = factors[j - 1][1:-1]
    return "".join(factors[j:]) + "0" + "".join(factors[:j - 1]) + "1" + inside


# Independent utility: primitive_cycle_inverse
def primitive_cycle_inverse(word: str) -> tuple[str, int]:
    R, L, B = raney_depth_one(word)
    dyck = L + "1" + B + "0" + R
    j = components(L) + 1
    require(primitive_cycle(dyck, j) == word, (word, dyck, j))
    return dyck, j


# Independent utility: raney_rebuild_depth_two
def raney_rebuild_depth_two(factors) -> str:
    factors = tuple(factors)
    require(len(factors) == 5, factors)
    require(all(depth(factor) == 0 for factor in factors), factors)
    R, S, P, A, B = factors
    return R + "0" + S + "0" + P + "1" + A + "1" + B


# Independent utility: raney_depth_two
def raney_depth_two(word: str) -> tuple[str, str, str, str, str]:
    """Canonical first-descent/last-ascent factors R,S,P,A,B."""
    require(depth(word) == 2, word)
    h = heights(word)
    cuts = [h.index(-k) - 1 for k in (1, 2)]
    for k in (2, 1):
        cuts.append(max(
            i for i, bit in enumerate(word)
            if bit == "1" and h[i] == -k and h[i + 1] == -k + 1
        ))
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


# Independent utility: central_parts
def central_parts(word: str, a: int) -> tuple[str, str, str]:
    """Write a Dyck word as P(1 A 0)S with c(P)=a-1."""
    factors = dyck_components(word)
    require(type(a) is int and 1 <= a <= len(factors), (word, a))
    return (
        "".join(factors[:a - 1]),
        factors[a - 1][1:-1],
        "".join(factors[a:]),
    )


# Independent utility: nested_cycle
def nested_cycle(word: str, j: int, a: int) -> str:
    """Psi^(2)(D,j,a)=R 0 Psi(L,a) 1 B, with Psi(D,j)=R0L1B."""
    c = components(word)
    require(type(j) is int and type(a) is int and 1 <= a < j <= c,
            (word, j, a, c))
    z = primitive_cycle(word, j)
    R, L, B = raney_depth_one(z)
    image = R + "0" + primitive_cycle(L, a) + "1" + B
    require(depth(image) == 2, (word, j, a, image))
    return image


# Independent utility: nested_cycle_inverse
def nested_cycle_inverse(word: str) -> tuple[str, int, int]:
    """Recover (D,j,a) directly from the five depth-two Raney factors."""
    R, S, P, A, B = raney_depth_two(word)
    L = P + "1" + A + "0" + S
    z = R + "0" + L + "1" + B
    dyck, j = primitive_cycle_inverse(z)
    a = components(P) + 1
    require(1 <= a < j <= components(dyck), (word, dyck, j, a))
    require(nested_cycle(dyck, j, a) == word, (word, dyck, j, a))
    return dyck, j, a


# Independent utility: coordinate_residual
def coordinate_residual(word: str, j: int, a: int) -> dict:
    """Specialize the general Gamma residual to a depth-one source."""
    z = primitive_cycle(word, j)
    R, L, B = raney_depth_one(z)
    P, A, S = central_parts(L, a)
    r = b_values(R)
    p = b_values(P)
    interior = b_values(A)
    rho = (0,) + b_values(B)

    def N(sequence, value):
        return sequence.count(value)

    D_L = (
        sum(N(r, t - 2) - N(r, t) for t in p)
        + sum(N(r, t - 1) - N(r, t + 1) for t in interior)
        + N(r, -1) - N(r, 1)
    )
    D_R = (
        sum(N(rho, t - 3) - N(rho, t - 1) for t in p)
        + sum(N(rho, t - 2) - N(rho, t) for t in interior)
        + N(rho, -2) - N(rho, 0)
    )
    H = 2 * N(p, 1) + N(p, 2) + N(interior, 1) + 2
    residual = a - D_L - D_R - H
    return {
        "R": R, "S": S, "P": P, "A": A, "B": B,
        "D_L": D_L, "D_R": D_R, "H": H,
        "residual": residual,
    }


# Independent utility: nested_certificate
def nested_certificate(word: str, j: int, a: int) -> dict:
    source_U = statistics(word)["U"]
    z = primitive_cycle(word, j)
    image = nested_cycle(word, j, a)
    require(nested_cycle_inverse(image) == (word, j, a), (word, j, a, image))
    row = coordinate_residual(word, j, a)
    image_U = statistics(image)["U"]
    target = source_U + j + a
    require(target - image_U == row["residual"],
            (word, j, a, target, image_U, row))
    return {
        "D": word, "j": j, "a": a, "z": z, "y": image,
        "R": row["R"], "S": row["S"], "P": row["P"],
        "A": row["A"], "B": row["B"],
        "D_U": source_U, "target_exponent": target, "image_U": image_U,
        "D_L": row["D_L"], "D_R": row["D_R"], "H": row["H"],
        "residual": row["residual"],
    }


# Independent utility: add_term
def add_term(counter: collections.Counter, exponent: int, value: int = 1) -> None:
    counter[exponent] += value


# Independent utility: clean_counter
def clean_counter(counter: collections.Counter) -> collections.Counter:
    return collections.Counter({key: value for key, value in counter.items() if value})


# Independent utility: shifted
def shifted(counter: collections.Counter, amount: int) -> collections.Counter:
    return collections.Counter({key + amount: value for key, value in counter.items()})


# Independent utility: convolve
def convolve(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter()
    for a, u in left.items():
        for b, v in right.items():
            add_term(answer, a + b, u * v)
    return clean_counter(answer)


# Independent utility: q_integer
def q_integer(n: int, step: int = 1) -> collections.Counter:
    require(type(n) is int and n >= 0 and type(step) is int and step >= 1, (n, step))
    return collections.Counter({step * i: 1 for i in range(n)})


# Independent utility: gaussian
@lru_cache(maxsize=None)
def gaussian(N: int, k: int) -> collections.Counter:
    """{N choose k}_q by partitions in a k by N-k box; zero if k>N."""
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


# Independent utility: source_orbits
@lru_cache(maxsize=None)
def source_orbits(m: int) -> tuple[tuple[str, object, int, str], ...]:
    """The fourteen families with c(D)>=m-3, tagged by C_m-U(D)."""
    require(type(m) is int and m >= 4, m)
    C = m * (m - 1) // 2
    answer: list[tuple[str, object, int, str]] = [("star", 0, 0, "10" * m)]
    answer += [
        ("single_1100", t, t, "10" * (t - 1) + "1100" + "10" * (m - 1 - t))
        for t in range(1, m)
    ]
    answer += [
        ("single_110100", s, 2 * s, "10" * (s - 1) + "110100" + "10" * (m - 2 - s))
        for s in range(1, m - 1)
    ]
    answer += [
        ("single_111000", s, m - 1 + s,
         "10" * (s - 1) + "111000" + "10" * (m - 2 - s))
        for s in range(1, m - 1)
    ]
    for p in range(1, m - 1):
        for q in range(p + 1, m - 1):
            word = "10" * (p - 1) + "1100" + "10" * (q - p - 1) + "1100" + "10" * (m - 2 - q)
            answer.append(("double_1100", (p, q), p + q, word))

    n = m - 3
    for index, primitive in enumerate(PRIMITIVE_4):
        for s in range(1, n + 1):
            word = "10" * (s - 1) + primitive + "10" * (n - s)
            if index == 0:
                ell = 3 * s
            elif index == 1:
                ell = m + 2 * s - 1
            elif index == 2:
                ell = m + 2 * s - 2
            elif index == 3:
                ell = 2 * m + s - 4
            else:
                ell = 2 * m + s - 3
            answer.append(("single_" + primitive, s, ell, word))

    for u in range(1, n + 1):
        for v in range(1, n + 1):
            if u == v:
                continue
            factors = ["10"] * n
            factors[u - 1] = "110100"
            factors[v - 1] = "1100"
            answer.append(("mixed_110100_1100", (u, v), 2 * u + v, "".join(factors)))

    for p in range(1, n + 1):
        for q in range(p + 1, n + 1):
            factors = ["10"] * n
            factors[p - 1] = "1100"
            factors[q - 1] = "111000"
            answer.append(("ordered_1100_111000", (p, q), m + p + q - 1, "".join(factors)))
            factors = ["10"] * n
            factors[p - 1] = "111000"
            factors[q - 1] = "1100"
            answer.append(("ordered_111000_1100", (p, q), m + p + q - 2, "".join(factors)))

    for p in range(1, n + 1):
        for q in range(p + 1, n + 1):
            for r in range(q + 1, n + 1):
                factors = ["10"] * n
                for position in (p, q, r):
                    factors[position - 1] = "1100"
                answer.append(("triple_1100", (p, q, r), p + q + r, "".join(factors)))

    expected = m * (m - 1) * (m + 4) // 6 - 2
    require(len(answer) == expected, (m, len(answer), expected))
    seen = set()
    for family, position, ell, word in answer:
        require(len(word) == 2 * m and word not in seen, (m, family, position, word))
        seen.add(word)
        require(components(word) >= m - 3, (m, family, position))
        require(statistics(word)["U"] == C - ell, (m, family, position, ell, statistics(word)))
    return tuple(answer)


# Independent utility: raw_source_defect_polynomial
def raw_source_defect_polynomial(m: int) -> collections.Counter:
    answer = collections.Counter()
    for _, _, ell, _ in source_orbits(m):
        add_term(answer, ell)
    return answer


# Independent utility: closed_defect_polynomial
def closed_defect_polynomial(m: int) -> collections.Counter:
    require(type(m) is int and m >= 4, m)
    answer = collections.Counter(gaussian(m + 1, 3))
    answer.update(shifted(gaussian(m, 2), m - 1))
    add_term(answer, 3 * m - 6, -1)
    add_term(answer, 3 * m - 5, -1)
    return clean_counter(answer)


# Independent utility: closed_slice
def closed_slice(m: int, a: int) -> collections.Counter:
    j = m - 3
    require(type(m) is int and m >= 5 and type(a) is int and 1 <= a < j, (m, a))
    base = m * (m - 1) // 2 + j
    answer = collections.Counter()
    for ell, coefficient in closed_defect_polynomial(m).items():
        add_term(answer, base + a - ell, coefficient)
    return clean_counter(answer)


# Independent utility: json_position
def json_position(position):
    return list(position) if isinstance(position, tuple) else position


# Round-251 construction: orbit_residual
def orbit_residual(family: str, position, n: int, a: int) -> int:
    """Exact round-251 residual table, algebraically extended to a=0."""
    require(type(n) is int and n >= 2 and type(a) is int and 0 <= a < n,
            (family, position, n, a))

    def marked(value: int) -> int:
        return int(value <= a)

    if family == "star":
        return 3 * a
    if family == "single_1100":
        return 2 * a - marked(position)
    if family == "single_110100":
        return a - 2 * marked(position)
    if family == "single_111000":
        return a - 3 * marked(position)
    if family == "double_1100":
        p, q = position
        return a - marked(q) - marked(p) * int(q < n)
    if family.startswith("single_") and family[7:] in PRIMITIVE_WEIGHT:
        return -PRIMITIVE_WEIGHT[family[7:]] * marked(position)
    if family == "mixed_110100_1100":
        u, v = position
        return (-2 * marked(u) - marked(v)
                + 2 * int(v == n) * marked(u)
                + 2 * int(u == n) * marked(v))
    if family in ("ordered_1100_111000", "ordered_111000_1100"):
        p, q = position
        first, second = ((1, 2) if family == "ordered_1100_111000" else (2, 1))
        return (-first * marked(p) - second * marked(q)
                + int(q == n) * marked(p))
    require(family == "triple_1100", family)
    p, q, r = position
    return (-marked(p) - marked(q) - marked(r)
            + int(r == n) * (marked(p) + marked(q)))


# Round-251 construction: orbit_group
def orbit_group(family: str) -> str:
    if family in ("star", "single_1100"):
        return "X"
    if family in ("single_110100", "single_11010100", "mixed_110100_1100"):
        return "Y"
    if family in ("single_111000", "single_11011000", "single_11100100"):
        return "Z"
    if family in ("single_11101000", "single_11110000"):
        return "U"
    require(family in ("double_1100", "ordered_1100_111000",
                       "ordered_111000_1100", "triple_1100"), family)
    return "V"


# Round-251 construction: cut_blocks
def cut_blocks(n: int, a: int) -> dict[str, collections.Counter]:
    """Construct X,Y,Z,U,V only from the orbit and residual tables."""
    require(type(n) is int and n >= 2 and type(a) is int and 0 <= a < n, (n, a))
    answer = {name: collections.Counter() for name in GROUPS}
    for family, position, ell, _ in source_orbits(n + 3):
        h = ell + orbit_residual(family, position, n, a)
        require(h >= 0, (n, a, family, position, h))
        add_term(answer[orbit_group(family)], h)
    return answer


# Round-251 construction: signed_difference
def signed_difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    answer.subtract(right)
    return clean_counter(answer)


# Round-251 construction: total_polynomial
def total_polynomial(blocks: dict[str, collections.Counter]) -> collections.Counter:
    require(tuple(blocks) == GROUPS, tuple(blocks))
    answer = collections.Counter()
    for name in GROUPS:
        answer.update(blocks[name])
    return clean_counter(answer)


# Round-251 construction: multiply
def multiply(*polynomials: collections.Counter) -> collections.Counter:
    answer = collections.Counter({0: 1})
    for polynomial in polynomials:
        answer = convolve(answer, polynomial)
    return answer


# Round-251 construction: negate
def negate(polynomial: collections.Counter) -> collections.Counter:
    return collections.Counter({key: -value for key, value in polynomial.items() if value})


# Round-251 construction: combine
def combine(*polynomials: collections.Counter) -> collections.Counter:
    """Signed addition; Counter's '+' operator would discard negative terms."""
    answer = collections.Counter()
    for polynomial in polynomials:
        answer.update(polynomial)
    return clean_counter(answer)


# Round-251 construction: telescope_quotients
def telescope_quotients(n: int, a: int) -> dict[str, collections.Counter]:
    """Q with block(n,a+1)-block(n,a)=(q-1)Q, for 0<=a<n-1."""
    require(type(n) is int and n >= 2 and type(a) is int and 0 <= a < n - 1,
            (n, a))
    X = shifted(multiply(q_integer(2), q_integer(n + 3)), 2 * a)
    Y = combine(
        shifted(q_integer(3), 2 * n + a),
        negate(shifted(multiply(q_integer(2), q_integer(n)), 2 * a)),
    )
    cube = multiply(q_integer(2), q_integer(2), q_integer(2))
    Z = combine(
        shifted(q_integer(a), n + a),
        shifted(q_integer(n - a), n + 2 * a + 4),
        negate(shifted(cube, n + 2 * a)),
    )
    U = negate(shifted(collections.Counter({0: 1, 1: 1, 2: 2, 3: 1}), 2 * n + a))
    V = combine(
        negate(shifted(q_integer(a), n + a)),
        shifted(q_integer(2), n + 2 * a + 1),
        negate(shifted(q_integer(n - a - 2), n + 2 * a + 4)),
    )
    answer = {"X": X, "Y": Y, "Z": Z, "U": clean_counter(U), "V": V}
    require(combine(*answer.values()) == {},
            (n, a, "five telescope quotients must sum to zero"))
    return answer


# Round-251 construction: divide_by_q_minus_one
def divide_by_q_minus_one(polynomial: collections.Counter) -> collections.Counter:
    """Exact synthetic division, including signed intermediate polynomials."""
    polynomial = clean_counter(polynomial)
    if not polynomial:
        return collections.Counter()
    answer = collections.Counter()
    previous = 0
    for exponent in range(min(polynomial), max(polynomial) + 2):
        current = previous - polynomial.get(exponent, 0)
        if current:
            answer[exponent] = current
        previous = current
    require(previous == 0, ("not divisible by q-1", sparse(polynomial)))
    return clean_counter(answer)


# Round-251 construction: closed_polynomial
def closed_polynomial(n: int) -> collections.Counter:
    require(type(n) is int and n >= 2, n)
    return closed_defect_polynomial(n + 3)


# Round-251 construction: algebra_order_replay
def algebra_order_replay(n: int) -> tuple[dict, list[dict]]:
    """One n-row; every cell is constructed before comparison with K_(n+3)."""
    require(type(n) is int and n >= 2, n)
    closed = closed_polynomial(n)
    raw_source = raw_source_defect_polynomial(n + 3)
    require(raw_source == closed, (n, "round-250 source base"))
    current = cut_blocks(n, 0)
    digest = hashlib.sha256()
    examples = []
    term_count = sum(closed.values())
    for a in range(n):
        polynomial = total_polynomial(current)
        require(polynomial == closed, (n, a, "actual cut polynomial"))
        if a == 0:
            require(polynomial == raw_source, (n, "algebraic zero-mark base"))
        following = None
        quotients = None
        if a < n - 1:
            following = cut_blocks(n, a + 1)
            quotients = telescope_quotients(n, a)
            for name in GROUPS:
                difference = signed_difference(following[name], current[name])
                require(divide_by_q_minus_one(difference) == quotients[name],
                        (n, a, name, "group telescope"))
            require(total_polynomial(following) == polynomial,
                    (n, a, "summed telescope"))
        cell = {
            "n": n, "m": n + 3, "a": a,
            "algebraic_extension_only": a == 0,
            "term_count": term_count,
            "block_polynomials": {name: sparse(current[name]) for name in GROUPS},
            "cut_polynomial": sparse(polynomial),
            "matches_source_base": a == 0,
            "matches_closed_defect_polynomial": True,
            "next_difference_quotients": (
                {name: sparse(quotients[name]) for name in GROUPS}
                if quotients is not None else None),
            "five_quotients_sum_to_zero": True if quotients is not None else None,
        }
        digest.update(canonical_bytes(cell))
        if n in DETAILED_ORDERS:
            examples.append(cell)
        if following is not None:
            current = following
    row = {
        "n": n, "m": n + 3, "cells": n, "telescope_cells": n - 1,
        "records_per_cell": term_count,
        "orbit_evaluations": n * term_count,
        "all_cells_match_closed_polynomial": True,
        "all_grouped_telescopes_pass": True,
        "a_zero_is_source_base_not_nested_record": True,
        "cells_sha256": digest.hexdigest(),
    }
    return row, examples


# Round-251 construction: algebra_replay
def algebra_replay() -> tuple[list[dict], list[dict], str]:
    rows = []
    examples = []
    digest = hashlib.sha256()
    for n in ALGEBRA_ORDERS:
        row, new_examples = algebra_order_replay(n)
        rows.append(row)
        examples.extend(new_examples)
        digest.update(canonical_bytes(row))
    return rows, examples, digest.hexdigest()


# Round-251 construction: actual_certificate
def actual_certificate(m: int, a: int) -> dict:
    """Real nested images cross-check the arbitrary-order residual formula."""
    n = m - 3
    require(type(m) is int and m >= 5 and type(a) is int and 1 <= a < n, (m, a))
    C = m * (m - 1) // 2
    base = C + n
    source = collections.Counter()
    actual = collections.Counter()
    cut = collections.Counter()
    predicted_cut = cut_blocks(n, a)
    records = []
    for family, position, ell, D in source_orbits(m):
        row = nested_certificate(D, n, a)
        predicted = orbit_residual(family, position, n, a)
        require(row["residual"] == predicted,
                (m, a, family, position, row["residual"], predicted))
        h = ell + predicted
        target = base + a - ell
        require((row["D_U"], row["target_exponent"], row["image_U"]) ==
                (C - ell, target, base + a - h),
                (m, a, family, position, row, ell, h))
        add_term(source, target)
        add_term(actual, row["image_U"])
        add_term(cut, h)
        records.append({
            "family": family, "position": json_position(position),
            **{key: row[key] for key in
               ("D", "j", "a", "y", "D_U", "target_exponent", "image_U",
                "D_L", "D_R", "H", "residual")},
            "predicted_residual": predicted,
            "source_defect": ell, "cut_defect": h,
        })
    closed = closed_slice(m, a)
    require(source == actual == closed, (m, a, "real nested actual equality"))
    require(cut == total_polynomial(predicted_cut) == closed_polynomial(n),
            (m, a, "real and tabulated cut polynomials"))
    return {
        "m": m, "n": n, "j": n, "a": a, "base": base,
        "records": records,
        "source_polynomial": sparse(source),
        "actual_polynomial": sparse(actual),
        "closed_polynomial": sparse(closed),
        "cut_defect_polynomial": sparse(cut),
        "block_polynomials": {name: sparse(predicted_cut[name]) for name in GROUPS},
        "signed_defect": [],
        "replay_role": "finite cross-check of an arbitrary-order theorem",
        "arbitrary_order_proof_depends_on_this_replay": False,
    }


# Round-251 construction: actual_shift_replay
def actual_shift_replay(replay: list[dict]) -> list[dict]:
    groups = {(row["m"], row["a"]): row for row in replay}
    answer = []
    for m in ACTUAL_ORDERS:
        n = m - 3
        for a in range(1, n - 1):
            left = groups[m, a]
            right = groups[m, a + 1]
            for kind in ("source", "actual", "closed"):
                first = collections.Counter(dict(left[kind + "_polynomial"]))
                second = collections.Counter(dict(right[kind + "_polynomial"]))
                require(shifted(first, 1) == second, (m, a, kind, "actual a-shift"))
            require(left["cut_defect_polynomial"] == right["cut_defect_polynomial"],
                    (m, a, "cut histogram"))
            answer.append({
                "m": m, "n": n, "a": a, "next_a": a + 1,
                "source_shift": True, "actual_shift": True, "closed_shift": True,
                "cut_histogram_unchanged": True,
                "finite_replay_of_proved_shift": True,
            })
    return answer


# Round-251 construction: residual_formula_replay
def residual_formula_replay() -> dict:
    """Digest real coordinate residuals beyond the full-image replay orders."""
    digest = hashlib.sha256()
    groups = records = 0
    for m in RESIDUAL_ORDERS:
        n = m - 3
        for a in range(1, n):
            groups += 1
            for family, position, ell, D in source_orbits(m):
                row = nested_certificate(D, n, a)
                predicted = orbit_residual(family, position, n, a)
                require(row["residual"] == predicted,
                        (m, a, family, position, row, predicted))
                compact = {
                    "m": m, "a": a, "family": family,
                    "position": json_position(position), "D": D,
                    "D_L": row["D_L"], "D_R": row["D_R"], "H": row["H"],
                    "actual_residual": row["residual"],
                    "predicted_residual": predicted,
                    "cut_defect": ell + predicted,
                }
                digest.update(canonical_bytes(compact))
                records += 1
    return {
        "orders": list(RESIDUAL_ORDERS), "groups": groups, "records": records,
        "all_real_coordinate_residuals_match_table": True,
        "records_sha256": digest.hexdigest(),
        "finite_replay_is_not_the_arbitrary_order_proof": True,
    }


# Round-251 construction: build_analysis
def build_analysis() -> dict:
    algebra, examples, algebra_digest = algebra_replay()
    actual = [actual_certificate(m, a)
              for m in ACTUAL_ORDERS for a in range(1, m - 3)]
    shifts = actual_shift_replay(actual)
    residual = residual_formula_replay()
    summary = {
        "algebra_orders_n": [min(ALGEBRA_ORDERS), max(ALGEBRA_ORDERS)],
        "algebra_orders_m": [min(ALGEBRA_ORDERS) + 3, max(ALGEBRA_ORDERS) + 3],
        "algebra_cells": sum(row["cells"] for row in algebra),
        "grouped_telescope_cells": sum(row["telescope_cells"] for row in algebra),
        "algebra_orbit_evaluations": sum(row["orbit_evaluations"] for row in algebra),
        "detailed_algebra_cells": len(examples),
        "all_algebraic_bases_and_telescopes_pass": True,
        "finite_actual_orders": [min(ACTUAL_ORDERS), max(ACTUAL_ORDERS)],
        "finite_actual_groups": len(actual),
        "finite_actual_records": sum(len(row["records"]) for row in actual),
        "finite_actual_shift_cells": len(shifts),
        "residual_digest_records": residual["records"],
        "arbitrary_order_residual_table_proved": True,
        "arbitrary_order_actual_vanishing_proved": True,
        "arbitrary_order_actual_a_shift_proved": True,
        "algebraic_zero_mark_is_not_nested_record": True,
        "general_delta_stratified_vanishing_proved": False,
        "general_fixed_numeric_mark_vanishing_proved": False,
        "general_fixed_middle_word_vanishing_proved": False,
        "general_component_defect_vanishing_proved": False,
        "component_defect_four_or_above_proved": False,
        "global_vanishing_proved": False,
        "common_target_value_proved": False,
        "original_problem_solved": False,
    }
    raw = {
        "round": ROUND,
        "section": SECTION,
        "parameters": {
            "algebra_orders_n": list(ALGEBRA_ORDERS),
            "detailed_algebra_orders_n": list(DETAILED_ORDERS),
            "actual_orders_m": list(ACTUAL_ORDERS),
            "residual_digest_orders_m": list(RESIDUAL_ORDERS),
            "groups": list(GROUPS),
        },
        "exact_formula": {
            "domain": "m=n+3>=5; actual marks 1<=a<n; algebraic extension 0<=a<n",
            "cut_defect": "h=binomial(m,2)-U(D)+r(D,m-3,a)",
            "residual_table": {
                "star": "3a",
                "single_1100_at_t": "2a-1_(t<=a)",
                "single_110100_at_s": "a-2*1_(s<=a)",
                "single_111000_at_s": "a-3*1_(s<=a)",
                "double_1100_at_p_q": "a-1_(q<=a)-1_(p<=a)*1_(q<n)",
                "primitive_E0_E1_E2_E3_at_s": "-3*1_(s<=a)",
                "primitive_E4_at_s": "-2*1_(s<=a)",
                "mixed_A_u_C_v": ("-2*1_(u<=a)-1_(v<=a)+2*1_(v=n)*1_(u<=a)"
                                   "+2*1_(u=n)*1_(v<=a)"),
                "ordered_C_p_B_q": "-1_(p<=a)-2*1_(q<=a)+1_(q=n)*1_(p<=a)",
                "ordered_B_p_C_q": "-2*1_(p<=a)-1_(q<=a)+1_(q=n)*1_(p<=a)",
                "triple_C_p_q_r": ("-1_(p<=a)-1_(q<=a)-1_(r<=a)"
                                    "+1_(r=n)*(1_(p<=a)+1_(q<=a))"),
            },
            "algebraic_zero_extension": ("the displayed formulas extend to a=0; every indicator is zero, "
                                          "so H_(n,0)=sum_D q^ell=K_(n+3); no Psi^(2)(D,n,0) is asserted"),
            "block_groups": {
                "X": "star + single_1100",
                "Y": "single_110100 + single_11010100 + mixed_110100_1100",
                "Z": "single_111000 + single_11011000 + single_11100100",
                "U": "single_11101000 + single_11110000",
                "V": "double_1100 + both ordered_1100_111000 families + triple_1100",
            },
            "telescope_convention": "Delta F=F_(n,a+1)-F_(n,a)=(q-1)Q_F; [0]_q=0",
            "telescope_quotients": {
                "X": "q^(2a)(1+q)[n+3]_q",
                "Y": "q^(2n+a)[3]_q-q^(2a)(1+q)[n]_q",
                "Z": "q^(n+a)[a]_q+q^(n+2a+4)[n-a]_q-q^(n+2a)(1+q)^3",
                "U": "-q^(2n+a)(1+q+2q^2+q^3)",
                "V": ("-q^(n+a)[a]_q+q^(n+2a+1)(1+q)"
                       "-q^(n+2a+4)[n-a-2]_q"),
            },
            "telescope_sum": "Q_X+Q_Y+Q_Z+Q_U+Q_V=0 for 0<=a<n-1",
            "closed_polynomial": ("H_(n,a)=K_(n+3)(q)={n+4 choose 3}_q"
                                   "+q^(n+2){n+3 choose 2}_q-q^(3n+3)(1+q)"),
            "actual_slice": ("T_(m,m-3,a)=V_(m,m-3,a)=x^(binomial(m,2)+m-3+a)"
                              "K_m(x^(-1)) for every m>=5 and 1<=a<m-3"),
            "actual_shift": "V_(m,m-3,a+1)=x V_(m,m-3,a) for 1<=a<m-4",
            "term_count": "K_m(1)=m(m-1)(m+4)/6-2",
            "general_fixed_numeric_mark_vanishing_proved": False,
            "general_fixed_middle_word_vanishing_proved": False,
            "global_vanishing_proved": False,
            "common_target_value_proved": False,
        },
        "algebra_replay": algebra,
        "algebra_examples": examples,
        "algebra_rows_sha256": algebra_digest,
        "finite_actual_replay": actual,
        "finite_actual_a_shift_replay": shifts,
        "residual_formula_replay": residual,
        "verification_summary": summary,
        "scope_boundary": (
            "Arbitrary-order closure is proved for the real actual slice at j=m-3 and "
            "component defect three, together with its adjacent-a aggregate shift. The "
            "proof uses the exact fourteen-orbit residual table, five grouped telescopes, "
            "and the algebraic a=0 source base; a=0 is not a nested-cycle record. Real "
            "nested images and all finite algebra cells are cross-checks, not the proof "
            "premise. This does not prove general fixed-(j,a) or fixed-(j,a,S) vanishing, "
            "general Delta-U stratified lifting, component defect four or above, global "
            "vanishing, P_m=Q_(m,1)+Q_(m,2), candidates 234.A-B, the arbitrary-k kernel, "
            "the four-branch recurrence, general marginals, a natural area partner, or "
            "the original problem. Round 250 and earlier witnesses are unchanged. No "
            "package, upload, full-repository test run, or round 252 is claimed."
        ),
    }
    return json.loads(canonical_bytes(raw))


# Round-251 construction: write_new
def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), f"refuse to overwrite existing witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


# Round-251 construction: verify_witness
def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), (str(path), "noncanonical witness"))
    require(saved == build_analysis(), (str(path), "witness differs from fresh construction"))


# Round-251 construction: main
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
