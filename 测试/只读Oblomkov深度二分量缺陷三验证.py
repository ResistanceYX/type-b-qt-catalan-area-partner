"""Independent round-250 component-defect-three verifier; no project imports."""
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-component-defect-three.json"
ROUND = 250
SECTION = 256
SOURCE_ORDERS = tuple(range(4, 13))
ACTUAL_ORDERS = tuple(range(5, 13))
ALGEBRA_ORDERS = tuple(range(4, 41))
INSERTION_ORDERS = tuple(range(3, 10))
BASELINE_ORDERS = tuple(range(2, 11))
CLASSIFICATION_ORDERS = tuple(range(4, 11))
PRIMITIVE_4 = ("11010100", "11011000", "11100100", "11101000", "11110000")


class VerificationError(ValueError):
    pass


def require(condition: bool, message) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sparse(counter: collections.Counter) -> list[list[int]]:
    return [[key, counter[key]] for key in sorted(counter) if counter[key]]


def signed_difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    answer.subtract(right)
    return collections.Counter({key: value for key, value in answer.items() if value})


def update_digest(digest, payload) -> None:
    digest.update(canonical_bytes(payload))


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


@lru_cache(maxsize=None)
def layer_distributions(n: int) -> tuple[collections.Counter, ...]:
    layers = tuple(collections.Counter() for _ in range(n + 1))
    for word in words(n):
        layers[depth(word)][statistics(word)["U"]] += 1
    return layers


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


def central_parts(word: str, a: int) -> tuple[str, str, str]:
    """Write a Dyck word as P(1 A 0)S with c(P)=a-1."""
    factors = dyck_components(word)
    require(type(a) is int and 1 <= a <= len(factors), (word, a))
    return (
        "".join(factors[:a - 1]),
        factors[a - 1][1:-1],
        "".join(factors[a:]),
    )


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


def q_integer(n: int, step: int = 1) -> collections.Counter:
    require(type(n) is int and n >= 0 and type(step) is int and step >= 1, (n, step))
    return collections.Counter({step * i: 1 for i in range(n)})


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


def raw_excess_polynomial(m: int, excess: int) -> collections.Counter:
    require(type(excess) is int and 0 <= excess <= 3, excess)
    answer = collections.Counter()
    for _, _, ell, word in source_orbits(m):
        if m - components(word) == excess:
            add_term(answer, ell)
    return answer


def explicit_excess_polynomial(m: int, excess: int) -> collections.Counter:
    """The position-summed Phi_e, independently of source_orbits."""
    require(type(m) is int and m >= 4 and type(excess) is int and 0 <= excess <= 3, (m, excess))
    if excess == 0:
        return collections.Counter({0: 1})
    if excess == 1:
        return shifted(q_integer(m - 1), 1)
    if excess == 2:
        answer = shifted(q_integer(m - 2, 2), 2)
        answer.update(shifted(q_integer(m - 2), m))
        answer.update(shifted(gaussian(m - 2, 2), 3))
        return clean_counter(answer)

    n = m - 3
    answer = convolve(shifted(q_integer(n), 3), q_integer(n, 2))
    answer.update(shifted(convolve(q_integer(2), q_integer(n, 2)), n + 3))
    answer.update(shifted(convolve(q_integer(2), q_integer(n)), 2 * n + 3))
    answer.update(shifted(convolve(q_integer(2), gaussian(n, 2)), n + 4))
    answer.update(shifted(gaussian(n, 3), 6))
    return clean_counter(answer)


def closed_defect_polynomial(m: int) -> collections.Counter:
    require(type(m) is int and m >= 4, m)
    answer = collections.Counter(gaussian(m + 1, 3))
    answer.update(shifted(gaussian(m, 2), m - 1))
    add_term(answer, 3 * m - 6, -1)
    add_term(answer, 3 * m - 5, -1)
    return clean_counter(answer)


def raw_source_defect_polynomial(m: int) -> collections.Counter:
    answer = collections.Counter()
    for _, _, ell, _ in source_orbits(m):
        add_term(answer, ell)
    return answer


def closed_slice(m: int, a: int) -> collections.Counter:
    j = m - 3
    require(type(m) is int and m >= 5 and type(a) is int and 1 <= a < j, (m, a))
    base = m * (m - 1) // 2 + j
    answer = collections.Counter()
    for ell, coefficient in closed_defect_polynomial(m).items():
        add_term(answer, base + a - ell, coefficient)
    return clean_counter(answer)


def json_position(position):
    return list(position) if isinstance(position, tuple) else position


def source_orbit_certificate(m: int) -> dict:
    C = m * (m - 1) // 2
    orbits = source_orbits(m)
    if m in CLASSIFICATION_ORDERS:
        classified = {D for D in dyck_words(m) if components(D) >= m - 3}
        require(classified == {row[3] for row in orbits}, (m, "source classification"))
    raw = raw_source_defect_polynomial(m)
    explicit = collections.Counter()
    for excess in range(4):
        phi = raw_excess_polynomial(m, excess)
        require(phi == explicit_excess_polynomial(m, excess), (m, excess, "Phi_e"))
        explicit.update(phi)
    closed = closed_defect_polynomial(m)
    require(raw == explicit == closed, (m, "three source constructions"))
    records = []
    for family, position, ell, D in orbits:
        records.append({
            "family": family, "position": json_position(position), "D": D,
            "components": components(D), "excess": m - components(D),
            "D_U": C - ell, "source_defect": ell,
        })
    return {
        "m": m, "source_records": len(records),
        "source_defect_polynomial": sparse(raw),
        "closed_defect_polynomial": sparse(closed),
        "term_count": sum(raw.values()),
        "classification_bruteforce_checked": m in CLASSIFICATION_ORDERS,
        "records": records,
    }


def actual_certificate(m: int, a: int) -> dict:
    """Finite actual replay; this function is not an arbitrary-order proof."""
    j = m - 3
    require(type(m) is int and m >= 5 and type(a) is int and 1 <= a < j, (m, a))
    C = m * (m - 1) // 2
    base = C + j
    source = collections.Counter()
    actual = collections.Counter()
    cut = collections.Counter()
    records = []
    for family, position, ell, D in source_orbits(m):
        row = nested_certificate(D, j, a)
        h = ell + row["residual"]
        target = base + a - ell
        require((row["D_U"], row["target_exponent"], row["image_U"]) ==
                (C - ell, target, base + a - h),
                (m, a, family, position, row, ell, h))
        add_term(source, target)
        add_term(actual, row["image_U"])
        add_term(cut, h)
        if a == 1 and dyck_components(D)[0] == "10":
            require(row["residual"] == components(D) - j == 3 - (m - components(D)),
                    (m, D, "first-10 baseline"))
        records.append({
            "family": family, "position": json_position(position),
            **{key: row[key] for key in
               ("D", "j", "a", "y", "D_U", "target_exponent", "image_U", "residual")},
            "source_defect": ell, "cut_defect": h,
        })
    closed = closed_slice(m, a)
    require(source == actual == closed, (m, a, "finite actual equality"))
    require(cut == closed_defect_polynomial(m), (m, a, "finite cut histogram"))
    return {
        "m": m, "j": j, "a": a, "base": base,
        "records": records,
        "source_polynomial": sparse(source),
        "actual_polynomial": sparse(actual),
        "closed_polynomial": sparse(closed),
        "cut_defect_polynomial": sparse(cut),
        "signed_defect": [],
        "finite_evidence_only": True,
    }


def actual_shift_replay(replay: list[dict]) -> list[dict]:
    groups = {(row["m"], row["a"]): row for row in replay}
    answer = []
    for m in ACTUAL_ORDERS:
        j = m - 3
        for a in range(1, j - 1):
            left = groups[m, a]
            right = groups[m, a + 1]
            for kind in ("source", "actual", "closed"):
                first = collections.Counter(dict(left[kind + "_polynomial"]))
                second = collections.Counter(dict(right[kind + "_polynomial"]))
                require(shifted(first, 1) == second, (m, a, kind, "finite a-shift"))
            first_cut = collections.Counter(dict(left["cut_defect_polynomial"]))
            second_cut = collections.Counter(dict(right["cut_defect_polynomial"]))
            require(first_cut == second_cut, (m, a, "finite cut histogram shift"))
            answer.append({"m": m, "j": j, "a": a, "next_a": a + 1,
                           "source_shift": True, "actual_shift": True,
                           "closed_shift": True, "cut_histogram_unchanged": True,
                           "finite_evidence_only": True})
    return answer


def insert_10_component(word: str, k: int) -> str:
    factors = list(dyck_components(word))
    require(type(k) is int and 1 <= k <= len(factors), (word, k))
    return "".join(factors[:k - 1] + ["10"] + factors[k - 1:])


def insertion_U_increment(left: str, right: str) -> int:
    """U(left 10 right)-U(left right), from the three new-coordinate crossings."""
    lb = b_values(left)
    rb = b_values(right)
    return lb.count(1) + lb.count(2) + rb.count(1)


def insertion_certificate(word: str, j: int, a: int, k: int) -> dict:
    factors = list(dyck_components(word))
    require(1 <= a < j <= len(factors) and a + 1 <= k <= j - 1, (word, j, a, k))
    inserted = insert_10_component(word, k)
    left = "".join(factors[:k - 1])
    right = "".join(factors[k - 1:])
    old_U = statistics(word)["U"]
    new_U = statistics(inserted)["U"]
    delta = new_U - old_U
    require(delta == insertion_U_increment(left, right),
            (word, j, a, k, delta, insertion_U_increment(left, right)))
    old = nested_certificate(word, j, a)
    new = nested_certificate(inserted, j + 1, a)
    require(old["residual"] == new["residual"], (word, j, a, k, "residual changed"))
    source_delta = new["target_exponent"] - old["target_exponent"]
    actual_delta = new["image_U"] - old["image_U"]
    require(source_delta == actual_delta == delta + 1,
            (word, j, a, k, delta, source_delta, actual_delta))
    return {
        "D": word, "inserted_D": inserted, "j": j, "a": a, "k": k,
        "delta_U": delta, "source_delta": source_delta, "actual_delta": actual_delta,
        "residual": old["residual"],
    }


def insertion_replay() -> list[dict]:
    answer = []
    for m in INSERTION_ORDERS:
        for j in range(2, m + 1):
            sources = [D for D in dyck_words(m) if components(D) >= j]
            old_rows = {(D, a): nested_certificate(D, j, a)
                        for a in range(1, j) for D in sources}
            for a in range(1, j):
                for k in range(a + 1, j):
                    by_delta = collections.defaultdict(collections.Counter)
                    records = 0
                    digest = hashlib.sha256()
                    for D in sources:
                        row = insertion_certificate(D, j, a, k)
                        records += 1
                        digest.update(canonical_bytes(row))
                        old = old_rows[D, a]
                        by_delta[row["delta_U"]][old["target_exponent"]] += 1
                        by_delta[row["delta_U"]][old["image_U"]] -= 1
                    defects = {delta: clean_counter(counter) for delta, counter in by_delta.items()}
                    # This stronger finite stratification is evidence, not a general theorem.
                    require(all(not defect for defect in defects.values()),
                            (m, j, a, k, "finite Delta-stratified defect"))
                    answer.append({
                        "m": m, "j": j, "a": a, "insertion_component": k,
                        "records": records,
                        "delta_values": sorted(by_delta),
                        "delta_stratified_signed_defects": [],
                        "records_sha256": digest.hexdigest(),
                        "finite_stratification_is_not_general_proof": True,
                    })
    return answer


def baseline_residual_certificate(word: str, j: int) -> dict:
    require(1 < j <= components(word) and dyck_components(word)[0] == "10", (word, j))
    row = nested_certificate(word, j, 1)
    expected = components(word) - j
    require(row["residual"] == expected, (word, j, row, expected))
    return {"D": word, "j": j, "a": 1, "residual": expected,
            "target_exponent": row["target_exponent"], "image_U": row["image_U"]}


def baseline_replay() -> dict:
    digest = hashlib.sha256()
    count = 0
    for m in BASELINE_ORDERS:
        for D in dyck_words(m):
            if dyck_components(D)[0] != "10":
                continue
            for j in range(2, components(D) + 1):
                row = baseline_residual_certificate(D, j)
                count += 1
                digest.update(canonical_bytes(row))
    return {"orders": list(BASELINE_ORDERS), "records": count,
            "all_first_10_residuals_match_c_minus_j": True,
            "records_sha256": digest.hexdigest()}


def residual_histogram_obstruction() -> dict:
    m, j, C = 4, 3, 6
    residual_histograms = []
    cut_histograms = []
    for a in (1, 2):
        residual = collections.Counter()
        cut = collections.Counter()
        for D in dyck_words(m):
            if components(D) >= j:
                row = nested_certificate(D, j, a)
                ell = C - statistics(D)["U"]
                add_term(residual, row["residual"])
                add_term(cut, ell + row["residual"])
        residual_histograms.append(sparse(residual))
        cut_histograms.append(sparse(cut))
    require(residual_histograms[0] != residual_histograms[1], "residual histograms must differ")
    require(cut_histograms[0] == cut_histograms[1], "cut histograms must agree")
    return {
        "m": m, "j": j, "a_values": [1, 2],
        "residual_histograms": residual_histograms,
        "cut_histograms": cut_histograms,
        "residual_histogram_invariance": False,
        "cut_histogram_invariance": True,
        "correct_shift_criterion": "h=binomial(m,2)-U(D)+residual, not residual alone",
    }


def algebra_replay() -> list[dict]:
    answer = []
    for m in ALGEBRA_ORDERS:
        explicit = collections.Counter()
        for excess in range(4):
            explicit.update(explicit_excess_polynomial(m, excess))
        closed = closed_defect_polynomial(m)
        require(explicit == closed, (m, "explicit Phi sum versus Gaussian closure"))
        answer.append({"m": m, "defect_polynomial": sparse(closed),
                       "term_count": sum(closed.values()),
                       "explicit_excess_sum_matches": True})
    return answer


def build_analysis() -> dict:
    source_replay = [source_orbit_certificate(m) for m in SOURCE_ORDERS]
    actual_replay = [actual_certificate(m, a)
                     for m in ACTUAL_ORDERS for a in range(1, m - 3)]
    shifts = actual_shift_replay(actual_replay)
    insertions = insertion_replay()
    baseline = baseline_replay()
    algebra = algebra_replay()
    obstruction = residual_histogram_obstruction()
    summary = {
        "source_orbit_orders": [min(SOURCE_ORDERS), max(SOURCE_ORDERS)],
        "source_orbit_families": 14,
        "source_orbit_records": sum(row["source_records"] for row in source_replay),
        "all_source_orbit_classifications_pass": True,
        "all_three_source_constructions_match": True,
        "algebra_orders": [min(ALGEBRA_ORDERS), max(ALGEBRA_ORDERS)],
        "algebraic_source_cells": len(algebra),
        "finite_actual_orders": [min(ACTUAL_ORDERS), max(ACTUAL_ORDERS)],
        "finite_actual_groups": len(actual_replay),
        "finite_actual_records": sum(len(row["records"]) for row in actual_replay),
        "finite_actual_a_shift_cells": len(shifts),
        "all_finite_actual_polynomials_match": True,
        "arbitrary_order_actual_vanishing_proved": False,
        "arbitrary_order_actual_a_shift_proved": False,
        "insertion_groups": len(insertions),
        "insertion_records": sum(row["records"] for row in insertions),
        "all_insertion_coordinate_laws_pass": True,
        "all_finite_insertion_delta_stratifications_vanish": True,
        "general_delta_stratified_vanishing_proved": False,
        "first_10_baseline_records": baseline["records"],
        "all_first_10_baseline_residuals_pass": True,
        "residual_histogram_invariance_counterexamples": 1,
        "general_fixed_numeric_mark_vanishing_proved": False,
        "general_fixed_middle_word_vanishing_proved": False,
        "general_component_defect_vanishing_proved": False,
        "global_vanishing_proved": False,
        "common_target_value_proved": False,
    }
    raw = {
        "round": ROUND,
        "section": SECTION,
        "parameters": {
            "source_orbit_orders": list(SOURCE_ORDERS),
            "finite_actual_orders": list(ACTUAL_ORDERS),
            "algebra_replay_orders": list(ALGEBRA_ORDERS),
            "insertion_replay_orders": list(INSERTION_ORDERS),
            "baseline_replay_orders": list(BASELINE_ORDERS),
            "classification_bruteforce_orders": list(CLASSIFICATION_ORDERS),
        },
        "exact_formula": {
            "source_domain": "m>=5, j=m-3, 1<=a<j; K_m source defect also has m=4 base",
            "source_orbits": "fourteen families indexed by excess e=m-c(D)<=3",
            "source_defect": "ell=binomial(m,2)-U(D)",
            "closed_defect_polynomial": (
                "K_m(q)={m+1 choose 3}_q+q^(m-1){m choose 2}_q"
                "-q^(3m-6)(1+q)"
            ),
            "closed_source_slice": (
                "T_(m,m-3,a)=x^(binomial(m,2)+m-3+a) K_(m)(x^(-1))"
            ),
            "source_term_count": "K_m(1)=m(m-1)(m+4)/6-2",
            "actual_status": (
                "V_(m,m-3,a) agrees with the same closed slice for 5<=m<=12 "
                "and every admissible a; this is finite evidence only"
            ),
            "middle_10_insertion": (
                "for D=X Z, U(X 10 Z)-U(X Z)=N_1(X)+N_2(X)+N_1(Z); "
                "inserting 10 in S keeps R,P,A,B and the residual unchanged"
            ),
            "lifting_criterion": (
                "old zero defect lifts under insertion only after restriction to each "
                "fixed Delta_U stratum; unstratified zero defect is insufficient"
            ),
            "first_10_residual": (
                "for a=1 and first component 10, residual=c(D)-j for every Dyck D "
                "and 1<j<=c(D)"
            ),
            "histogram_boundary": (
                "the (m,j)=(4,3), a=1,2 residual histograms differ, while the "
                "ell+residual histograms agree"
            ),
            "arbitrary_order_actual_vanishing_proved": False,
            "common_target_value_proved": False,
        },
        "source_orbit_replay": source_replay,
        "finite_actual_replay": actual_replay,
        "finite_actual_a_shift_replay": shifts,
        "insertion_replay": insertions,
        "first_10_baseline_replay": baseline,
        "residual_histogram_obstruction": obstruction,
        "algebra_replay": algebra,
        "verification_summary": summary,
        "scope_boundary": (
            "Round 250 proves the arbitrary-order source closed form at component defect "
            "three, the exact middle-10 insertion law with its Delta-stratified lifting "
            "criterion, and the general first-10 residual formula at a=1. Equality of the "
            "actual nested-image polynomial and its a-shift are certified only for orders "
            "five through twelve. No arbitrary-order actual delta-three identity, general "
            "fixed-(j,a), fixed-(j,a,S), component defect at least four, global vanishing, "
            "P_m=Q_(m,1)+Q_(m,2), candidates 234.A-B, arbitrary-k kernel, four-branch "
            "recurrence, general marginal, natural area partner, or original problem is "
            "claimed. Round 249 and earlier witnesses are unchanged. No package, upload, "
            "full-repository test run, or round 251 is claimed."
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
