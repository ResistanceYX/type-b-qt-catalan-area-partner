#!/usr/bin/env python3
"""Independent round-261 verifier; no project modules are imported.

Every balanced binary word is filtered independently.  Dyck components,
coordinates, U, ell, the raw R0S0P1A1B image, fixed-(M,V) reconstructions,
weak compositions and all polynomials are rebuilt from definitions.  G_(N,C)
is obtained by direct Dyck-word enumeration, not by the main module's
recursion.  The saved target is read only by --verify after a fresh
construction, never to manufacture a formula.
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


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sparse(values: collections.Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values) if values[key]]


def update_digest(digest, payload) -> None:
    digest.update(canonical_bytes(payload))


@lru_cache(maxsize=None)
def heights(word: str) -> tuple:
    values = [0]
    for bit in word:
        values.append(values[-1] + (1 if bit == "1" else -1))
    return tuple(values)


@lru_cache(maxsize=None)
def words(n: int) -> tuple:
    """Filter and sort every balanced binary word, independently."""
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ("",)
    answer = []
    for bits in itertools.product("01", repeat=2 * n):
        if bits.count("1") != n:
            continue
        answer.append("".join(bits))
    return tuple(answer)


@lru_cache(maxsize=None)
def depth(word: str) -> int:
    return -min(heights(word))


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple:
    return tuple(word for word in words(n) if depth(word) == 0)


@lru_cache(maxsize=None)
def zero_cuts(word: str) -> tuple:
    return tuple(index for index, value in enumerate(heights(word)) if value == 0)


@lru_cache(maxsize=None)
def minimum_cuts(word: str) -> tuple:
    path = heights(word)
    lowest = min(path)
    return tuple(index for index, value in enumerate(path) if value == lowest)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple:
    require(depth(word) == 0 and word.count("0") == word.count("1"), word)
    cuts = zero_cuts(word)
    return tuple(word[cuts[i]:cuts[i + 1]] for i in range(len(cuts) - 1))


def components(word: str) -> int:
    return len(dyck_components(word))


@lru_cache(maxsize=None)
def b_values(word: str) -> tuple:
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
def ell(word: str) -> int:
    require(depth(word) == 0, word)
    n = len(word) // 2
    return n * (n - 1) // 2 - statistics(word)["dinv1"]


@lru_cache(maxsize=None)
def layer_distributions(n: int) -> tuple:
    layers = tuple(collections.Counter() for _ in range(n + 1))
    for word in words(n):
        layers[depth(word)][statistics(word)["U"]] += 1
    return layers


@lru_cache(maxsize=None)
def return_decomposition(word: str) -> dict:
    d = depth(word)
    require(d >= 1, word)
    path = heights(word)
    tau = path.index(-d)
    s = path.index(1 - d)
    factor = word[s:tau - 1]
    require(depth(factor) == 0, (word, factor))
    cuts = tuple(s + position for position in zero_cuts(factor))
    require(cuts == tuple(i for i in range(tau) if path[i] == 1 - d), (word, cuts))
    b = b_values(word)
    M = sum(value == 1 - d for value in b)
    for j, cut in enumerate(cuts):
        before = word[:cut].count("1")
        K = sum(value == 2 - d for value in b[:before])
        require(K == j, (word, cut, K, j))
    return {"tau": tau, "s": s, "D": factor, "cuts": cuts,
            "components": len(cuts) - 1, "M": M}


def canonical_laurent(values: collections.Counter) -> tuple:
    return tuple((key, values[key]) for key in sorted(values) if values[key])


@lru_cache(maxsize=None)
def ell_component_polynomial(n: int, c: int) -> tuple:
    """Directly enumerate G_(n,c), independently of the main recursion."""
    require(type(n) is int and type(c) is int and n >= 0 and c >= 0, (n, c))
    values = collections.Counter()
    for word in dyck_words(n):
        if components(word) == c:
            values[ell(word)] += 1
    return canonical_laurent(values)


@lru_cache(maxsize=None)
def interior_composition_polynomial(k: int, s: int) -> tuple:
    """Complete homogeneous recurrence in q^-1, independently implemented."""
    require(type(k) is int and type(s) is int and k >= 1 and s >= 0, (k, s))
    if k == 1 or s == 0:
        return ((0, 1),)
    values = counter(interior_composition_polynomial(k - 1, s))
    for exponent, coefficient in interior_composition_polynomial(k, s - 1):
        values[exponent - (k - 1)] += coefficient
    return canonical_laurent(values)


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-cyclic-block-q-binomial-telescope.json"
ROUND = 261
SECTION = 267
CENSUS_ORDERS = tuple(range(1, 10))
CONVOLUTION_A = tuple(range(1, 6))
CONVOLUTION_L = tuple(range(1, 8))


def counter(rows=()) -> collections.Counter:
    answer = collections.Counter()
    for exponent, coefficient in rows:
        answer[exponent] += coefficient
    return collections.Counter({key: value for key, value in answer.items() if value})


def shifted(values: collections.Counter, amount: int) -> collections.Counter:
    require(type(amount) is int, amount)
    return collections.Counter({key + amount: value for key, value in values.items() if value})


def combined(*terms: collections.Counter) -> collections.Counter:
    answer = collections.Counter()
    for term in terms:
        answer.update(term)
    return collections.Counter({key: value for key, value in answer.items() if value})


def difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    answer.subtract(right)
    return collections.Counter({key: value for key, value in answer.items() if value})


def polynomial_digest(rows) -> str:
    return hashlib.sha256(canonical_bytes(rows)).hexdigest()


def word_set_digest(values) -> str:
    return hashlib.sha256(canonical_bytes(sorted(values))).hexdigest()


@lru_cache(maxsize=None)
def gaussian_polynomial(n: int, k: int) -> tuple:
    """Ordinary Gaussian binomial [n choose k]_t, by Pascal recurrence."""
    require(type(n) is int and type(k) is int and n >= 0, (n, k))
    if k < 0 or k > n:
        return ()
    if k == 0 or k == n:
        return ((0, 1),)
    left = gaussian_polynomial(n - 1, k - 1)
    right = tuple((exponent + k, coefficient)
                  for exponent, coefficient in gaussian_polynomial(n - 1, k))
    return canonical_laurent(counter(left + right))


def q_integer(n: int) -> collections.Counter:
    require(type(n) is int and n >= 0, n)
    return collections.Counter({exponent: 1 for exponent in range(n)})


def weak_compositions(total: int, parts: int):
    """Stars and bars, in a deterministic order independent of saved data."""
    require(type(total) is int and type(parts) is int and total >= 0 and parts >= 1,
            (total, parts))
    if parts == 1:
        yield (total,)
        return
    if total == 0:
        yield (0,) * parts
        return
    for cuts in itertools.combinations(range(total + parts - 1), parts - 1):
        previous = -1
        answer = []
        for cut in cuts + (total + parts - 1,):
            answer.append(cut - previous - 1)
            previous = cut
        yield tuple(answer)


def composition_penalty(composition: tuple, a: int) -> int:
    require(len(composition) == a and a >= 1, (composition, a))
    return sum((a - i) * value for i, value in enumerate(composition, 1))


@lru_cache(maxsize=None)
def direct_composition_polynomial(a: int, s: int) -> tuple:
    values = collections.Counter()
    for composition in weak_compositions(s, a):
        values[-composition_penalty(composition, a)] += 1
    return canonical_laurent(values)


def convolution_replay() -> dict:
    rows = []
    direct_cells = 0
    for a in CONVOLUTION_A:
        for L in CONVOLUTION_L:
            left = collections.Counter()
            right = collections.Counter()
            for p in range(1, L + 1):
                for exponent, coefficient in interior_composition_polynomial(a, L - p):
                    left[exponent - a * p] += coefficient
            for u in range(L):
                for exponent, coefficient in interior_composition_polynomial(a, u):
                    right[exponent - u - a] += coefficient
            closed = collections.Counter({
                -a - exponent: coefficient
                for exponent, coefficient in gaussian_polynomial(L + a - 1, a)
            })
            require(left == right == closed, (a, L, sparse(left), sparse(right), sparse(closed)))
            for s in range(L):
                require(interior_composition_polynomial(a, s) ==
                        direct_composition_polynomial(a, s), (a, s))
                direct_cells += 1
            rows.append({
                "a": a, "L": L,
                "left": sparse(left), "right": sparse(right),
                "shifted_gaussian": sparse(closed),
                "direct_weak_composition_cells": L,
            })
    require(len(rows) == 35, len(rows))
    return {
        "a_values": list(CONVOLUTION_A), "L_values": list(CONVOLUTION_L),
        "convolution_cells": len(rows),
        "direct_weak_composition_cells": direct_cells,
        "identity": "sum_(p=1)^L q^(-ap)B_(a,L-p)=q^(-a)sum_(u=0)^(L-1)q^(-u)B_(a,u)=q^(-a)[L+a-1 choose a]_(q^-1)",
        "rows": rows,
    }


def raw_nested_image(word: str, j: int, a: int) -> str:
    """Directly rebuild R0S0P1A1B from primitive components."""
    factors = dyck_components(word)
    require(type(j) is int and type(a) is int and 1 <= a < j <= len(factors),
            (word, j, a))
    P = "".join(factors[:a - 1])
    A = factors[a - 1][1:-1]
    S = "".join(factors[a:j - 1])
    B = factors[j - 1][1:-1]
    R = "".join(factors[j:])
    return R + "0" + S + "0" + P + "1" + A + "1" + B


def reconstruct_word(M: str, Z: str, U: str, composition: tuple) -> str:
    """Unique primitive-component segmentation prescribed by a weak composition."""
    factors = dyck_components(U)
    require(sum(composition) == len(factors), (M, Z, U, composition))
    interiors = []
    position = 0
    for size in composition:
        interiors.append("".join(factors[position:position + size]))
        position += size
    require(position == len(factors), (U, composition))
    return "".join("1" + interior + "0" for interior in interiors) + M + Z


def cyclic_block_certificate(word: str, j: int, a: int) -> dict:
    factors = dyck_components(word)
    require(1 <= a < j <= len(factors), (word, j, a))
    interiors = [factor[1:-1] for factor in factors[:a]]
    U = "".join(interiors)
    M = "".join(factors[a:j - 1])
    Z = "".join(factors[j - 1:])
    m = len(word) // 2
    N = m - a
    r = j - a - 1
    require(components(M) == r and len(M) // 2 + len(U) // 2 + len(Z) // 2 == N,
            (word, j, a, M, U, Z))
    composition = tuple(components(interior) for interior in interiors)
    P = composition_penalty(composition, a)
    source = ell(M + Z + U) + a * (N - r - components(Z)) - P
    actual = ell(M + U + Z) + a * (N - r - 1) - components(U) - P
    image = raw_nested_image(word, j, a)
    require(depth(image) == 2, (word, j, a, image))
    residual = statistics(word)["U"] + j + a - statistics(image)["U"]
    require(source == ell(word), (word, j, a, source, ell(word)))
    require(actual == source + residual, (word, j, a, actual, source, residual))
    require(reconstruct_word(M, Z, U, composition) == word, (word, j, a))
    return {
        "D": word, "j": j, "a": a, "y": image, "M": M, "U": U, "Z": Z,
        "V_source": Z + U, "V_actual": U + Z,
        "composition": list(composition), "P": P,
        "source_q": source, "actual_q": actual, "residual": residual,
    }


def closed_core_polynomial(m: int, j: int, a: int) -> collections.Counter:
    """q^(a(m-j)) sum_C G_(m-a,C)(q)[C-j+2a choose a]_(q^-1)."""
    require(type(m) is int and type(j) is int and type(a) is int and
            m >= 2 and 1 <= a < j <= m, (m, j, a))
    N = m - a
    answer = collections.Counter()
    for C in ((0,) if N == 0 else range(1, N + 1)):
        if C < j - a:
            continue
        gaussian = gaussian_polynomial(C - j + 2 * a, a)
        for exponent, coefficient in ell_component_polynomial(N, C):
            for other, value in gaussian:
                answer[a * (m - j) + exponent - other] += coefficient * value
    return collections.Counter({key: value for key, value in answer.items() if value})


def restore_x(core: collections.Counter, m: int, j: int, a: int) -> collections.Counter:
    base = m * (m - 1) // 2 + j + a
    return collections.Counter({base - exponent: coefficient
                                for exponent, coefficient in core.items()})


def depth_one_complete_marks(m: int) -> tuple[collections.Counter, collections.Counter]:
    A, B = collections.Counter(), collections.Counter()
    for word in words(m):
        if depth(word) != 1:
            continue
        U = statistics(word)["U"]
        for mark in range(len(minimum_cuts(word))):
            A[U + mark] += 1
        ret = return_decomposition(word)
        for mark in range(ret["components"] + 1):
            B[U + ret["M"] - 1 + mark] += 1
    return A, B


def empty_group():
    return {
        "source_D": set(), "actual_D": set(),
        "source": collections.Counter(), "actual": collections.Counter(),
    }


def replay_fixed_layer(m: int, j: int, a: int, M: str, V: str, group: dict) -> dict:
    N = m - a
    r = j - a - 1
    factors = dyck_components(V)
    L = len(factors)
    require(components(M) == r and len(M) // 2 + len(V) // 2 == N and L >= 1,
            (m, j, a, M, V))
    source = collections.Counter()
    actual = collections.Counter()
    source_D, actual_D = set(), set()
    source_records = actual_records = 0
    for p in range(1, L + 1):
        Z = "".join(factors[:p])
        U = "".join(factors[p:])
        for composition in weak_compositions(components(U), a):
            D = reconstruct_word(M, Z, U, composition)
            P = composition_penalty(composition, a)
            exponent = ell(M + Z + U) + a * (N - r - p) - P
            require(exponent == ell(D), (m, j, a, M, V, p, composition))
            source[exponent] += 1
            source_D.add(D)
            source_records += 1
    for u in range(L):
        U = "".join(factors[:u])
        Z = "".join(factors[u:])
        for composition in weak_compositions(u, a):
            D = reconstruct_word(M, Z, U, composition)
            P = composition_penalty(composition, a)
            exponent = ell(M + U + Z) + a * (N - r - 1) - u - P
            image = raw_nested_image(D, j, a)
            residual = statistics(D)["U"] + j + a - statistics(image)["U"]
            require(exponent == ell(D) + residual,
                    (m, j, a, M, V, u, composition, exponent, residual))
            actual[exponent] += 1
            actual_D.add(D)
            actual_records += 1
    require(source_D == group["source_D"], (m, j, a, M, V, "source coverage"))
    require(actual_D == group["actual_D"], (m, j, a, M, V, "actual coverage"))
    require(source == group["source"] == actual == group["actual"],
            (m, j, a, M, V, "fixed-layer polynomials"))
    return {
        "m": m, "j": j, "a": a, "M": M, "V": V,
        "source": sparse(source), "actual": sparse(actual),
        "source_records": source_records, "actual_records": actual_records,
        "source_D_sha256": word_set_digest(source_D),
        "actual_D_sha256": word_set_digest(actual_D),
    }


def order_replay(m: int) -> tuple[dict, list[dict]]:
    groups = collections.defaultdict(empty_group)
    numeric = collections.defaultdict(lambda: [collections.Counter(), collections.Counter()])
    middle = collections.defaultdict(lambda: [collections.Counter(), collections.Counter()])
    global_target, global_actual = collections.Counter(), collections.Counter()
    triangle = collections.Counter()
    raw_digest = hashlib.sha256()
    images = set()
    records = 0
    per_dyck_defective = per_outer_defective = 0
    for D in dyck_words(m):
        c = components(D)
        U = statistics(D)["U"]
        d_target, d_actual = collections.Counter(), collections.Counter()
        for i in range(1, c + 1):
            for jj in range(i, c + 1):
                triangle[U + i + jj - 1] += 1
        for j in range(2, c + 1):
            dj_target, dj_actual = collections.Counter(), collections.Counter()
            for a in range(1, j):
                row = cyclic_block_certificate(D, j, a)
                image = row["y"]
                require(image not in images, (m, D, j, a, image))
                images.add(image)
                target_exponent = U + j + a
                actual_exponent = statistics(image)["U"]
                for target in (global_target, d_target, dj_target,
                               numeric[(j, a)][0], middle[(j, a, row["M"])][0]):
                    target[target_exponent] += 1
                for actual in (global_actual, d_actual, dj_actual,
                               numeric[(j, a)][1], middle[(j, a, row["M"])][1]):
                    actual[actual_exponent] += 1
                for V, side in ((row["V_source"], "source"),
                                (row["V_actual"], "actual")):
                    group = groups[(j, a, row["M"], V)]
                    group[side + "_D"].add(D)
                    group[side][row[side + "_q"]] += 1
                update_digest(raw_digest, {"m": m, **row})
                records += 1
            if difference(dj_target, dj_actual):
                per_outer_defective += 1
        if difference(d_target, d_actual):
            per_dyck_defective += 1

    expected_images = {word for word in words(m) if depth(word) == 2}
    require(images == expected_images, (m, "nested image coverage"))
    layers = layer_distributions(m)
    Q1 = layers[1] if len(layers) > 1 else collections.Counter()
    Q2 = layers[2] if len(layers) > 2 else collections.Counter()
    require(global_actual == Q2, (m, "actual depth-two polynomial"))
    require(combined(Q1, global_target) == triangle, (m, "triangle decomposition"))
    require(triangle == combined(Q1, Q2), (m, "common target value"))
    require(not difference(global_target, global_actual), (m, "global depth-two defect"))
    A1, B1 = depth_one_complete_marks(m)
    require(A1 == B1 == triangle == combined(Q1, Q2), (m, "candidate 234 at d=1"))

    numeric_rows = []
    numeric_digest = hashlib.sha256()
    for (j, a), (target, actual) in sorted(numeric.items()):
        require(target == actual, (m, j, a, "fixed numeric marks"))
        source_q, actual_q = collections.Counter(), collections.Counter()
        for D in dyck_words(m):
            if components(D) < j:
                continue
            source_q[ell(D)] += 1
            image = raw_nested_image(D, j, a)
            residual = statistics(D)["U"] + j + a - statistics(image)["U"]
            actual_q[ell(D) + residual] += 1
        closed = closed_core_polynomial(m, j, a)
        require(source_q == actual_q == closed, (m, j, a, "closed core"))
        restored = restore_x(closed, m, j, a)
        require(restored == target == actual, (m, j, a, "restored x polynomial"))
        row = {
            "m": m, "j": j, "a": a, "component_defect": m - j,
            "source_q": sparse(source_q), "actual_q": sparse(actual_q),
            "closed_q": sparse(closed), "target_x": sparse(target),
            "actual_x": sparse(actual), "records": sum(target.values()),
        }
        numeric_rows.append(row)
        update_digest(numeric_digest, row)
    for (j, a), (target, actual) in sorted(numeric.items()):
        if (j, a + 1) in numeric:
            following = numeric[(j, a + 1)][1]
            require(following == shifted(actual, 1), (m, j, a, "actual a-shift"))
        require(target == numeric[(j, a)][0], (m, j, a))

    middle_digest = hashlib.sha256()
    for (j, a, M), (target, actual) in sorted(middle.items()):
        require(target == actual, (m, j, a, M, "fixed middle"))
        update_digest(middle_digest, {
            "m": m, "j": j, "a": a, "M": M,
            "target": sparse(target), "actual": sparse(actual),
        })

    layer_digest = hashlib.sha256()
    layer_records = 0
    for (j, a, M, V), group in sorted(groups.items()):
        row = replay_fixed_layer(m, j, a, M, V, group)
        update_digest(layer_digest, row)
        layer_records += row["source_records"] + row["actual_records"]
    require(layer_records == 2 * records, (m, layer_records, records))

    defect_cells = collections.Counter(m - j for j, a in numeric)
    order = {
        "m": m, "dyck_words": len(dyck_words(m)),
        "balanced_words": len(words(m)), "nested_records": records,
        "unique_depth_two_images": len(images),
        "fixed_numeric_cells": len(numeric),
        "fixed_middle_cells": len(middle),
        "fixed_MV_layers": len(groups),
        "reconstructed_side_records": layer_records,
        "per_dyck_nonzero_defect_groups": per_dyck_defective,
        "per_outer_mark_nonzero_defect_groups": per_outer_defective,
        "fixed_numeric_nonzero_defects": 0,
        "fixed_middle_nonzero_defects": 0,
        "fixed_MV_nonzero_defects": 0,
        "component_defect_cells": sparse(defect_cells),
        "P_m": sparse(triangle), "Q_m1": sparse(Q1), "Q_m2": sparse(Q2),
        "P_minus_Q1_Q2": sparse(difference(triangle, combined(Q1, Q2))),
        "candidate234A_d1_minus_target": sparse(difference(A1, combined(Q1, Q2))),
        "candidate234B_d1_minus_target": sparse(difference(B1, combined(Q1, Q2))),
        "raw_records_sha256": raw_digest.hexdigest(),
        "fixed_numeric_sha256": numeric_digest.hexdigest(),
        "fixed_middle_sha256": middle_digest.hexdigest(),
        "fixed_MV_layers_sha256": layer_digest.hexdigest(),
    }
    return order, numeric_rows


def extreme_and_old_slice_replay() -> dict:
    checks = collections.Counter()
    for m in range(2, 13):
        for a in range(1, m):
            core = closed_core_polynomial(m, m, a)
            require(core == collections.Counter({0: 1}), (m, "defect zero", a))
            checks["defect0"] += 1
        for a in range(1, m - 1):
            core = closed_core_polynomial(m, m - 1, a)
            # q^(a) times the new sum is the old K; restored x is x^(binomial+a)[m]_x.
            restored = restore_x(core, m, m - 1, a)
            expected = collections.Counter()
            base = m * (m - 1) // 2 + a
            for exponent in range(m):
                expected[base + exponent] = 1
            require(restored == expected, (m, "defect one", a, sparse(restored), sparse(expected)))
            checks["defect1"] += 1
        for a in range(1, m - 2):
            core = closed_core_polynomial(m, m - 2, a)
            gauss = counter(gaussian_polynomial(m, 2))
            tail = shifted(q_integer(m - 1), m - 1)
            expected = combined(gauss, tail)
            require(core == expected, (m, "defect two", a, sparse(core), sparse(expected)))
            checks["defect2"] += 1
        if m >= 4:
            for a in range(1, m - 3):
                core = closed_core_polynomial(m, m - 3, a)
                expected = combined(
                    counter(gaussian_polynomial(m + 1, 3)),
                    shifted(counter(gaussian_polynomial(m, 2)), m - 1),
                    shifted(collections.Counter({0: -1, 1: -1}), 3 * m - 6),
                )
                require(core == expected, (m, "defect three", a, sparse(core), sparse(expected)))
                checks["defect3"] += 1
    return {"symbolic_specialization_cells": dict(sorted(checks.items())),
            "orders": [2, 12],
            "defect_zero_one_two_three_old_formulas_recovered": True}


def obstruction_replay() -> dict:
    D = "101010"
    target, actual = collections.Counter(), collections.Counter()
    for j in range(2, 4):
        for a in range(1, j):
            image = raw_nested_image(D, j, a)
            target[statistics(D)["U"] + j + a] += 1
            actual[statistics(image)["U"]] += 1
    defect = difference(target, actual)
    require(defect == collections.Counter({6: 1, 5: -1}), defect)
    return {
        "fixed_D": D,
        "fixed_D_signed_defect_x": sparse(defect),
        "fixed_D_zero_defect": False,
        "fixed_suffix_star_height_one_source_q": [[1, 1]],
        "fixed_suffix_star_height_one_actual_q": [[0, 1]],
        "fixed_suffix_source_actual_polynomials_equal": False,
        "pointwise_residual_vanishing": False,
        "a_zero_is_only_an_algebraic_extension": True,
    }


def build_analysis() -> dict:
    orders = []
    numeric_rows = []
    for m in CENSUS_ORDERS:
        order, rows = order_replay(m)
        orders.append(order)
        numeric_rows.extend(rows)
    totals = {
        key: sum(order[key] for order in orders)
        for key in ("nested_records", "fixed_numeric_cells", "fixed_middle_cells",
                    "fixed_MV_layers", "reconstructed_side_records",
                    "per_dyck_nonzero_defect_groups",
                    "per_outer_mark_nonzero_defect_groups")
    }
    require(totals["nested_records"] == 18277, totals)
    require(totals["fixed_numeric_cells"] == 120, totals)
    require(totals["fixed_middle_cells"] == 1398, totals)
    require(totals["reconstructed_side_records"] == 36554, totals)
    convolution = convolution_replay()
    specializations = extreme_and_old_slice_replay()
    obstructions = obstruction_replay()
    return {
        "round": ROUND, "documentation_section": SECTION,
        "construction": "primitive cyclic blocks MZU/MUZ, weak-composition reconstruction, and q-binomial convolution",
        "proof_scope": {
            "fixed_MV_layer": "for every Dyck M and nonempty-component Dyck V, the source and actual aggregate q-polynomials are equal",
            "source_exponent": "ell(MZU)+a(N-r-c(Z))-P",
            "actual_exponent": "ell(MUZ)+a(N-r-1)-c(U)-P",
            "closed_core": "q^(a(m-j))*sum_C G_(m-a,C)(q)*[C-j+2a choose a]_(q^-1)",
            "full_polynomial": "T_(m,j,a)=V_(m,j,a)=x^(binomial(m,2)+j+a)*closed_core(x^(-1))",
            "actual_a_shift": "V_(m,j,a+1)=xV_(m,j,a) whenever both marks are legal",
            "common_target": "P_m=Q_(m,1)+Q_(m,2) for every m>=1",
            "q_Raney_slice": "candidates 234.A and 234.B hold for d=1 and every m>=1",
        },
        "convolution_replay": convolution,
        "raw_nested_replay": {"orders": list(CENSUS_ORDERS), "rows": orders, "totals": totals},
        "fixed_numeric_rows": numeric_rows,
        "old_slice_specializations": specializations,
        "obstructions": obstructions,
        "summary": {
            **totals,
            "convolution_cells": convolution["convolution_cells"],
            "direct_weak_composition_cells": convolution["direct_weak_composition_cells"],
            "cyclic_block_source_actual_identities_proved": True,
            "weak_composition_reconstruction_bijection_proved": True,
            "q_binomial_convolution_telescope_proved": True,
            "fixed_MV_layer_source_actual_aggregate_equality_proved": True,
            "arbitrary_fixed_numeric_mark_zero_defect_proved": True,
            "arbitrary_fixed_middle_word_zero_defect_proved": True,
            "arbitrary_component_defect_vanishing_proved": True,
            "actual_aggregate_a_shift_all_orders_proved": True,
            "global_depth_two_zero_defect_proved": True,
            "common_target_value_Pm_equals_Qm1_plus_Qm2_proved": True,
            "candidate234A_depth_one_proved": True,
            "candidate234B_depth_one_proved": True,
            "pointwise_residual_vanishing": False,
            "fixed_D_zero_defect": False,
            "fixed_suffix_source_actual_polynomials_equal": False,
            "short_Gaussian_formula_proved": False,
            "candidate234_general_depth_proved": False,
            "arbitrary_k_kernel_formula_proved": False,
            "target_four_branch_recursion_proved": False,
            "general_marginal_proved": False,
            "natural_area_partner_found": False,
            "original_problem_solved": False,
            "third_party_pdf_or_full_text_saved": False,
            "package_created": False, "branch01_touched": False,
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
