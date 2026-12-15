"""Independent round-263 verifier using only the Python standard library.

Rebuild balanced words, Raney factors, U, nested cycles, the external-coordinate
residual, inner-pair source polynomials and the G recurrence from scratch.
No project module is imported and no saved target is read by the construction.
Finite zero-defect inner-pair layers are regression evidence, not proof scope.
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


def shifted(values: collections.Counter, amount: int) -> collections.Counter:
    require(type(amount) is int, amount)
    return counter((exponent + amount, coefficient)
                   for exponent, coefficient in values.items())


def combined(*terms: collections.Counter) -> collections.Counter:
    answer = collections.Counter()
    for term in terms:
        answer.update(term)
    return counter(answer.items())


def difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = counter(left.items())
    answer.subtract(right)
    return counter(answer.items())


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
    return tuple(sorted(word for word in words(n) if depth(word) == 0))


@lru_cache(maxsize=None)
def layer_distributions(n: int) -> tuple[collections.Counter, ...]:
    layers = tuple(collections.Counter() for _ in range(n + 1))
    for word in words(n):
        layers[depth(word)][statistics(word)["U"]] += 1
    return layers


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
def raney_rebuild(factors) -> str:
    factors = tuple(factors)
    require(len(factors) % 2 == 1, factors)
    d = (len(factors) - 1) // 2
    require(all(depth(factor) == 0 and factor.count("0") == factor.count("1")
                for factor in factors), factors)
    if d == 0:
        return factors[0]
    answer = ""
    for i in range(d):
        answer += factors[i] + "0"
    answer += factors[d]
    for i in range(d):
        answer += "1" + factors[d + i + 1]
    return answer


def strict_chains(c: int, d: int):
    require(type(c) is int and type(d) is int and c >= 0 and d >= 0, (c, d))
    if d == 0:
        yield ()
        return
    for ascending in itertools.combinations(range(1, c + 1), d):
        yield tuple(reversed(ascending))


def central_cycle(word: str, a: int) -> str:
    factors = list(raney_decomposition(word))
    d = depth(word)
    primitives = dyck_components(factors[d])
    require(type(a) is int and 1 <= a <= len(primitives), (word, a))
    P = "".join(primitives[:a - 1])
    A = primitives[a - 1][1:-1]
    S = "".join(primitives[a:])
    image = raney_rebuild(tuple(factors[:d] + [S, P, A] + factors[d + 1:]))
    require(depth(image) == d + 1, (word, a, image))
    return image


def nested_cycle(word: str, chain: tuple[int, ...]) -> str:
    require(depth(word) == 0, word)
    image = word
    previous = components(word) + 1
    for a in chain:
        require(1 <= a < previous, (word, chain, a, previous))
        image = central_cycle(image, a)
        previous = a
    return image


def nested_inverse(image: str) -> tuple[str, tuple[int, ...]]:
    word = image
    reversed_chain = []
    while depth(word) > 0:
        d = depth(word)
        factors = list(raney_decomposition(word))
        S, P, A = factors[d - 1], factors[d], factors[d + 1]
        reversed_chain.append(components(P) + 1)
        central = P + "1" + A + "0" + S
        prefix = tuple(factors[:d - 1] + [central] + factors[d + 2:])
        word = raney_rebuild(prefix)
    chain = tuple(reversed(reversed_chain))
    require(nested_cycle(word, chain) == image, (image, word, chain))
    return word, chain


@lru_cache(maxsize=None)
def gaussian_polynomial(n: int, k: int) -> tuple:
    require(type(n) is int and type(k) is int and n >= 0 and k >= 0, (n, k))
    if k > n:
        return ()
    if k == 0 or k == n:
        return ((0, 1),)
    values = collections.Counter()
    for exponent, coefficient in gaussian_polynomial(n - 1, k - 1):
        values[exponent] += coefficient
    for exponent, coefficient in gaussian_polynomial(n - 1, k):
        values[exponent + k] += coefficient
    return tuple(sorted((exponent, coefficient) for exponent, coefficient in values.items()
                        if coefficient))


def source_chain_polynomial(m: int, d: int) -> collections.Counter:
    answer = collections.Counter()
    shift = d * (d + 1) // 2
    for D in dyck_words(m):
        UD = statistics(D)["U"]
        for exponent, coefficient in gaussian_polynomial(components(D), d):
            answer[UD + shift + exponent] += coefficient
    return counter(answer.items())


@lru_cache(maxsize=None)
def ell_component_polynomial(n: int, c: int) -> tuple:
    """Independent G recurrence, returning G_(n,c)(q) as sparse exponents."""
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
    return tuple(sorted((exponent, coefficient) for exponent, coefficient in values.items()
                        if coefficient))


def penalty_step(value: int) -> int:
    require(type(value) is int, value)
    return 2 * int(value <= 0) + int(value == 1)


def cycle_data(factors, mark: int) -> dict:
    factors = tuple(factors)
    require(len(factors) % 2 == 1, factors)
    d = (len(factors) - 1) // 2
    central_components = dyck_components(factors[d])
    require(type(mark) is int and 0 <= mark < len(central_components), (factors, mark))
    P = "".join(central_components[:mark])
    A = central_components[mark][1:-1]
    S = "".join(central_components[mark + 1:])
    X = "".join(factors[i] + "0" for i in range(d))
    Y = "".join("1" + factors[d + i + 1] for i in range(d))
    source = raney_rebuild(factors)
    require(source == X + P + "1" + A + "0" + S + Y, (factors, mark))
    target_factors = factors[:d] + (S, P, A) + factors[d + 1:]
    target = raney_rebuild(target_factors)
    require(target == X + S + "0" + P + "1" + A + Y, (factors, mark))
    require(raney_decomposition(target) == target_factors, (factors, mark))
    require(depth(target) == d + 1, (factors, mark))
    return {"d": d, "factors": factors, "mark": mark, "P": P, "A": A, "S": S,
            "X": X, "Y": Y, "source": source, "target": target,
            "target_factors": target_factors}


def external_coordinates(data: dict) -> tuple[tuple[int, ...], tuple[int, ...]]:
    central = data["P"] + "1" + data["A"] + "0" + data["S"]
    b = b_values(data["source"])
    left_size = data["X"].count("1")
    central_size = central.count("1")
    left = b[:left_size]
    right = b[left_size + central_size:]
    require(len(left) + central_size + len(right) == len(b), data)
    return left, right


def residual_components(factors, mark: int) -> dict:
    data = cycle_data(factors, mark)
    d = data["d"]
    left, right = external_coordinates(data)
    L = collections.Counter(left)
    R = collections.Counter(right)
    p = b_values(data["P"])
    a = b_values(data["A"])
    DL = (sum(L[t - d - 1] - L[t - d + 1] for t in p)
          + sum(L[t - d] - L[t - d + 2] for t in a)
          + L[-d] - L[2 - d])
    DR = (sum(R[t - d - 2] - R[t - d] for t in p)
          + sum(R[t - d - 1] - R[t - d + 1] for t in a)
          + R[-d - 1] - R[1 - d])
    H = (sum(penalty_step(t - d) for t in p)
         + sum(penalty_step(t + 1 - d) for t in a)
         + penalty_step(1 - d))
    source_U = statistics(data["source"])["U"]
    target_U = statistics(data["target"])["U"]
    residual = source_U + mark + 1 - target_U
    require(residual == mark + 1 - DL - DR - H,
            (factors, mark, residual, DL, DR, H))
    return {**data, "source_U": source_U, "target_U": target_U,
            "left_crossing": DL, "right_crossing": DR,
            "central_penalty": H, "residual": residual}


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-three-inner-pair-cycle-interface.json"
ROUND = 263
SECTION = 269
CENSUS_ORDERS = tuple(range(1, 10))


def split_third_mark(P: str, b: int) -> tuple[str, str, str]:
    factors = dyck_components(P)
    require(type(b) is int and 1 <= b <= len(factors), (P, b))
    return ("".join(factors[:b - 1]), factors[b - 1][1:-1], "".join(factors[b:]))


@lru_cache(maxsize=None)
def depth_three_normal_form(word: str, j: int, a: int, b: int) -> dict:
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
    require(z2 == nested_cycle(word, (j, a)), (word, j, a, b, z2))
    require(z3 == nested_cycle(word, (j, a, b)), (word, j, a, b, z3))
    require(z3 == central_cycle(z2, b), (word, j, a, b, z3))
    require(nested_inverse(z3) == (word, (j, a, b)), (word, j, a, b, z3))
    require(components(X) == b - 1 and components(Y) == a - b - 1 and
            components(P) == a - 1 and j == a + components(S) + 1,
            (word, j, a, b, X, Y, P, S))
    raney = raney_decomposition(z2)
    require(raney == (R, S, P, A, B), (word, j, a, b, raney))
    require(split_third_mark(P, b) == (X, C, Y), (word, j, a, b))
    local = residual_components(raney, b - 1)
    U2 = statistics(z2)["U"]
    U3 = statistics(z3)["U"]
    require(local["target"] == z3 and local["residual"] == U2 + b - U3,
            (word, j, a, b, local["residual"], U2, U3))
    return {
        "D": word, "chain": (j, a, b), "z2": z2, "z3": z3,
        "R": R, "S": S, "P": P, "X": X, "C": C, "Y": Y, "A": A, "B": B,
        "U_D": statistics(word)["U"], "U2": U2, "U3": U3,
        "source_x": statistics(word)["U"] + j + a + b,
        "depth_two_shift_x": U2 + b, "residual": local["residual"],
        "left_crossing": local["left_crossing"],
        "right_crossing": local["right_crossing"],
        "central_penalty": local["central_penalty"],
    }


def inner_pair_source_direct(m: int, a: int, b: int) -> collections.Counter:
    require(type(m) is int and type(a) is int and type(b) is int and
            m >= 0 and 1 <= b < a, (m, a, b))
    answer = collections.Counter()
    for D in dyck_words(m):
        UD = statistics(D)["U"]
        for j in range(a + 1, components(D) + 1):
            answer[UD + j + a + b] += 1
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


def residual_interface_polynomial(z2: str, b: int) -> collections.Counter:
    require(depth(z2) == 2, z2)
    P = raney_decomposition(z2)[2]
    require(type(b) is int and 1 <= b <= components(P), (z2, b))
    z3 = central_cycle(z2, b)
    U2 = statistics(z2)["U"]
    U3 = statistics(z3)["U"]
    return counter(((U2 + b, 1), (U3, -1)))


@lru_cache(maxsize=None)
def order_replay(m: int) -> dict:
    require(type(m) is int and m in CENSUS_ORDERS, m)
    groups = collections.defaultdict(lambda: {
        "source": collections.Counter(), "shifted": collections.Counter(),
        "closed": collections.Counter(), "actual": collections.Counter(),
        "interface": collections.Counter(), "residuals": collections.Counter(),
        "records": 0,
    })
    images2, images3 = set(), set()
    normal_digest = hashlib.sha256()
    depth_two_records = 0
    for D in dyck_words(m):
        for j in range(2, components(D) + 1):
            for a in range(1, j):
                z2 = nested_cycle(D, (j, a))
                require(z2 not in images2 and depth(z2) == 2, (m, D, j, a, z2))
                images2.add(z2)
                depth_two_records += 1
                P = raney_decomposition(z2)[2]
                require(components(P) == a - 1, (m, D, j, a, P))
                for b in range(1, a):
                    row = depth_three_normal_form(D, j, a, b)
                    z3 = row["z3"]
                    require(z3 not in images3 and depth(z3) == 3,
                            (m, D, j, a, b, z3))
                    images3.add(z3)
                    group = groups[(a, b)]
                    group["source"][row["source_x"]] += 1
                    group["shifted"][row["depth_two_shift_x"]] += 1
                    group["actual"][row["U3"]] += 1
                    group["interface"].update(residual_interface_polynomial(z2, b))
                    group["residuals"][row["residual"]] += 1
                    group["records"] += 1
                    update_digest(normal_digest, {
                        "D": D, "chain": [j, a, b], "z2": z2, "z3": z3,
                        "R": row["R"], "S": row["S"], "X": row["X"],
                        "C": row["C"], "Y": row["Y"], "A": row["A"], "B": row["B"],
                        "source_x": row["source_x"],
                        "depth_two_shift_x": row["depth_two_shift_x"],
                        "actual_x": row["U3"], "residual": row["residual"],
                        "left_crossing": row["left_crossing"],
                        "right_crossing": row["right_crossing"],
                        "central_penalty": row["central_penalty"],
                    })
    require(images2 == {z for z in words(m) if depth(z) == 2},
            (m, "depth-two coverage"))
    require(images3 == {z for z in words(m) if depth(z) == 3},
            (m, "depth-three coverage"))
    rows = []
    global_source, global_actual, global_interface = (collections.Counter() for _ in range(3))
    finite_zero_cells = 0
    for (a, b) in sorted(groups):
        group = groups[(a, b)]
        for key in ("source", "shifted", "actual", "interface", "residuals"):
            group[key] = counter(group[key].items())
        group["closed"] = inner_pair_source_closed_form(m, a, b)
        require(group["source"] == inner_pair_source_direct(m, a, b),
                (m, a, b, "direct inner-pair source"))
        require(group["source"] == group["shifted"],
                (m, a, b, "depth-two actual shift replacement"))
        require(group["source"] == group["closed"],
                (m, a, b, "G-q-integer closed form"))
        defect = difference(group["source"], group["actual"])
        require(group["interface"] == defect,
                (m, a, b, "exact residual interface"))
        finite_zero_cells += int(not defect)
        # This zero-defect comparison is finite regression, not proof scope.
        require(not defect, (m, a, b, "finite inner-pair transport regression", sparse(defect)))
        rows.append({
            "a": a, "b": b, "records": group["records"],
            "source_direct_x": sparse(group["source"]),
            "depth_two_actual_shifted_x": sparse(group["shifted"]),
            "source_G_closed_x": sparse(group["closed"]),
            "actual_depth_three_x": sparse(group["actual"]),
            "source_minus_depth_two_shift_x": sparse(difference(group["source"], group["shifted"])),
            "source_minus_G_closed_x": sparse(difference(group["source"], group["closed"])),
            "source_minus_actual_x": sparse(defect),
            "residual_interface_x": sparse(group["interface"]),
            "residual_histogram": sparse(group["residuals"]),
            "finite_inner_pair_transport_closed": not defect,
        })
        global_source.update(group["source"])
        global_actual.update(group["actual"])
        global_interface.update(group["interface"])
    global_source = counter(global_source.items())
    global_actual = counter(global_actual.items())
    global_interface = counter(global_interface.items())
    gaussian_source = source_chain_polynomial(m, 3)
    layers = layer_distributions(m)
    Q3 = layers[3] if len(layers) > 3 else collections.Counter()
    require(global_source == gaussian_source, (m, "global Gaussian source sum"))
    require(global_actual == Q3, (m, "global actual depth-three sum"))
    require(global_interface == difference(global_source, Q3),
            (m, "global residual decomposition"))
    # Finite global regression only; the arbitrary-order assertion is the interface.
    require(global_source == Q3, (m, "finite global depth-three transport regression"))
    return {
        "m": m, "depth_two_records": depth_two_records,
        "depth_three_records": len(images3), "inner_pair_cells": len(rows),
        "finite_zero_inner_pair_cells": finite_zero_cells,
        "normal_form_and_residual_sha256": normal_digest.hexdigest(),
        "inner_pair_rows": rows,
        "T3_direct_x": sparse(global_source),
        "T3_Gaussian_x": sparse(gaussian_source), "Q3_x": sparse(Q3),
        "global_residual_interface_x": sparse(global_interface),
        "global_source_minus_actual_finite_x": sparse(difference(global_source, Q3)),
        "depth_two_coverage_verified": True, "depth_three_coverage_verified": True,
        "finite_zero_defects_are_not_arbitrary_order_proof": True,
    }


def cross_chain_cancellation() -> dict:
    """The smallest fixed-inner-pair cancellation, separated by outer j."""
    by_j = collections.defaultdict(lambda: [collections.Counter(), collections.Counter(), []])
    for D in dyck_words(4):
        for j in (3, 4):
            if components(D) < j:
                continue
            row = depth_three_normal_form(D, j, 2, 1)
            by_j[j][0][row["source_x"]] += 1
            by_j[j][1][row["U3"]] += 1
            by_j[j][2].append({
                "D": D, "j": j, "z2": row["z2"], "z3": row["z3"],
                "source_x": row["source_x"], "actual_x": row["U3"],
                "residual": row["residual"],
            })
    rows = []
    total_source, total_actual = collections.Counter(), collections.Counter()
    for j in sorted(by_j):
        source, actual, records = by_j[j]
        source, actual = counter(source.items()), counter(actual.items())
        defect = difference(source, actual)
        rows.append({"j": j, "source_x": sparse(source), "actual_x": sparse(actual),
                     "source_minus_actual_x": sparse(defect), "records": records})
        total_source.update(source)
        total_actual.update(actual)
    total_source, total_actual = counter(total_source.items()), counter(total_actual.items())
    require(rows[0]["source_minus_actual_x"] == [[12, 1], [13, -1]], rows[0])
    require(rows[1]["source_minus_actual_x"] == [[12, -1], [13, 1]], rows[1])
    require(total_source == total_actual == counter(((9, 1), (10, 1), (11, 1), (12, 1), (13, 1))),
            (sparse(total_source), sparse(total_actual)))
    partners = []
    for D, j in (("11001010", 3), ("10101010", 4)):
        row = depth_three_normal_form(D, j, 2, 1)
        partners.append({"D": D, "j": j, "z2": row["z2"], "z3": row["z3"],
                         "source_chain_x": row["source_x"],
                         "interface_source_x": row["depth_two_shift_x"],
                         "actual_x": row["U3"], "residual": row["residual"]})
    require([(row["interface_source_x"], row["actual_x"]) for row in partners] ==
            [(12, 13), (13, 12)], partners)
    return {
        "m": 4, "a": 2, "b": 1, "outer_j_rows": rows,
        "aggregate_source_x": sparse(total_source),
        "aggregate_actual_x": sparse(total_actual),
        "aggregate_source_minus_actual_x": sparse(difference(total_source, total_actual)),
        "cross_chain_partners": partners,
        "fixed_inner_pair_zero_defect_proved_by_this_example": False,
        "global_depth_three_transport_proved_by_this_example": False,
    }


def build_analysis() -> dict:
    orders = [order_replay(m) for m in CENSUS_ORDERS]
    cancellation = cross_chain_cancellation()
    totals = {
        key: sum(order[key] for order in orders)
        for key in ("depth_two_records", "depth_three_records", "inner_pair_cells",
                    "finite_zero_inner_pair_cells")
    }
    require(totals == {
        "depth_two_records": 18277, "depth_three_records": 13378,
        "inner_pair_cells": 84, "finite_zero_inner_pair_cells": 84,
    }, totals)
    return {
        "round": ROUND, "documentation_section": SECTION,
        "construction": "fixed-inner-pair aggregation, explicit depth-three Raney blocks, and the depth-two external-cycle residual interface",
        "proof_scope": {
            "normal_form": "D=X(1C0)Y(1A0)S(1B0)R maps to R0S0Y0X1C1A1B, with j=a+c(S)+1",
            "inner_pair_source": "T3_(m,a,b)=x^b sum_(j>a)V_(m,j,a) for every order by round 261",
            "source_closed_form": "T3_(m,a,b)=x^(binom(m,2)+2a+1+b)sum_(C>a)G_(m,C)(x^-1)[C-a]_x",
            "actual_interface": "V3_(m,a,b)=sum_(c(P)=a-1)x^(U(z)+b-r_b(z))",
            "defect_interface": "T3_(m,a,b)-V3_(m,a,b)=sum_(c(P)=a-1)x^(U(z)+b)(1-x^(-r_b(z)))",
            "global_defect": "sum over a,b of the displayed inner-pair interfaces is exactly T_(m,3)-Q_(m,3)",
            "not_proved": "vanishing of any fixed-inner-pair interface for arbitrary m, and hence T_(m,3)=Q_(m,3), remains unproved",
        },
        "order_replay": {"orders": list(CENSUS_ORDERS), "rows": orders, "totals": totals},
        "cross_chain_cancellation": cancellation,
        "summary": {
            **totals,
            "residual_formula_checks": totals["depth_three_records"],
            "normal_form_checks": totals["depth_three_records"],
            "G_closed_form_checks": totals["inner_pair_cells"],
            "depth_three_normal_form_all_orders_proved": True,
            "inner_pair_source_aggregation_all_orders_proved": True,
            "inner_pair_source_G_closed_form_all_orders_proved": True,
            "depth_two_actual_shift_replacement_all_orders_proved": True,
            "inner_pair_residual_interface_all_orders_proved": True,
            "global_residual_decomposition_all_orders_proved": True,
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
            "finite_inner_pair_zero_defects_are_not_proof": True,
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
