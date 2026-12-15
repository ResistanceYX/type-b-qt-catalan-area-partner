"""Round 266: delta-four bounded-excess catalog and external residuals.

The arbitrary-order result is a complete record catalog, the source offset
sigma=t-ell(D), and exact two-stage residuals written with the seven Dyck
segments X,C,Y,A,S,B,R.  The actual polynomial is consequently an explicit
external-residual sum.  Finite zero defects are regression evidence only:
no delta-four transport, Laurent closed form, base permutation, or adjacent-b
cycle basis is claimed.  No saved target or solver is used by the construction.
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

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-three-delta-four-external-residual-catalog.json"
ROUND = 266
SECTION = 272
REPLAY_ORDERS = tuple(range(6, 13))
SOURCE_ORDERS = tuple(range(6, 11))
GENERAL_ORDERS = tuple(range(2, 10))
BOUNDARY_A_ORDERS = tuple(range(2, 13))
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


def inner_pair_source_closed_form(m: int, a: int, b: int) -> collections.Counter:
    require(type(m) is int and type(a) is int and type(b) is int and
            m >= 0 and 1 <= b < a, (m, a, b))
    answer = collections.Counter()
    shift = m * (m - 1) // 2 + 2 * a + 1 + b
    for c in range(a + 1, m + 1):
        for defect, coefficient in ell_component_polynomial(m, c):
            for t in range(c - a):
                answer[shift - defect + t] += coefficient
    return counter(answer.items())


def inner_pair_source_direct(m: int, a: int, b: int) -> collections.Counter:
    require(type(m) is int and type(a) is int and type(b) is int and
            m >= 0 and 1 <= b < a, (m, a, b))
    answer = collections.Counter()
    for word in dyck_words(m):
        source_u = statistics(word)["U"]
        for j in range(a + 1, components(word) + 1):
            answer[source_u + j + a + b] += 1
    return counter(answer.items())


def parameters(m: int, b: int) -> tuple[int, int]:
    require(type(m) is int and m >= 6 and type(b) is int, (m, b))
    a = m - 4
    require(1 <= b < a, (m, b))
    gamma = m * (m - 1) // 2 + 2 * m - 7 + b
    return a, gamma


def catalog_size(m: int) -> int:
    require(type(m) is int and m >= 6, m)
    return (m ** 3 + 6 * m ** 2 + 5 * m - 12) // 6


def excess_counts(m: int) -> tuple[int, int, int, int]:
    require(type(m) is int and m >= 6, m)
    n = m - 3
    return (4, 3 * (m - 1), m * (m - 1) - 2, n * (n + 4) * (n + 5) // 6)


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


def cell_replay(m: int, b: int, include_records: bool = True) -> dict:
    a, gamma = parameters(m, b)
    source, actual, shifted, coordinate_actual = (collections.Counter() for _ in range(4))
    histograms = [collections.Counter() for _ in range(4)]
    rows = []
    digest = hashlib.sha256()
    for key in catalog(m):
        certificate = record_certificate(m, key, b)
        source[certificate["source_x"]] += 1
        shifted[certificate["depth_two_shifted_x"]] += 1
        actual[certificate["actual_x"]] += 1
        coordinate_actual[gamma + certificate["actual_offset"]] += 1
        for histogram, name in zip(histograms, (
                "depth_two_residual", "third_cycle_residual",
                "normalized_depth_two_residual", "normalized_third_cycle_residual")):
            histogram[certificate[name]] += 1
        if include_records:
            rows.append(certificate)
        update_digest(digest, certificate)
    source = counter(source.items())
    shifted = counter(shifted.items())
    actual = counter(actual.items())
    coordinate_actual = counter(coordinate_actual.items())
    require(source == source_polynomial(m, b), (m, b, "catalog source"))
    require(source == bounded_excess_source(m, 4, b), (m, b, "bounded source"))
    require(source == inner_pair_source_closed_form(m, a, b), (m, b, "G source"))
    require(source == shifted, (m, b, "proved depth-two replacement replay"))
    require(actual == coordinate_actual, (m, b, "coordinate actual"))
    defect = difference(source, actual)
    interface = difference(shifted, actual)
    require(interface == defect, (m, b, "external residual interface"))
    return {
        "m": m, "a": a, "b": b, "gamma": gamma, "records": len(catalog(m)),
        "source_x": sparse(source), "depth_two_shifted_x": sparse(shifted),
        "actual_x": sparse(actual), "coordinate_actual_x": sparse(coordinate_actual),
        "source_minus_depth_two_shifted_x": sparse(difference(source, shifted)),
        "source_minus_actual_x": sparse(defect),
        "external_residual_interface_x": sparse(interface),
        "depth_two_residual_histogram": sparse(histograms[0]),
        "third_cycle_residual_histogram": sparse(histograms[1]),
        "normalized_depth_two_residual_histogram": sparse(histograms[2]),
        "normalized_third_cycle_residual_histogram": sparse(histograms[3]),
        "finite_zero_defect_regression": not defect,
        "source_actual_equality_proved_by_this_cell": False,
        "record_permutation_constructed": False,
        "records_sha256": digest.hexdigest(),
        "record_rows": rows,
    }


def source_replay() -> dict:
    rows = []
    digest = hashlib.sha256()
    for m in SOURCE_ORDERS:
        a = m - 4
        for b in range(1, a):
            direct = inner_pair_source_direct(m, a, b)
            bounded = bounded_excess_source(m, 4, b)
            gaussian = inner_pair_source_closed_form(m, a, b)
            catalog_source = source_polynomial(m, b)
            require(direct == bounded == gaussian == catalog_source,
                    (m, b, "source replay"))
            row = {"m": m, "a": a, "b": b, "records": sum(direct.values()),
                   "source_direct_x": sparse(direct),
                   "bounded_excess_x": sparse(bounded), "G_closed_x": sparse(gaussian),
                   "catalog_source_x": sparse(catalog_source),
                   "direct_minus_catalog_x": sparse(difference(direct, catalog_source))}
            update_digest(digest, row)
            rows.append(row)
    require(len(rows) == 15 and sum(row["records"] for row in rows) == 2954,
            "source replay totals")
    return {"orders": list(SOURCE_ORDERS), "cells": len(rows),
            "records": sum(row["records"] for row in rows), "rows": rows,
            "rows_sha256": digest.hexdigest()}


def catalog_coverage_replay() -> dict:
    rows = []
    digest = hashlib.sha256()
    for m in REPLAY_ORDERS:
        a = m - 4
        direct = {(word, j) for word in dyck_words(m)
                  for j in range(a + 1, components(word) + 1)}
        represented = {record_word(key, m) for key in catalog(m)}
        require(direct == represented and len(catalog(m)) == len(direct),
                (m, len(direct), len(represented), len(catalog(m))))
        counts = excess_counts(m)
        require(sum(counts) == len(direct) == catalog_size(m), (m, counts, len(direct)))
        row = {"m": m, "a": a, "legal_D_j_pairs": len(direct),
               "catalog_D_j_pairs": len(represented), "exact_coverage": True,
               "excess_0_to_3_records": list(counts),
               "catalog_size_formula_value": catalog_size(m),
               "pairs": sorted([word, j] for word, j in sorted(direct))}
        update_digest(digest, row)
        rows.append(row)
    require(sum(row["legal_D_j_pairs"] for row in rows) == 1610,
            "catalog coverage total")
    return {"orders": list(REPLAY_ORDERS), "rows": rows,
            "legal_D_j_pairs": sum(row["legal_D_j_pairs"] for row in rows),
            "rows_sha256": digest.hexdigest()}


def general_external_replay() -> dict:
    """Cross-check the seven-segment formula on every legal chain through order nine."""
    digest = hashlib.sha256()
    records = 0
    order_rows = []
    for m in GENERAL_ORDERS:
        order_records = 0
        for word in dyck_words(m):
            UD = statistics(word)["U"]
            for j in range(3, components(word) + 1):
                for a in range(2, j):
                    for b in range(1, a):
                        normal = direct_normal_form(word, j, a, b)
                        external = external_residuals(word, j, a, b)
                        direct = (UD + j + a - normal["U2"], normal["residual"])
                        require(external[:2] == direct,
                                (m, word, j, a, b, external, direct))
                        update_digest(digest, {
                            "D": word, "chain": [j, a, b],
                            "direct_r2_r3": list(direct),
                            "external_DL_DR_H": list(external[2:]),
                        })
                        order_records += 1
        order_rows.append({"m": m, "records": order_records})
        records += order_records
    require(records == 13378, records)
    return {"orders": list(GENERAL_ORDERS), "order_rows": order_rows,
            "records": records, "records_sha256": digest.hexdigest(),
            "formula": "r2=a-DL2-DR2-H2 and r3=b-DL3-DR3-H3",
            "arbitrary_order_proof_is_in_section": SECTION}


def boundary_analysis() -> dict:
    star_rows = []
    for t in range(4):
        certificate = record_certificate(6, ("S", t), 1)
        star_rows.append({"t": t, "source_offset": certificate["source_offset"],
                          "actual_offset": certificate["actual_offset"],
                          "r2": certificate["depth_two_residual"],
                          "r3": certificate["third_cycle_residual"]})
    boundary_rows = []
    for a in BOUNDARY_A_ORDERS:
        m = a + 4
        key = ("WW", 0, a - 1, 0)
        certificate = record_certificate(m, key, 1)
        require(certificate["normalized_depth_two_residual"] == -2 and
                certificate["normalized_third_cycle_residual"] == 1,
                (a, certificate))
        boundary_rows.append({
            "a": a, "m": m, "key": record_key(key),
            "normalized_r2": certificate["normalized_depth_two_residual"],
            "normalized_r3": certificate["normalized_third_cycle_residual"],
            "single_double_additive_prediction_r3": 0,
            "D": certificate["D"], "j": certificate["j"],
        })
    return {
        "star_layer_obstruction": {
            "source_offsets": [0, 1, 2, 3],
            "actual_offset_formula": "(a+1-b)*t-3*a",
            "smallest_actual_offset": "-3*a",
            "smallest_source_offset": 0,
            "per_excess_only_transport_possible": False,
            "m_six_b_one_rows": star_rows,
        },
        "A_boundary_nonadditive_family": {
            "records": boundary_rows,
            "formula": "for every a>=2, WW at positions (0,a-1), t=0, b=1 has (R2',R3')=(-2,1)",
            "single_double_additive_prediction": 0,
            "additive_block_weights_suffice": False,
        },
        "semi_length_four_primitive_blocks": list(SEMI_FOUR),
        "delta_four_base_permutation_constructed": False,
        "delta_four_adjacent_b_cycle_basis_constructed": False,
        "returned_to_general_two_stage_external_residual_interface": True,
        "finite_failures_do_not_disprove_aggregate_transport": True,
    }


def explicit_examples() -> dict:
    smallest = cell_replay(6, 1, include_records=True)
    require(smallest["records"] == 75 and smallest["finite_zero_defect_regression"],
            "smallest delta-four cell")
    boundary = record_certificate(8, ("WW", 0, 3, 0), 1)
    require(boundary["normalized_third_cycle_residual"] == 1, boundary)
    return {
        "smallest_delta_four_cell": smallest,
        "A_boundary_record_m_eight": boundary,
        "finite_equality_is_not_registered_as_transport": True,
    }


def build_analysis() -> dict:
    cells = []
    order_rows = []
    for m in REPLAY_ORDERS:
        order_cells = [cell_replay(m, b, include_records=True) for b in range(1, m - 4)]
        require(all(not row["source_minus_actual_x"] for row in order_cells),
                (m, "finite zero-defect regression"))
        cells.extend(order_cells)
        order_rows.append({"m": m, "cells": len(order_cells),
                           "records": sum(row["records"] for row in order_cells),
                           "all_source_actual_defects_empty":
                               all(not row["source_minus_actual_x"] for row in order_cells)})
    totals = {"coordinate_cells": len(cells),
              "coordinate_records": sum(row["records"] for row in cells),
              "finite_zero_defect_cells": sum(row["finite_zero_defect_regression"] for row in cells)}
    require(totals == {"coordinate_cells": 28, "coordinate_records": 8134,
                       "finite_zero_defect_cells": 28}, totals)
    source = source_replay()
    coverage = catalog_coverage_replay()
    general = general_external_replay()
    boundaries = boundary_analysis()
    return {
        "round": ROUND, "documentation_section": SECTION,
        "construction": "complete delta=4 bounded-excess catalog with seven-segment external residuals",
        "proof_scope": {
            "catalog": "excess 0,1,2,3 is completely parameterized by stars, bounded primitive blocks, positions, and t",
            "source_coordinate": "source offset is sigma=t-ell(D) for every catalog record",
            "residuals": "r2=a-DL2-DR2-H2 and r3=b-DL3-DR3-H3 use only X,C,Y,A,S,B,R coordinate counters",
            "actual_interface": "actual offset is sigma-r2-r3; equivalently use the depth-two shifted sum minus sum x^(U(z2)+b)(1-x^(-r3))",
            "boundary": "per-excess transport and additive single-double residual weights are excluded as proof strategies; aggregate transport is not disproved",
            "not_proved": "delta=4 source-actual transport, its Laurent closed form, base permutation, adjacent-b cycle basis, arbitrary fixed inner pairs, T_(m,3)=Q_(m,3), and candidate d=2 targets remain unproved",
        },
        "coordinate_replay": {"orders": list(REPLAY_ORDERS), "order_rows": order_rows,
                              "totals": totals, "cells": cells},
        "source_replay": source,
        "catalog_coverage": coverage,
        "general_external_coordinate_replay": general,
        "boundary_analysis": boundaries,
        "explicit_examples": explicit_examples(),
        "summary": {
            **totals,
            "source_cells_checked": source["cells"],
            "source_records_checked": source["records"],
            "catalog_D_j_pairs_checked": coverage["legal_D_j_pairs"],
            "general_external_records_checked": general["records"],
            "delta_four_catalog_all_orders_proved": True,
            "delta_four_source_offsets_all_orders_proved": True,
            "seven_segment_external_residuals_all_orders_proved": True,
            "delta_four_external_residual_interface_all_orders_proved": True,
            "per_excess_only_transport_obstruction_all_orders_proved": True,
            "nonadditive_A_boundary_family_all_orders_proved": True,
            "delta_four_source_actual_transport_all_orders_proved": False,
            "delta_four_Laurent_closed_form_proved": False,
            "delta_four_base_permutation_constructed": False,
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
