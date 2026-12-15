"""Independent round-264 verifier using only the Python standard library.

No project module is imported.  Dyck words, coordinates, U, the G triangle,
source sums, direct depth-three blocks, catalog coverage, and the explicit
extreme permutations are recomputed here.  The canonical object intentionally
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


def ell(word: str) -> int:
    n = len(word) // 2
    return n * (n - 1) // 2 - statistics(word)["U"]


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


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-three-extreme-inner-defect-slices.json"
ROUND = 264
SECTION = 270
EXTREME_ORDERS = tuple(range(3, 36))
CATALOG_ORDERS = tuple(range(3, 13))
SOURCE_ORDERS = tuple(range(3, 10))


def counter(rows=()) -> collections.Counter:
    answer = collections.Counter()
    for exponent, coefficient in rows:
        answer[exponent] += coefficient
    return collections.Counter({key: value for key, value in answer.items() if value})


def difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = counter(left.items())
    answer.subtract(right)
    return counter(answer.items())


def interval(start: int, length: int) -> collections.Counter:
    require(type(start) is int and type(length) is int and length >= 0, (start, length))
    return collections.Counter({start + i: 1 for i in range(length)})


def deltas_for_order(m: int) -> tuple[int, ...]:
    require(type(m) is int and m >= 3, m)
    return (1,) if m == 3 else (1, 2)


def extreme_catalog(m: int, delta: int) -> tuple[dict, ...]:
    """All legal (D,j), before choosing b, for delta=m-a in {1,2}."""
    require(type(m) is int and m >= 3 and delta in deltas_for_order(m), (m, delta))
    star = "10" * m
    if delta == 1:
        return ({"family": "star", "s": 0, "D": star, "j": m},)
    rows = [{"family": "star", "s": 0, "D": star, "j": m - 1},
            {"family": "star", "s": 0, "D": star, "j": m}]
    for s in range(m - 1):
        word = "10" * s + "1100" + "10" * (m - s - 2)
        rows.append({"family": "one_double", "s": s, "D": word, "j": m - 1})
    return tuple(rows)


def record_key(row: dict) -> str:
    return ("S" if row["family"] == "star" else "W" + str(row["s"])) + ";j=" + str(row["j"])


def source_exponent_formula(m: int, delta: int, row: dict, b: int) -> int:
    base = m * (m - 1) // 2
    if delta == 1:
        return base + 2 * m - 1 + b
    beta = base + m - 2 + b
    if row["family"] == "star":
        return beta + (m - 1 if row["j"] == m - 1 else m)
    return beta + m - 2 - row["s"]


def actual_exponent_formula(m: int, delta: int, row: dict, b: int) -> int:
    """The proved coordinate table; delta two separates s<b and s>=b."""
    base = m * (m - 1) // 2
    if delta == 1:
        return base + 2 * m - 1 + b
    beta = base + m - 2 + b
    if row["family"] == "star":
        return beta + 1 if row["j"] == m - 1 else beta + m - b
    s = row["s"]
    if s == m - 2:
        return beta
    if s < b:
        return beta + m - s
    return beta + m - 1 - s


def extreme_closed_form(m: int, delta: int, b: int) -> collections.Counter:
    require(type(m) is int and type(delta) is int and type(b) is int and
            m >= 3 and delta in (1, 2) and delta <= m - 2 and 1 <= b < m - delta,
            (m, delta, b))
    base = m * (m - 1) // 2
    if delta == 1:
        return counter(((base + 2 * m - 1 + b, 1),))
    return interval(base + m - 2 + b, m + 1)


@lru_cache(maxsize=None)
def bounded_excess_source(m: int, delta: int, b: int) -> collections.Counter:
    """x^K sum_(e<delta) sum_(e(D)=e) x^(-ell(D))[delta-e]_x."""
    require(type(m) is int and type(delta) is int and type(b) is int and
            m >= 3 and 1 <= delta <= m - 2 and 1 <= b < m - delta,
            (m, delta, b))
    answer = collections.Counter()
    shift = m * (m - 1) // 2 + 2 * m - 2 * delta + 1 + b
    for excess in range(delta):
        # G_(m,m-e) is the proved component triangle; no large Dyck enumeration.
        for defect, coefficient in ell_component_polynomial(m, m - excess):
            for t in range(delta - excess):
                answer[shift - defect + t] += coefficient
    return counter(answer.items())


def expected_orders(m: int, b: int) -> tuple[list[str], list[str]]:
    star_adjacent, star_outer = "S;j=" + str(m - 1), "S;j=" + str(m)
    doubles = ["W" + str(s) + ";j=" + str(m - 1) for s in range(m - 1)]
    source = list(reversed(doubles)) + [star_adjacent, star_outer]
    actual = ([doubles[-1], star_adjacent] +
              [doubles[s] for s in range(m - 3, b - 1, -1)] +
              [star_outer] + [doubles[s] for s in range(b - 1, -1, -1)])
    return source, actual


def direct_normal_form(D: str, j: int, a: int, b: int) -> dict:
    """Block construction without the generic balanced-word membership enumerator."""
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


def depth_two_residual_formula(m: int, delta: int, row: dict, b: int) -> int:
    if delta == 1:
        return 0
    if row["family"] == "star":
        return m - 2 if row["j"] == m - 1 else 0
    return 0 if row["s"] == m - 2 else -1


def third_residual_formula(m: int, delta: int, row: dict, b: int) -> int:
    if delta == 1:
        return 0
    if row["family"] == "star":
        return 0 if row["j"] == m - 1 else b
    return -1 if row["s"] < b else 0


def record_certificate(m: int, delta: int, row: dict, b: int) -> dict:
    a = m - delta
    D, j = row["D"], row["j"]
    normal = direct_normal_form(D, j, a, b)
    require(components(D) == m - (0 if row["family"] == "star" else 1),
            (m, delta, row))
    if row["family"] == "one_double":
        require(ell(D) == row["s"] + 1, (m, delta, row, ell(D)))
    source = normal["UD"] + j + a + b
    actual = normal["U3"]
    depth_two_residual = normal["UD"] + j + a - normal["U2"]
    third_cycle_residual = normal["residual"]
    expected_source = source_exponent_formula(m, delta, row, b)
    expected_actual = actual_exponent_formula(m, delta, row, b)
    expected_r2 = depth_two_residual_formula(m, delta, row, b)
    expected_r3 = third_residual_formula(m, delta, row, b)
    require(source == expected_source, (m, delta, row, b, source, expected_source))
    require(actual == expected_actual, (m, delta, row, b, actual, expected_actual))
    require(depth_two_residual == expected_r2,
            (m, delta, row, b, "r2", depth_two_residual, expected_r2))
    require(third_cycle_residual == expected_r3,
            (m, delta, row, b, "r3", third_cycle_residual, expected_r3))
    require(source - actual == depth_two_residual + third_cycle_residual,
            (m, delta, row, b, "residual decomposition"))
    return {
        "key": record_key(row), "family": row["family"], "s": row["s"],
        "D": D, "j": j, "a": a, "b": b, "z2": normal["z2"], "z3": normal["z3"],
        "source_x": source, "actual_x": actual, "source_minus_actual": source - actual,
        "depth_two_residual": depth_two_residual,
        "third_cycle_residual": third_cycle_residual,
    }


@lru_cache(maxsize=None)
def cell_replay(m: int, delta: int, b: int, include_records: bool = False) -> dict:
    require(delta in deltas_for_order(m) and 1 <= b < m - delta, (m, delta, b))
    rows = [record_certificate(m, delta, row, b) for row in extreme_catalog(m, delta)]
    source, actual = collections.Counter(), collections.Counter()
    residuals, depth_two_residuals = collections.Counter(), collections.Counter()
    third_cycle_residuals = collections.Counter()
    digest = hashlib.sha256()
    for row in rows:
        source[row["source_x"]] += 1
        actual[row["actual_x"]] += 1
        residuals[row["source_minus_actual"]] += 1
        depth_two_residuals[row["depth_two_residual"]] += 1
        third_cycle_residuals[row["third_cycle_residual"]] += 1
        update_digest(digest, row)
    source, actual = counter(source.items()), counter(actual.items())
    closed = extreme_closed_form(m, delta, b)
    gaussian = inner_pair_source_closed_form(m, m - delta, b)
    bounded = bounded_excess_source(m, delta, b)
    require(source == actual == closed == gaussian == bounded,
            (m, delta, b, sparse(source), sparse(actual), sparse(closed)))
    if delta == 1:
        source_order = actual_order = ["S;j=" + str(m)]
        require(len(rows) == 1, rows)
    else:
        source_order, actual_order = expected_orders(m, b)
        require([row["key"] for row in sorted(rows, key=lambda item: item["source_x"])] ==
                source_order, (m, b, "source order"))
        require([row["key"] for row in sorted(rows, key=lambda item: item["actual_x"])] ==
                actual_order, (m, b, "actual order"))
        require(len(rows) == m + 1, len(rows))
    answer = {
        "m": m, "delta": delta, "a": m - delta, "b": b,
        "records": len(rows), "source_x": sparse(source), "actual_x": sparse(actual),
        "bounded_excess_source_x": sparse(bounded), "G_source_x": sparse(gaussian),
        "source_minus_actual_x": sparse(difference(source, actual)),
        "source_interval_order": source_order, "actual_interval_order": actual_order,
        "residual_histogram": sparse(residuals),
        "depth_two_residual_histogram": sparse(depth_two_residuals),
        "third_cycle_residual_histogram": sparse(third_cycle_residuals),
        "residual_decomposition_verified": True,
        "records_sha256": digest.hexdigest(),
        "explicit_interval_permutation_verified": True,
    }
    if include_records:
        answer["record_rows"] = rows
    return answer


def general_source_replay() -> dict:
    rows = []
    digest = hashlib.sha256()
    for m in SOURCE_ORDERS:
        for delta in range(1, m - 1):
            for b in range(1, m - delta):
                direct = inner_pair_source_direct(m, m - delta, b)
                bounded = bounded_excess_source(m, delta, b)
                gaussian = inner_pair_source_closed_form(m, m - delta, b)
                require(direct == bounded == gaussian, (m, delta, b, "extreme source"))
                row = {"m": m, "delta": delta, "a": m - delta, "b": b,
                       "records": sum(direct.values()), "source_direct_x": sparse(direct),
                       "bounded_excess_x": sparse(bounded), "G_closed_x": sparse(gaussian),
                       "direct_minus_bounded_x": sparse(difference(direct, bounded)),
                       "direct_minus_G_x": sparse(difference(direct, gaussian))}
                update_digest(digest, row)
                rows.append(row)
    require(len(rows) == 84, len(rows))
    require(sum(row["records"] for row in rows) == 13378, "source records")
    return {"orders": list(SOURCE_ORDERS), "cells": len(rows),
            "records": sum(row["records"] for row in rows),
            "rows": rows, "rows_sha256": digest.hexdigest()}


def catalog_coverage_replay() -> dict:
    rows = []
    digest = hashlib.sha256()
    for m in CATALOG_ORDERS:
        for delta in deltas_for_order(m):
            a = m - delta
            direct = {(D, j) for D in dyck_words(m)
                      for j in range(a + 1, components(D) + 1)}
            catalog = {(row["D"], row["j"]) for row in extreme_catalog(m, delta)}
            require(direct == catalog, (m, delta, len(direct), len(catalog)))
            row = {"m": m, "delta": delta, "legal_D_j_pairs": len(direct),
                   "catalog_D_j_pairs": len(catalog), "exact_coverage": True,
                   "pairs": sorted([D, j] for D, j in sorted(direct))}
            update_digest(digest, row)
            rows.append(row)
    require(sum(row["legal_D_j_pairs"] for row in rows) == 91, "catalog total")
    return {"orders": list(CATALOG_ORDERS), "rows": rows,
            "legal_D_j_pairs": sum(row["legal_D_j_pairs"] for row in rows),
            "rows_sha256": digest.hexdigest()}


def explicit_examples() -> dict:
    first = cell_replay(4, 2, 1, True)
    second = cell_replay(5, 2, 2, True)
    require([row["actual_x"] for row in sorted(first["record_rows"],
                                               key=lambda item: item["actual_x"])] ==
            [9, 10, 11, 12, 13], "m=4 actual interval")
    require(first["actual_interval_order"] ==
            ["W2;j=3", "S;j=3", "W1;j=3", "S;j=4", "W0;j=3"],
            first["actual_interval_order"])
    # A fixed star source word is not itself a zero-defect proof layer.
    star_source, star_actual = collections.Counter(), collections.Counter()
    for row in second["record_rows"]:
        if row["family"] == "star":
            star_source[row["source_x"]] += 1
            star_actual[row["actual_x"]] += 1
    require(difference(star_source, star_actual), "fixed star must remain an obstruction")
    return {"smallest_delta_two_cell": first, "b_dependent_delta_two_cell": second,
            "fixed_star_source_has_zero_defect": False,
            "fixed_star_source_minus_actual_x": sparse(difference(star_source, star_actual))}


def build_analysis() -> dict:
    cells = []
    order_rows = []
    for m in EXTREME_ORDERS:
        order_cells = [cell_replay(m, delta, b)
                       for delta in deltas_for_order(m) for b in range(1, m - delta)]
        cells.extend(order_cells)
        order_rows.append({"m": m, "cells": len(order_cells),
                           "records": sum(row["records"] for row in order_cells),
                           "all_source_actual_defects_empty":
                               all(not row["source_minus_actual_x"] for row in order_cells)})
    totals = {"extreme_cells": len(cells),
              "extreme_records": sum(row["records"] for row in cells),
              "delta_one_cells": sum(row["delta"] == 1 for row in cells),
              "delta_two_cells": sum(row["delta"] == 2 for row in cells),
              "delta_one_records": sum(row["records"] for row in cells if row["delta"] == 1),
              "delta_two_records": sum(row["records"] for row in cells if row["delta"] == 2)}
    require(totals == {"extreme_cells": 1089, "extreme_records": 14113,
                       "delta_one_cells": 561, "delta_two_cells": 528,
                       "delta_one_records": 561, "delta_two_records": 13552}, totals)
    require(all(not row["source_minus_actual_x"] for row in cells), "extreme defects")
    source = general_source_replay()
    coverage = catalog_coverage_replay()
    return {
        "round": ROUND, "documentation_section": SECTION,
        "construction": "bounded-excess source reindexing and explicit star/one-double interval permutations",
        "proof_scope": {
            "general_extreme_source": "for delta=m-a, x^(binom(m,2)+2m-2delta+1+b)sum_(e<delta)sum_(e(D)=e)x^(-ell(D))[delta-e]_x",
            "delta_one": "the unique star record is weight preserving and gives one monomial for every m,b",
            "delta_two": "star and W_(m,s)=(10)^s1100(10)^(m-s-2) give an explicit unit-interval permutation for every m,b",
            "delta_two_common_value": "x^(binom(m,2)+m-2+b)[m+1]_x",
            "not_proved": "delta>=3, arbitrary fixed inner pairs, T_(m,3)=Q_(m,3), and the d=2 candidate targets remain unproved",
        },
        "extreme_replay": {"orders": list(EXTREME_ORDERS), "order_rows": order_rows,
                           "totals": totals, "cells": cells},
        "general_extreme_source_replay": source,
        "catalog_coverage": coverage,
        "explicit_examples": explicit_examples(),
        "summary": {
            **totals,
            "general_source_cells_checked": source["cells"],
            "general_source_records_checked": source["records"],
            "catalog_D_j_pairs_checked": coverage["legal_D_j_pairs"],
            "bounded_excess_source_all_orders_proved": True,
            "extreme_delta_one_transport_all_orders_proved": True,
            "extreme_delta_two_transport_all_orders_proved": True,
            "extreme_delta_two_interval_permutation_all_orders_proved": True,
            "extreme_delta_three_or_higher_transport_all_orders_proved": False,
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
