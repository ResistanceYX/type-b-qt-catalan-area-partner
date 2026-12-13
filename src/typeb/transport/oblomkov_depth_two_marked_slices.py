"""Round 248: marked depth-two source tails and two extreme slices.

For fixed (j,a), the transport polynomial is x^(j+a) times the Dyck
U-tail with at least j primitive components.  Arbitrary-order closed
forms are proved for j=m and j=m-1.  The next-extreme proof uses the
exact round-247 residual, not finite coefficient fitting.  A same-source
adjacent-mark +1 law is explicitly false.  General fixed-(j,a), fixed-
(j,a,S), global vanishing, and the common target value remain open.
No saved target or solver is used by the construction.
"""
from __future__ import annotations

import argparse
import collections
import json
from pathlib import Path
import sys

from .oblomkov_depth_two_nested_cycle import (
    VerificationError,
    b_values,
    canonical_bytes,
    components,
    dyck_words,
    nested_certificate,
    require,
    signed_difference,
    sparse,
    statistics,
)

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-marked-slices.json"
ROUND = 248
SECTION = 254
CENSUS_ORDERS = tuple(range(1, 10))
FORMULA_ORDERS = tuple(range(2, 13))
OBSTRUCTION_ORDERS = tuple(range(4, 13))


def add_term(counter: collections.Counter, exponent: int, value: int = 1) -> None:
    counter[exponent] += value


def clean_counter(counter: collections.Counter) -> collections.Counter:
    return collections.Counter({key: value for key, value in counter.items() if value})


def shifted(counter: collections.Counter, amount: int) -> collections.Counter:
    return collections.Counter({key + amount: value for key, value in counter.items()})


def source_slice(m: int, j: int, a: int) -> collections.Counter:
    """T_(m,j,a), constructed only from Dyck words and component counts."""
    require(type(m) is int and m >= 1, m)
    require(type(j) is int and type(a) is int and 1 <= a < j <= m, (m, j, a))
    answer = collections.Counter()
    for D in dyck_words(m):
        if components(D) >= j:
            # Every admissible Dyck word has exactly one (D,j,a) record.
            add_term(answer, statistics(D)["U"] + j + a)
    return clean_counter(answer)


def actual_slice(m: int, j: int, a: int) -> collections.Counter:
    """V_(m,j,a), summed over actual nested-cycle images."""
    require(type(m) is int and m >= 1, m)
    require(type(j) is int and type(a) is int and 1 <= a < j <= m, (m, j, a))
    answer = collections.Counter()
    for D in dyck_words(m):
        if components(D) >= j:
            row = nested_certificate(D, j, a)
            add_term(answer, row["image_U"])
    return clean_counter(answer)


def slice_comparison(m: int, j: int, a: int) -> dict:
    source = source_slice(m, j, a)
    actual = actual_slice(m, j, a)
    return {
        "m": m, "j": j, "a": a,
        "records": sum(source.values()),
        "source_polynomial": sparse(source),
        "actual_polynomial": sparse(actual),
        "signed_defect": sparse(clean_counter(signed_difference(source, actual))),
    }


def extreme_certificate(m: int, a: int) -> dict:
    """The unique j=m record and its closed one-monomial polynomial."""
    require(type(m) is int and m >= 2 and type(a) is int and 1 <= a < m, (m, a))
    D = "10" * m
    row = nested_certificate(D, m, a)
    expected_y = "0" + "10" * (m - a - 1) + "0" + "10" * (a - 1) + "11"
    closed = m * (m - 1) // 2 + m + a
    require(row["y"] == expected_y, (m, a, row))
    require(row["D_U"] == m * (m - 1) // 2, row)
    require(row["target_exponent"] == closed == row["image_U"], row)
    require((row["D_L"], row["D_R"], row["H"], row["residual"]) ==
            (0, -a, 2 * a, 0), row)
    require(b_values(row["y"]) ==
            (0,) * (m - a - 1) + (-1,) * a + (0,), (m, a, b_values(row["y"])))
    return {
        "m": m, "j": m, "a": a,
        "records": [{key: row[key] for key in
                     ("D", "j", "a", "y", "D_U", "target_exponent", "image_U",
                      "D_L", "D_R", "H", "residual")}],
        "closed_polynomial": [[closed, 1]],
        "source_polynomial": [[closed, 1]],
        "actual_polynomial": [[closed, 1]],
    }


def next_extreme_certificate(m: int, a: int) -> dict:
    """The m explicit j=m-1 records and their interval polynomial."""
    require(type(m) is int and m >= 3 and type(a) is int and 1 <= a <= m - 2,
            (m, a))
    j = m - 1
    K = m * (m - 1) // 2 + m - 1
    sources = [("10" * m, 0)]
    sources += [("10" * (t - 1) + "1100" + "10" * (m - 1 - t), t)
                for t in range(1, m)]
    classified = {D for D in dyck_words(m) if components(D) >= j}
    require(classified == {D for D, _ in sources}, (m, "source classification"))
    rows = []
    source = collections.Counter()
    actual = collections.Counter()
    for D, t in sources:
        row = nested_certificate(D, j, a)
        if t == 0:
            expected = (m * (m - 1) // 2, K + a, K,
                        -a, -a, 2 * a, a)
        else:
            expected = (
                m * (m - 1) // 2 - t,
                K + a - t,
                K + a - t + (1 if t <= a else 0),
                0,
                -a,
                2 * a + (1 if t <= a else 0),
                -1 if t <= a else 0,
            )
        got = (row["D_U"], row["target_exponent"], row["image_U"],
               row["D_L"], row["D_R"], row["H"], row["residual"])
        require(got == expected, (m, a, t, got, expected, row))
        add_term(source, row["target_exponent"])
        add_term(actual, row["image_U"])
        rows.append({"t": t, **{key: row[key] for key in
                               ("D", "j", "a", "y", "D_U", "target_exponent",
                                "image_U", "D_L", "D_R", "H", "residual")}})
    closed = collections.Counter({m * (m - 1) // 2 + a + i: 1 for i in range(m)})
    require(source == actual == closed, (m, a, sparse(source), sparse(actual), sparse(closed)))
    return {
        "m": m, "j": j, "a": a, "K": K,
        "records": rows,
        "closed_polynomial": sparse(closed),
        "source_polynomial": sparse(source),
        "actual_polynomial": sparse(actual),
        "signed_defect": [],
    }


def formula_replay() -> list[dict]:
    answer = []
    for m in FORMULA_ORDERS:
        for a in range(1, m):
            answer.append({"family": "j_equals_m", **extreme_certificate(m, a)})
        if m >= 3:
            for a in range(1, m - 1):
                answer.append({"family": "j_equals_m_minus_1",
                               **next_extreme_certificate(m, a)})
    return answer


def obstruction_certificate(m: int) -> dict:
    """Same D and j: actual U is not increased by one when a becomes a+1."""
    require(type(m) is int and m >= 4, m)
    D = "10" * m
    first = nested_certificate(D, 3, 1)
    second = nested_certificate(D, 3, 2)
    C = m * (m - 1) // 2
    expected_first = C - m + 7
    expected_second = C - 2 * m + 11
    require(first["y"] == "10" * (m - 3) + "010011", first)
    require(second["y"] == "10" * (m - 3) + "001011", second)
    require(first["image_U"] == expected_first, first)
    require(second["image_U"] == expected_second, second)
    require(second["image_U"] - first["image_U"] == 4 - m, (m, first, second))
    return {
        "m": m, "D": D, "j": 3,
        "a": 1, "next_a": 2,
        "first_image": first["y"], "second_image": second["y"],
        "first_U": first["image_U"], "second_U": second["image_U"],
        "delta_U": second["image_U"] - first["image_U"],
        "required_for_pointwise_shift": 1,
        "first_residual": first["residual"],
        "second_residual": second["residual"],
    }


def order_census(m: int) -> dict:
    groups = []
    source_shift_cells = actual_shift_cells = 0
    for j in range(2, m + 1):
        rows = [slice_comparison(m, j, a) for a in range(1, j)]
        groups.extend(rows)
        for a in range(1, j - 1):
            left = collections.Counter(dict(rows[a - 1]["source_polynomial"]))
            right = collections.Counter(dict(rows[a]["source_polynomial"]))
            require(shifted(left, 1) == right, (m, j, a, "source a-shift"))
            source_shift_cells += 1
            left_actual = collections.Counter(dict(rows[a - 1]["actual_polynomial"]))
            right_actual = collections.Counter(dict(rows[a]["actual_polynomial"]))
            require(shifted(left_actual, 1) == right_actual,
                    (m, j, a, "finite actual a-shift"))
            actual_shift_cells += 1
    return {
        "m": m,
        "fixed_numeric_mark_groups": len(groups),
        "nested_records": sum(row["records"] for row in groups),
        "source_a_shift_cells": source_shift_cells,
        "finite_actual_a_shift_cells": actual_shift_cells,
        "nonzero_defect_groups": sum(bool(row["signed_defect"]) for row in groups),
        "groups": groups,
    }


def build_analysis() -> dict:
    replay = formula_replay()
    census = [order_census(m) for m in CENSUS_ORDERS]
    obstructions = [obstruction_certificate(m) for m in OBSTRUCTION_ORDERS]
    extreme_groups = [row for row in replay if row["family"] == "j_equals_m"]
    next_groups = [row for row in replay if row["family"] == "j_equals_m_minus_1"]
    summary = {
        "formula_replay_orders": [min(FORMULA_ORDERS), max(FORMULA_ORDERS)],
        "extreme_groups": len(extreme_groups),
        "next_extreme_groups": len(next_groups),
        "extreme_records": sum(len(row["records"]) for row in extreme_groups),
        "next_extreme_records": sum(len(row["records"]) for row in next_groups),
        "all_closed_formula_replays_pass": True,
        "finite_orders": [min(CENSUS_ORDERS), max(CENSUS_ORDERS)],
        "finite_fixed_numeric_mark_groups": sum(row["fixed_numeric_mark_groups"] for row in census),
        "finite_nested_records": sum(row["nested_records"] for row in census),
        "finite_nonzero_defect_groups": sum(row["nonzero_defect_groups"] for row in census),
        "source_a_shift_cells": sum(row["source_a_shift_cells"] for row in census),
        "finite_actual_a_shift_cells": sum(row["finite_actual_a_shift_cells"] for row in census),
        "same_source_pointwise_obstructions": len(obstructions),
        "general_fixed_numeric_mark_vanishing_proved": False,
        "general_fixed_middle_word_vanishing_proved": False,
        "global_vanishing_proved": False,
        "common_target_value_proved": False,
    }
    return {
        "round": ROUND,
        "section": SECTION,
        "parameters": {
            "census_orders": list(CENSUS_ORDERS),
            "formula_replay_orders": list(FORMULA_ORDERS),
            "obstruction_orders": list(OBSTRUCTION_ORDERS),
        },
        "exact_formula": {
            "domain": "m>=1 and 1<=a<j<=m; source D is Dyck with c(D)>=j",
            "source_slice": "T_(m,j,a)=x^(j+a) sum_(D in D_m,c(D)>=j) x^U(D)",
            "source_a_shift": "T_(m,j,a+1)=x T_(m,j,a) for 1<=a<j-1",
            "actual_slice": "V_(m,j,a)=sum_(D in D_m,c(D)>=j) x^U(Psi^(2)(D,j,a))",
            "extreme": "for m>=2, T_(m,m,a)=V_(m,m,a)=x^(binomial(m,2)+m+a)",
            "extreme_image": "y_(m,a)=0(10)^(m-a-1)0(10)^(a-1)11",
            "next_extreme": "for m>=3, T_(m,m-1,a)=V_(m,m-1,a)=x^(binomial(m,2)+a)[m]_x",
            "next_extreme_sources": "D_*=(10)^m and D_t=(10)^(t-1)1100(10)^(m-1-t), 1<=t<m",
            "next_extreme_U": "U(D_*)=binomial(m,2); U(D_t)=binomial(m,2)-t",
            "next_extreme_residual": "r(D_*)=a; r(D_t)=-1 if t<=a and 0 if t>a",
            "pointwise_obstruction": "for D=(10)^m,j=3,m>=4, U(Psi2(D,3,2))-U(Psi2(D,3,1))=4-m",
            "general_fixed_numeric_mark_vanishing_proved": False,
            "common_target_value_proved": False,
        },
        "formula_replay": replay,
        "finite_census": census,
        "pointwise_obstructions": obstructions,
        "verification_summary": summary,
        "scope_boundary": (
            "Arbitrary-order closure is proved only for j=m and j=m-1, together with the "
            "general source-tail simplification and its source a-shift. Finite equality on "
            "orders 1..9 and the finite a-independence pattern at j=m-2 are not arbitrary-order "
            "proofs. The same-source adjacent-mark obstruction does not negate aggregate "
            "cancellation. This does not prove general fixed-(j,a) or fixed-(j,a,S) vanishing, "
            "global vanishing, P_m=Q_(m,1)+Q_(m,2), candidates 234.A-B, the arbitrary-k kernel, "
            "the four-branch recurrence, general marginals, a natural area partner, or the "
            "original problem. Round 247 and earlier witnesses are unchanged. No package, "
            "upload, full-repository test run, or round 249 is claimed."
        ),
    }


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
