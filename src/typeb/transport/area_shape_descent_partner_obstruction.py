#!/usr/bin/env python3
"""Round 190: area, two-row shape, and descent-number joint obstruction.

The second forced SL2-string qt[N-3] supplements the longest string [N+1].
All area-one paths have des=n-1; their shape--descent fibers have sizes n-1
and one.  For n>=3 the singleton would have to carry both labels N-1 and N-3,
which is impossible.  Orders one and two are exact finite exceptions.

This module reads no saved target and uses no solver.  Its low-order target
polynomials are completely forced by the established one/two-string theorems.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import math
import sys
from pathlib import Path

from typeb.coordinates import two_row
from typeb.core import research

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-shape-descent-partner-obstruction.json"
EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (20, 50)
ARITHMETIC_REPLAY_ORDERS = (1, 2, 3, 4, 5, 12, 20, 50, 1000)


class VerificationError(ValueError):
    """A path, forced string, fiber, low-order exception, or witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def sorted_terms(poly: Counter) -> list[list[int]]:
    return [[a, s, int(coefficient)] for (a, s), coefficient in sorted(poly.items())]


def path_record(word: str) -> dict:
    """Read only actual path coordinates; no saved target is consulted."""
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    two_row.validate_word(n, word)
    rows = two_row.tableau_from_word(word)
    require(two_row.word_from_tableau(rows) == word, word)
    east = word.count("E")
    descents = two_row.descents(word)
    require(descents == two_row.tableau_descents(rows), word)
    shape = (len(rows[0]), len(rows[1]))
    require(shape == (2 * n - east, east), (word, shape, east))
    return {
        "word": word,
        "area": research.area(word),
        "east_count": east,
        "descent_number": len(descents),
        "descent_positions": list(descents),
        "two_row_shape": list(shape),
    }


def area_one_a_word(n: int, j: int) -> str:
    validate_order(n)
    require(type(j) is int and 0 <= j <= n - 2, (n, j))
    return "NE" * j + "NNEE" + "NE" * (n - j - 2)


def area_one_b_word(n: int) -> str:
    validate_order(n)
    return "NE" * (n - 1) + "NN"


def area_one_family_records(n: int) -> list[dict]:
    """The complete area-one family, split by (shape, descent number)."""
    validate_order(n)
    rows = []
    for j in range(n - 1):
        word = area_one_a_word(n, j)
        actual = path_record(word)
        require((actual["area"], actual["east_count"], actual["descent_number"]) ==
                (1, n, n - 1), (n, j, actual))
        rows.append({"family": "A", "index_j": j, **actual})
    word = area_one_b_word(n)
    actual = path_record(word)
    require((actual["area"], actual["east_count"], actual["descent_number"]) ==
            (1, n - 1, n - 1), (n, actual))
    rows.append({"family": "B", "index_j": None, **actual})
    require(len({row["word"] for row in rows}) == n, n)
    return rows


def forced_string_polynomial(n: int, include_second: bool = True) -> Counter:
    """Return [N+1] and, for n>=2, the forced qt[N-3], without target data."""
    validate_order(n)
    N = n * n
    poly = Counter({(N - i, i): 1 for i in range(N + 1)})
    if include_second:
        validate_order(n, 2)
        length = N - 3
        require(length >= 1, n)
        # qt[N-3]: its j-th summand is q^(N-3-j)t^(j+1).
        for j in range(length):
            poly[(N - 3 - j, j + 1)] += 1
    return +poly


def forced_area_one_certificate(n: int) -> dict:
    """Extract two exact unit cells from high-area uniqueness and symmetry."""
    validate_order(n, 2)
    N = n * n
    poly = forced_string_polynomial(n)
    high_one = Counter({s: c for (a, s), c in poly.items() if a == N - 1})
    high_three = Counter({s: c for (a, s), c in poly.items() if a == N - 3})
    # Strict partitions of sizes one and three are respectively {(1)} and
    # {(3),(2,1)}; the two forced strings already account for all high paths.
    require(high_one == Counter({1: 1}), (n, high_one))
    require(high_three == Counter({1: 1, 3: 1}), (n, high_three))
    required = [[1, N - 1, 1], [1, N - 3, 1]]
    for area, label, coefficient in required:
        source = (label, area)
        require(poly[source] == coefficient, (n, source, poly[source]))
    require(N - 1 != N - 3, n)
    return {
        "order": n,
        "longest_string": "[n^2+1]_(q,t)",
        "second_forced_string": "qt[n^2-3]_(q,t)",
        "high_area_N_minus_1_path_count_from_strict_partitions": 1,
        "high_area_N_minus_3_path_count_from_strict_partitions": 2,
        "high_area_N_minus_1_forced_terms": [[N - 1, 1, 1]],
        "high_area_N_minus_3_forced_terms": [[N - 3, 1, 1], [N - 3, 3, 1]],
        "symmetry_reflected_area_one_unit_cells": required,
        "saved_target_read": False,
    }


def area_one_group_sizes(n: int) -> tuple[int, int]:
    validate_order(n)
    return (n - 1, 1)


def obstruction_arithmetic(n: int) -> dict:
    """Pure arithmetic replay of the arbitrary-order logical contradiction."""
    validate_order(n)
    N = n * n
    large, singleton = area_one_group_sizes(n)
    required = [N - 1, N - 3] if n >= 2 else []
    excluded = n >= 3
    if excluded:
        require(large > 1 and singleton == 1 and len(set(required)) == 2, n)
    area_des_only_excluded = n >= 2
    if area_des_only_excluded:
        require(n > 1, n)
    return {
        "order": n,
        "area_one_shape_descent_group_sizes": [large, singleton],
        "common_descent_number_on_area_one": n - 1,
        "required_area_one_labels": required,
        "large_group_size_exceeds_one": large > 1,
        "singleton_would_be_forced_to_both_labels": excluded,
        "joint_class_excluded": excluded,
        "area_and_descent_number_only_possible_coefficient_at_a_required_cell":
            [0, n] if n >= 2 else None,
        "area_and_descent_number_only_excluded": area_des_only_excluded,
        "exact_exception_at_this_order": n in (1, 2),
        "paths_or_saved_target_read": False,
    }


def prescribed_low_order_assignment(n: int) -> dict[tuple[int, int, int], int]:
    """Explicit finite exceptions on keys (area,#E,des); not a general formula."""
    if n == 1:
        pairs = [((0, 1, 1), 1), ((1, 0, 0), 0)]
    elif n == 2:
        pairs = [
            ((0, 2, 2), 4), ((1, 2, 1), 3), ((1, 1, 1), 1),
            ((2, 1, 1), 2), ((3, 1, 1), 1), ((4, 0, 0), 0),
        ]
    else:
        raise VerificationError(("exact exception is only displayed at orders one and two", n))
    return dict(pairs)


def low_order_forced_polynomial(n: int) -> Counter:
    """At n=1,2 the forced strings already cover every path."""
    validate_order(n)
    require(n <= 2, n)
    poly = forced_string_polynomial(n, include_second=(n == 2))
    require(sum(poly.values()) == math.comb(2 * n, n), (n, poly))
    require(all(coefficient == 1 for coefficient in poly.values()), (n, poly))
    return poly


def exact_low_order_record(n: int) -> dict:
    validate_order(n)
    require(n <= 2, n)
    assignment = prescribed_low_order_assignment(n)
    words = sorted(research.enumerate_paths(n))
    records = [path_record(word) for word in words]
    require(len(records) == math.comb(2 * n, n), n)
    generated = Counter()
    displayed = []
    for record in records:
        key = (record["area"], record["east_count"], record["descent_number"])
        require(key in assignment, (n, key))
        label = assignment[key]
        generated[record["area"], label] += 1
        displayed.append({"word": record["word"], "joint_key": list(key),
                          "assigned_second_exponent": label})
    expected = low_order_forced_polynomial(n)
    require(generated == expected, (n, generated, expected))
    require(len({tuple(row["joint_key"]) for row in displayed}) == len(displayed), n)
    return {
        "order": n,
        "assignment": [[[list(key)[0], list(key)[1], list(key)[2]], value]
                       for key, value in sorted(assignment.items())],
        "path_assignments": displayed,
        "generated_terms": sorted_terms(generated),
        "completely_forced_terms": sorted_terms(expected),
        "exact_forced_polynomial_match": True,
        "forced_strings_cover_every_path_at_this_order": True,
        "saved_target_compared": False,
        "finite_exception_not_cross_order_formula": True,
    }


def verify_order(n: int) -> dict:
    """Finite replay only; the exclusion itself is proved for every n>=3."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    words = sorted(research.enumerate_paths(n))
    records = [path_record(word) for word in words]
    require(len(words) == math.comb(2 * n, n), n)
    actual = sorted((row for row in records if row["area"] == 1),
                    key=lambda row: row["word"])
    family = sorted(area_one_family_records(n), key=lambda row: row["word"])
    family_coordinates = [{key: value for key, value in row.items()
                           if key not in {"family", "index_j"}} for row in family]
    require(actual == family_coordinates, (n, actual, family_coordinates))
    histogram = Counter((row["east_count"], row["descent_number"]) for row in actual)
    require(histogram == Counter({(n, n - 1): n - 1, (n - 1, n - 1): 1}),
            (n, histogram))
    require(all(row["descent_number"] == n - 1 for row in actual), n)
    forced = forced_area_one_certificate(n) if n >= 2 else None
    arithmetic = obstruction_arithmetic(n)
    require(arithmetic["joint_class_excluded"] == (n >= 3), n)
    require(arithmetic["area_and_descent_number_only_excluded"] == (n >= 2), n)
    return {
        "order": n,
        "paths_checked": len(words),
        "area_one_count": len(actual),
        "area_one_words": [row["word"] for row in actual],
        "area_one_shape_descent_histogram": [
            {"east_count": e, "descent_number": d, "size": size}
            for (e, d), size in sorted(histogram.items())
        ],
        "all_area_one_descent_numbers_equal_n_minus_1": True,
        "two_forced_string_certificate": forced,
        "joint_class_excluded": arithmetic["joint_class_excluded"],
        "area_and_descent_number_only_excluded": arithmetic["area_and_descent_number_only_excluded"],
        "saved_target_compared": False,
    }


def metadata() -> dict:
    return {
        "round": 190,
        "section": 196,
        "date": "2026-12-07",
        "title": "Area, two-row shape, and descent-number joint factorization obstruction",
        "fixed_class": (
            "All integer statistics s(D)=f(n,area(D),#E(D),des(T(D))), with arbitrary values at every "
            "(n,area,e,des); equivalently, arbitrary labels on area--two-row-shape--descent-number fibers."
        ),
        "independent_structure_source": (
            "the standard-tableau descent grading and the second forced SL2-string qt[n^2-3]"
        ),
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "area_one_classification": (
            "For 0<=j<=n-2 put A_(n,j)=(NE)^j N^2 E^2 (NE)^(n-j-2), and put "
            "B_n=(NE)^(n-1)N^2.  These are all area-one paths.  Every one has des=n-1.  "
            "The A family has e=n and size n-1; B has e=n-1 and is a singleton."
        ),
        "two_forced_strings": (
            "The established target-free forcing theorem gives [N+1] and, for every n>=2, exactly one "
            "qt[N-3].  Sizes one and three have respectively one and two strict partitions.  Hence the "
            "high-area terms at N-1 and N-3 are completely accounted for, and q,t-symmetry forces exact "
            "unit coefficients at area-one cells (1,N-1) and (1,N-3)."
        ),
        "joint_exclusion": (
            "Suppose f(n,area,e,des) is a partner and n>=3.  At either required unit cell, the size n-1 "
            "fiber cannot contribute, so its common label must avoid the required exponent and the singleton "
            "B_n must carry that exponent.  Thus B_n would need both distinct labels N-1 and N-3, impossible."
        ),
        "weaker_area_des_corollary": (
            "If the shape coordinate is also forgotten, all n area-one paths share des=n-1.  At the required "
            "cell (1,N-1), the only possible coefficients are zero and n, never one for n>=2.  Therefore no "
            "area--descent-number factorization is a partner for any n>=2."
        ),
        "sharp_low_orders": (
            "At n=1 the longest string covers both paths.  At n=2 the longest string and qt[1] cover all six "
            "paths.  Displayed assignments on distinct (area,e,des) keys reproduce these completely forced "
            "polynomials exactly.  Thus the joint exclusion beginning at n=3 is sharp."
        ),
        "relation_to_round_189": (
            "Forgetting des recovers nonexistence for the smaller area--shape class at every n>=3.  In "
            "particular, the old order-three saved-target obstruction now has a target-free proof; the old "
            "finite audit remains unchanged as historical corroboration.  The area-two double-corner theorem "
            "and its independent classification are not replaced or erased."
        ),
        "direct_exclusion_for_all_n_at_least": 3,
        "exact_exception_orders": [1, 2],
        "finite_enumeration_used_in_proof": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    families = [row for n in FORMULA_REPLAY_ORDERS for row in area_one_family_records(n)]
    arithmetic = [obstruction_arithmetic(n) for n in ARITHMETIC_REPLAY_ORDERS]
    low_orders = [exact_low_order_record(n) for n in (1, 2)]
    require(sum(row["paths_checked"] for row in finite) == 1274, finite)
    require(sum(row["area_one_count"] for row in finite) == 21, finite)
    require(len(families) == sum(FORMULA_REPLAY_ORDERS) == 148, len(families))
    require(all(row["joint_class_excluded"] == (row["order"] >= 3) for row in arithmetic),
            arithmetic)
    require(all(row["area_and_descent_number_only_excluded"] == (row["order"] >= 2)
                for row in arithmetic), arithmetic)
    require(all(row["exact_forced_polynomial_match"] for row in low_orders), low_orders)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_verification": finite,
        "closed_form_area_one_family_replays": families,
        "pure_arithmetic_replays": arithmetic,
        "exact_low_order_exceptions": low_orders,
        "summary": {
            "area_shape_descent_statistics_excluded_for_all_n_at_least": 3,
            "area_descent_statistics_excluded_for_all_n_at_least": 2,
            "arbitrary_nonuniform_joint_labels_allowed": True,
            "exact_exception_orders": [1, 2],
            "order_three_now_excluded_without_saved_target": True,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "paths_checked_per_order_sum": 1274,
            "area_one_paths_checked_per_order_sum": 21,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_area_one_records": len(families),
            "pure_arithmetic_replay_orders": list(ARITHMETIC_REPLAY_ORDERS),
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The area-one word and descent formulas, the two forced unit cells, and the two-label "
                "contradiction are proved for every n>=3.  Exhaustion, family replay, and high-order "
                "arithmetic are only checks."
            ),
            "low_orders": (
                "Orders one and two use no saved target: the established forced strings cover all paths at "
                "these orders, and the displayed finite assignments reproduce the resulting polynomials."
            ),
            "scope": (
                "Only area jointly with #E/two-row shape and the NUMBER of tableau descents is excluded.  "
                "The full descent set, descent positions, major index, individual tableau entries, complete "
                "strict diagram, and richer independent statistics are not covered.  No weighted, "
                "complemented, or endpoint-patched variants are scanned."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, arbitrary-order saved target, complete "
                "target decomposition, or global q,t-symmetry mechanism is constructed.  The original problem "
                "remains unsolved."
            ),
        },
    }


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        print("optimized mode is refused by the main witness entry point", file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written", "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok", "round": 190, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
