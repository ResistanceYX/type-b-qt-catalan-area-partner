#!/usr/bin/env python3
"""Round 169: the stack-matching chord forest of a type B path.

Match every E to the latest still-unmatched N.  The resulting chords are
noncrossing, and their strict containment order is a forest.  The fixed
statistic is n^2-area(D)+rho(D), where rho counts strict ancestor/descendant
chord pairs.  The construction does not read targets or use a solver.

All three necessary endpoint values pass.  On the area-one fiber, rho is one
on (NE)^i NNEE (NE)^(n-i-2), and zero on (NE)^(n-1)NN.  Thus
NNEE(NE)^(n-2) has joint cell (1,n^2), while the unique full-area path has
(n^2,0).  Symmetry excludes this fixed statistic for every n>=2.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import sys
from collections import Counter
from pathlib import Path

from typeb.core import research

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "nesting-chord-forest.json"
EXHAUSTIVE_MAX_ORDER = 7
FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    """A matching, forest, closed formula, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_word(word: str) -> int:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    require(set(word) <= {"N", "E"}, word)
    x = y = 0
    for step in word:
        if step == "N":
            y += 1
        else:
            x += 1
        require(y >= x, (word, step, x, y))
    require(x + y == len(word), word)
    return len(word) // 2


def stack_matching(word: str) -> tuple[list[tuple[int, int]], list[int]]:
    """Return chords sorted by opening position and the unmatched N positions."""
    validate_word(word)
    open_north: list[int] = []
    closing_order: list[tuple[int, int]] = []
    for position, step in enumerate(word):
        if step == "N":
            open_north.append(position)
        else:
            require(bool(open_north), (word, position, "unmatched E"))
            closing_order.append((open_north.pop(), position))
    require(len(closing_order) == word.count("E"), word)
    return sorted(closing_order), open_north


def analyze_path(word: str) -> dict:
    """Build the chord forest and compare three counts of its comparable pairs."""
    n = validate_word(word)
    chords, unmatched = stack_matching(word)
    count = len(chords)
    opening = {chord[0]: i for i, chord in enumerate(chords)}
    closing = {chord[1]: i for i, chord in enumerate(chords)}
    require(len(opening) == count and len(closing) == count, word)

    # Direct interval census: sorted openings make every pair either disjoint,
    # nested, or a forbidden crossing a<c<b<d.
    nested_pairs: list[list[int]] = []
    for outer in range(count):
        a, b = chords[outer]
        for inner in range(outer + 1, count):
            c, d = chords[inner]
            require(a < c, (word, chords[outer], chords[inner]))
            require(b < c or d < b, (word, chords[outer], chords[inner], "crossing"))
            if d < b:
                require(a < c < d < b, (word, chords[outer], chords[inner]))
                nested_pairs.append([inner, outer])
    nested_set = {tuple(pair) for pair in nested_pairs}

    # A second scan keeps only matched N steps active.  Its top is the immediate
    # container; unmatched N steps never enter this forest stack.
    parents: list[int | None] = [None] * count
    active: list[int] = []
    for position in range(len(word)):
        if position in opening:
            inner = opening[position]
            parents[inner] = active[-1] if active else None
            active.append(inner)
        if position in closing:
            inner = closing[position]
            require(active and active[-1] == inner,
                    (word, position, inner, active, "closing order"))
            active.pop()
    require(not active, (word, active))

    depths: list[int] = []
    children: list[list[int]] = [[] for _ in chords]
    for inner, parent in enumerate(parents):
        if parent is None:
            depths.append(0)
            continue
        require(0 <= parent < inner, (word, inner, parent))
        require((inner, parent) in nested_set,
                (word, inner, parent, "parent is not an ancestor"))
        depths.append(depths[parent] + 1)
        children[parent].append(inner)

    # The parent must be the shortest strict container, not merely an ancestor.
    for inner, (a, b) in enumerate(chords):
        containers = [outer for outer, (c, d) in enumerate(chords)
                      if c < a and b < d]
        expected = (min(containers, key=lambda outer: chords[outer][1] - chords[outer][0])
                    if containers else None)
        require(parents[inner] == expected, (word, inner, parents[inner], expected))

    descendant_counts = [0] * count
    for outer in reversed(range(count)):
        descendant_counts[outer] = sum(1 + descendant_counts[inner]
                                      for inner in children[outer])
    depth_sum = sum(depths)
    descendant_sum = sum(descendant_counts)
    require(len(nested_pairs) == depth_sum == descendant_sum,
            (word, len(nested_pairs), depth_sum, descendant_sum))

    area = research.area(word)
    coarea = n * n - area
    return {
        "word": word,
        "order": n,
        "area": area,
        "coarea": coarea,
        "chords": [list(chord) for chord in chords],
        "chord_count": count,
        "unmatched_north_positions": unmatched,
        "unmatched_north_count": len(unmatched),
        "parents": parents,
        "depths": depths,
        "descendant_counts": descendant_counts,
        "nested_pairs": nested_pairs,
        "nesting_pair_count": len(nested_pairs),
        "depth_regrouping": depth_sum,
        "descendant_regrouping": descendant_sum,
        "noncrossing_pair_checks": count * (count - 1) // 2,
        "statistic": coarea + len(nested_pairs),
    }


def path_record(word: str) -> dict:
    row = analyze_path(word)
    return {key: row[key] for key in (
        "word", "order", "area", "coarea", "chord_count",
        "unmatched_north_count", "nesting_pair_count", "statistic")}


def statistic(word: str) -> int:
    return path_record(word)["statistic"]


def endpoint_words(n: int) -> dict[str, str]:
    require(type(n) is int and n >= 1, n)
    return {"zero": "NE" * n, "full": "N" * (2 * n),
            "high": "N" * (2 * n - 1) + "E"}


def endpoint_certificate(n: int) -> dict:
    words = endpoint_words(n)
    expected_values = {"zero": n * n, "full": 0, "high": 1}
    expected_chords = {"zero": n, "full": 0, "high": 1}
    expected_unmatched = {"zero": 0, "full": 2 * n, "high": 2 * n - 2}
    result = {"order": n, "endpoints": {}}
    for name, word in words.items():
        row = path_record(word)
        require(row["statistic"] == expected_values[name], (n, name, row))
        require(row["nesting_pair_count"] == 0, (n, name, row))
        require(row["chord_count"] == expected_chords[name], (n, name, row))
        require(row["unmatched_north_count"] == expected_unmatched[name],
                (n, name, row))
        result["endpoints"][name] = row
    return result


def area_one_word(n: int, i: int) -> str:
    require(type(n) is int and n >= 2 and type(i) is int and 0 <= i < n, (n, i))
    if i < n - 1:
        return "NE" * i + "NNEE" + "NE" * (n - i - 2)
    return "NE" * (n - 1) + "NN"


def area_one_nesting_formula(n: int, i: int) -> int:
    require(type(n) is int and n >= 2 and type(i) is int and 0 <= i < n, (n, i))
    return 0 if i == n - 1 else 1


def area_one_certificate(n: int) -> dict:
    require(type(n) is int and n >= 2, n)
    counts: list[int] = []
    values: list[int] = []
    for i in range(n):
        word = area_one_word(n, i)
        row = analyze_path(word)
        expected = area_one_nesting_formula(n, i)
        require(row["area"] == 1, (n, i, row))
        require(row["nesting_pair_count"] == expected, (n, i, row))
        require(row["statistic"] == n * n - 1 + expected, (n, i, row))
        if i < n - 1:
            require(row["chord_count"] == n and row["unmatched_north_count"] == 0,
                    (n, i, row))
            require(Counter(row["depths"]) == Counter({0: n - 1, 1: 1}),
                    (n, i, row["depths"]))
        else:
            require(row["chord_count"] == n - 1 and row["unmatched_north_count"] == 2,
                    (n, i, row))
            require(row["depths"] == [0] * (n - 1), (n, i, row["depths"]))
        counts.append(expected)
        values.append(row["statistic"])
    size = n * n
    require(counts == [1] * (n - 1) + [0], counts)
    require(values == [size] * (n - 1) + [size - 1], values)
    return {
        "order": n,
        "classified_path_count": n,
        "nesting_pair_counts": counts,
        "statistic_values": values,
        "minimum_statistic": size - 1,
        "W_n_word": area_one_word(n, 0),
        "W_n_joint_cell": [1, size],
        "B_n_word": area_one_word(n, n - 1),
        "B_n_joint_cell": [1, size - 1],
    }


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    words = research.enumerate_paths(n)
    joint: Counter = Counter()
    actual_area_one: list[str] = []
    noncrossing_checks = 0
    for word in words:
        row = analyze_path(word)
        joint[(row["area"], row["statistic"])] += 1
        noncrossing_checks += row["noncrossing_pair_checks"]
        if row["area"] == 1:
            actual_area_one.append(word)
    if n >= 2:
        expected_area_one = sorted(area_one_word(n, i) for i in range(n))
        require(sorted(actual_area_one) == expected_area_one,
                (n, actual_area_one, expected_area_one))
    else:
        require(actual_area_one == ["NN"], actual_area_one)
    histogram = [[area, value, joint[(area, value)]] for area, value in sorted(joint)]
    require(sum(row[2] for row in histogram) == len(words), n)
    return {
        "order": n,
        "paths_checked": len(words),
        "forest_regrouping_checks": len(words),
        "noncrossing_pair_checks": noncrossing_checks,
        "joint_cells": len(histogram),
        "area_nesting_histogram": histogram,
        "area_one_words": sorted(actual_area_one),
    }


def build_analysis() -> dict:
    # Construction and structural replay precede every partner-condition audit.
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    endpoints = [endpoint_certificate(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    area_one = [area_one_certificate(n) for n in range(2, FORMULA_MAX_ORDER + 1)]
    examples = [analyze_path(word) for word in sorted(research.enumerate_paths(2))]

    # Necessary partner conditions are isolated here and use no saved target file.
    audit = {
        "necessary_conditions_source": (
            "the unique full-area path, candidate endpoint and area-one formulas, "
            "and q,t-symmetry; no saved target coefficients"
        ),
        "necessary_endpoint_values": {"zero": "n^2", "full": 0, "high": 1},
        "all_three_endpoint_values_pass_through_order": FORMULA_MAX_ORDER,
        "full_transpose_obstruction_orders": [],
        "near_full_transposed_cell_realized_orders": [],
        "candidate_surviving_all_n_at_least_2": False,
        "partner_candidates_constructed": 0,
    }
    for row in area_one:
        n = row["order"]
        size = n * n
        # W_n gives (1,N); transposition would require (N,1), but F_n gives (N,0).
        require(row["W_n_joint_cell"] == [1, size], row)
        require(endpoints[n - 1]["endpoints"]["full"]["statistic"] == 0, n)
        audit["full_transpose_obstruction_orders"].append(n)
        # H_n gives (N-1,1).  Its transpose (1,N-1) is realized by B_n, so the
        # previous round's second obstruction does not apply to this construction.
        require(endpoints[n - 1]["endpoints"]["high"]["statistic"] == 1, n)
        require(row["B_n_joint_cell"] == [1, size - 1], row)
        audit["near_full_transposed_cell_realized_orders"].append(n)
    require(audit["full_transpose_obstruction_orders"] ==
            list(range(2, FORMULA_MAX_ORDER + 1)), audit)
    require(audit["near_full_transposed_cell_realized_orders"] ==
            list(range(2, FORMULA_MAX_ORDER + 1)), audit)

    return {
        "metadata": {
            "round": 169,
            "section": 175,
            "title": "stack-matching chord forest and the area-one transpose obstruction",
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "central_closure_or_zeta_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Stack matching, noncrossing chords, and rooted-forest ancestor orders "
                "are classical. Public searches did not locate this exact coarea plus "
                "nested-chord-pair statistic, its complete area-one census, and this "
                "symmetry obstruction as one formulation; this is not a priority claim."
            ),
        },
        "definitions": {
            "path_set": "ballot N/E words of length 2n",
            "matching": "each E matches the latest still-unmatched N",
            "chords": "ordered matched position pairs, sorted by opening position",
            "nesting": "(a,b) strictly contains (c,d) iff a<c<d<b",
            "parent": "the shortest strict containing chord, or null for a root",
            "depth": "number of strict ancestors; roots have depth zero",
            "nesting_pair_count": "number of strict ancestor/descendant chord pairs",
            "statistic": "n^2-area(D)+nesting_pair_count(D)",
            "position_convention": "zero-based positions in this witness",
            "endpoint_words": {"zero": "(NE)^n", "full": "N^(2n)",
                               "high": "N^(2n-1)E"},
            "area_one_words": (
                "(NE)^i NNEE (NE)^(n-i-2) for 0<=i<=n-2; "
                "(NE)^(n-1)NN for i=n-1"
            ),
        },
        "exhaustive_orders": orders,
        "closed_form_endpoints": endpoints,
        "closed_form_area_one": area_one,
        "order_two_explicit_records": examples,
        "isolated_audit": audit,
        "summary": {
            "exhaustive_order_range": [1, EXHAUSTIVE_MAX_ORDER],
            "paths_checked": sum(row["paths_checked"] for row in orders),
            "forest_regrouping_checks": sum(row["forest_regrouping_checks"] for row in orders),
            "noncrossing_pair_checks": sum(row["noncrossing_pair_checks"] for row in orders),
            "joint_cells_checked": sum(row["joint_cells"] for row in orders),
            "closed_form_endpoint_orders": len(endpoints),
            "closed_form_area_one_orders": len(area_one),
            "area_one_paths_checked": sum(row["classified_path_count"] for row in area_one),
            "full_transpose_obstructions": len(audit["full_transpose_obstruction_orders"]),
            "near_full_transposed_cells_realized": len(
                audit["near_full_transposed_cell_realized_orders"]),
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "stack matching produces a noncrossing partial matching on every ballot word",
                "the active-chord stack gives the immediate strict containing chord",
                "rho equals both the sum of chord depths and the sum of descendant counts",
                "s_nf(Z_n)=n^2, s_nf(F_n)=0, and s_nf(H_n)=1 for every n>=1",
                "for every n>=2, rho is one on A_(n,i), i<n-1, and zero on B_n",
                "the area-one values are n^2 with multiplicity n-1 and n^2-1 once",
                "W_n=NNEE(NE)^(n-2) has joint cell (1,n^2) for every n>=2",
                "unique full-area F_n excludes the required transposed cell (n^2,1)",
                "the candidate is excluded for every n>=2",
            ],
            "finite_computation": (
                "Orders 1 through 7 are exhaustive; endpoint and area-one formulas are "
                "replayed through order 50. These computations verify implementations "
                "and are not substitutes for the arbitrary-order proofs."
            ),
            "saved_target_audit": (
                "An isolated comparison after fixing the construction is restricted to "
                "orders 1 through 4 in the round test. It is not an input to this witness."
            ),
            "does_not_exclude": [
                "other chord statistics, forest statistics, weights, or endpoint repairs",
                "nonlinear or nonlocal statistics outside this fixed formula",
                "central-closure, balanced-word, or other direct-path constructions",
                "the existence of a natural area partner",
            ],
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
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
        "status": "ok", "round": 169, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
