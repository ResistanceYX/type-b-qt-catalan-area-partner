#!/usr/bin/env python3
"""Round 168: mixed ideal/filter cover chains on the original type B path.

For the path root ideal I and complementary root filter F, count triples
p <dot q <dot r with p in I and q,r in F.  The fixed statistic is
|F| plus this mixed-chain count.  The construction does not read targets.

The mixed term vanishes exactly on (NE)^n, N^(2n), and N^(2n-1)E.  On the
n area-one paths its complete census is 1,1 for n=2 and
1,3,4,...,4,2 for n>=3.  Consequently the candidate is excluded by q,t
symmetry for every n>=2, despite passing all three endpoint values.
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "mixed-filter-chain.json"
EXHAUSTIVE_MAX_ORDER = 7
FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    """A root-ideal, chain census, closed formula, or witness check failed."""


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


def upper_covers(cell: tuple[int, int], cells: set[tuple[int, int]] |
                 frozenset[tuple[int, int]]) -> list[tuple[int, int]]:
    i, j = cell
    return [root for root in ((i - 1, j), (i, j + 1)) if root in cells]


def lower_covers(cell: tuple[int, int], cells: set[tuple[int, int]] |
                 frozenset[tuple[int, int]]) -> list[tuple[int, int]]:
    i, j = cell
    return [root for root in ((i + 1, j), (i, j - 1)) if root in cells]


def analyze_path(word: str) -> dict:
    """Return the full ideal/filter geometry and two regroupings of M."""
    n = validate_word(word)
    cells = research.root_poset_cells(n)
    ideal = research.path_cells(word)
    require(len(ideal) == research.area(word), word)
    require(ideal <= cells, word)
    for root in ideal:
        require(all(lower in ideal for lower in lower_covers(root, cells)),
                (word, root, "not an ideal"))
    complement = cells - ideal
    for root in complement:
        require(all(upper in complement for upper in upper_covers(root, cells)),
                (word, root, "not a filter"))

    crossing_edges = []
    chains = []
    for p in sorted(ideal):
        for q in upper_covers(p, cells):
            if q not in complement:
                continue
            crossing_edges.append([list(p), list(q)])
            for r in upper_covers(q, cells):
                if r in complement:
                    chains.append([list(p), list(q), list(r)])
    activity_count = 0
    for q in complement:
        entries = sum(p in ideal for p in lower_covers(q, cells))
        exits = sum(r in complement for r in upper_covers(q, cells))
        activity_count += entries * exits
    require(activity_count == len(chains), (word, activity_count, len(chains)))
    return {
        "word": word,
        "order": n,
        "area": len(ideal),
        "ideal": [list(root) for root in sorted(ideal)],
        "complement_filter": [list(root) for root in sorted(complement)],
        "coarea": len(complement),
        "crossing_edges": crossing_edges,
        "crossing_edge_count": len(crossing_edges),
        "mixed_chains": chains,
        "mixed_chain_count": len(chains),
        "boundary_activity_regrouping": activity_count,
        "statistic": len(complement) + len(chains),
    }


def path_record(word: str) -> dict:
    row = analyze_path(word)
    return {key: row[key] for key in (
        "word", "order", "area", "coarea", "crossing_edge_count",
        "mixed_chain_count", "statistic")}


def statistic(word: str) -> int:
    return path_record(word)["statistic"]


def endpoint_words(n: int) -> dict[str, str]:
    require(type(n) is int and n >= 1, n)
    return {
        "zero": "NE" * n,
        "full": "N" * (2 * n),
        "high": "N" * (2 * n - 1) + "E",
    }


def endpoint_certificate(n: int) -> dict:
    words = endpoint_words(n)
    expected = {"zero": n * n, "full": 0, "high": 1}
    result = {"order": n, "endpoints": {}}
    for name, word in words.items():
        row = path_record(word)
        require(row["statistic"] == expected[name], (n, name, row))
        require(row["mixed_chain_count"] == 0, (n, name, row))
        result["endpoints"][name] = row
    return result


def area_one_word(n: int, i: int) -> str:
    """The singleton ideal {(i,i+1)}, in the section 105 classification."""
    require(type(n) is int and n >= 2 and type(i) is int and 0 <= i < n, (n, i))
    if i < n - 1:
        return "NE" * i + "NNEE" + "NE" * (n - i - 2)
    return "NE" * (n - 1) + "NN"


def area_one_chain_formula(n: int, i: int) -> int:
    require(type(n) is int and n >= 2 and type(i) is int and 0 <= i < n, (n, i))
    if n == 2 or i == 0:
        return 1
    if i == 1:
        return 3
    if i == n - 1:
        return 2
    return 4


def area_one_certificate(n: int) -> dict:
    require(type(n) is int and n >= 2, n)
    counts = []
    values = []
    for i in range(n):
        word = area_one_word(n, i)
        row = analyze_path(word)
        expected = area_one_chain_formula(n, i)
        require(row["area"] == 1 and row["ideal"] == [[i, i + 1]], (n, i, row))
        require(row["mixed_chain_count"] == expected, (n, i, row))
        require(row["statistic"] == n * n - 1 + expected, (n, i, row))
        counts.append(expected)
        values.append(row["statistic"])
    size = n * n
    if n == 2:
        require(Counter(counts) == Counter({1: 2}), counts)
    else:
        require(Counter(counts) == Counter({1: 1, 3: 1, 4: n - 3, 2: 1}), counts)
    require(min(values) == size and all(value > size - 1 for value in values), values)
    return {
        "order": n,
        "classified_path_count": n,
        "singleton_root_checks": n,
        "chain_counts": counts,
        "statistic_values": values,
        "minimum_statistic": size,
        "W_n_word": area_one_word(n, 0),
        "W_n_joint_cell": [1, size],
    }


def verify_order(n: int) -> dict:
    require(type(n) is int and 1 <= n <= EXHAUSTIVE_MAX_ORDER, n)
    paths = research.enumerate_paths(n)
    expected_zero = set(endpoint_words(n).values())
    joint = Counter()
    zero_words = []
    for word in paths:
        row = analyze_path(word)
        joint[(row["area"], row["statistic"])] += 1
        if row["mixed_chain_count"] == 0:
            zero_words.append(word)
        require((row["mixed_chain_count"] == 0) == (word in expected_zero),
                (n, word, row["mixed_chain_count"]))
    histogram = [[area, value, joint[(area, value)]] for area, value in sorted(joint)]
    require(sum(row[2] for row in histogram) == len(paths), n)
    return {
        "order": n,
        "paths_checked": len(paths),
        "mixed_chain_regrouping_checks": len(paths),
        "joint_cells": len(histogram),
        "area_mixed_chain_histogram": histogram,
        "zero_mixed_words": sorted(zero_words),
    }


def build_analysis() -> dict:
    # Construction, direct chain counts, and formula replay precede every audit.
    orders = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    endpoints = [endpoint_certificate(n) for n in range(1, FORMULA_MAX_ORDER + 1)]
    area_one = [area_one_certificate(n) for n in range(2, FORMULA_MAX_ORDER + 1)]
    examples = [analyze_path(word) for word in sorted(research.enumerate_paths(2))]

    # Necessary partner conditions are isolated here and use no saved target file.
    audit = {
        "necessary_conditions_source": (
            "unique full and near-full paths, the candidate endpoint formulas, "
            "and q,t-symmetry; no saved target coefficients"
        ),
        "necessary_endpoint_values": {"zero": "n^2", "full": 0, "high": 1},
        "all_three_endpoint_values_pass_through_order": FORMULA_MAX_ORDER,
        "full_transpose_obstruction_orders": [],
        "near_full_transpose_obstruction_orders": [],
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
        # H_n uniquely gives (N-1,1); its transpose (1,N-1) is empty here.
        require(endpoints[n - 1]["endpoints"]["high"]["statistic"] == 1, n)
        require(row["minimum_statistic"] > size - 1, row)
        audit["near_full_transpose_obstruction_orders"].append(n)
    require(audit["full_transpose_obstruction_orders"] ==
            list(range(2, FORMULA_MAX_ORDER + 1)), audit)

    return {
        "metadata": {
            "round": 168,
            "section": 174,
            "title": "mixed ideal/filter cover chains and area-one obstruction",
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "central_closure_or_zeta_used": False,
            "natural_area_partner_constructed": False,
            "individual_second_exponent_identified": False,
            "original_problem_solved": False,
            "literature_boundary": (
                "Root ideals, complementary filters, and cover relations are classical. "
                "Public searches did not locate this exact mixed three-root chain "
                "statistic, its area-one census, and the two symmetry obstructions as "
                "one formulation; this is not a priority claim."
            ),
        },
        "definitions": {
            "path_set": "ballot N/E words of length 2n",
            "root_poset": "(i,j) with 0<=i<j and i+j<=2n-1",
            "root_order": "(i,j)<= (i',j') iff i'<=i and j'>=j",
            "upper_covers": "(i-1,j) and (i,j+1), when present",
            "ideal": "original path area cells I(D)",
            "filter": "F(D)=T_n minus I(D)",
            "mixed_chains": "triples p<dot q<dot r with p in I and q,r in F",
            "statistic": "|F| + number of mixed chains",
            "endpoint_words": {"zero": "(NE)^n", "full": "N^(2n)",
                               "high": "N^(2n-1)E"},
            "area_one_words": (
                "(NE)^i NNEE (NE)^(n-i-2) for 0<=i<=n-2; "
                "(NE)^(n-1) NN for i=n-1"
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
            "mixed_chain_regrouping_checks": sum(
                row["mixed_chain_regrouping_checks"] for row in orders),
            "joint_cells_checked": sum(row["joint_cells"] for row in orders),
            "zero_mixed_paths_checked": sum(len(row["zero_mixed_words"]) for row in orders),
            "closed_form_endpoint_orders": len(endpoints),
            "closed_form_area_one_orders": len(area_one),
            "area_one_paths_checked": sum(row["classified_path_count"] for row in area_one),
            "full_transpose_obstructions": len(audit["full_transpose_obstruction_orders"]),
            "near_full_transpose_obstructions": len(
                audit["near_full_transpose_obstruction_orders"]),
            "partner_candidates_constructed": 0,
        },
        "evidence_boundary": {
            "arbitrary_order_results": [
                "M(D) is nonnegative and vanishes exactly on Z_n,F_n,H_n",
                "s_mc(Z_n)=n^2, s_mc(F_n)=0, and s_mc(H_n)=1 for every n>=1",
                "the n area-one ideals are exactly the singletons {(i,i+1)}",
                "for n=2 the area-one chain counts are 1,1",
                "for n>=3 they are 1,3,4,...,4,2, with n-3 entries equal to 4",
                "W_n=NNEE(NE)^(n-2) has joint cell (1,n^2) for every n>=2",
                "unique full-area F_n excludes its transpose (n^2,1)",
                "unique near-full H_n forces (1,n^2-1), but every area-one value is >=n^2",
                "the candidate is excluded for every n>=2",
            ],
            "finite_computation": (
                "Orders 1 through 7 are exhaustive; endpoint and area-one formulas are "
                "replayed through order 50.  These computations verify implementations "
                "and are not substitutes for the arbitrary-order proofs."
            ),
            "saved_target_audit": (
                "Exploratory comparison after fixing the construction found agreement "
                "at n=1 and failure at n=2,3,4.  It is not an input to this witness."
            ),
            "does_not_exclude": [
                "other chain lengths, weights, or endpoint repairs not defined here",
                "nonlinear or nonlocal statistics",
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
        "status": "ok", "round": 168, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
