#!/usr/bin/env python3
"""Round 189: no area partner factors through (area, two-row shape) for n>=4.

Every integer label f(n,area,e) is allowed, with no uniform formula across
fibers or orders.  The area-two fiber consists of double-corner deletions.
It splits into sizes C(n-1,2) at e=n and n-1 at e=n-1.  The unique longest
SL2-string forces target coefficient one at (2,n^2-2).  For n>=4 both group
sizes exceed one, so no assignment can produce that coefficient.

This target-free module reads no saved target and uses no solver.  The exact
orders 1--3 are handled by a separate, explicitly saved-target audit module.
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
from typeb.rowmotion import global_strict_partition as strict

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-shape-partner-obstruction.json"
EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(2, 13))
ARITHMETIC_REPLAY_ORDERS = (2, 3, 4, 5, 12, 20, 50)


class VerificationError(ValueError):
    """A path, double-corner, fiber, coefficient, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def shape_for_east(n: int, east: int) -> tuple[int, int]:
    validate_order(n)
    require(type(east) is int and 0 <= east <= n, (n, east))
    return (2 * n - east, east)


def double_corner_partition(n: int, i: int, j: int) -> tuple[int, ...]:
    """Delete the terminal cells of zero-based rows i<j in the staircase."""
    validate_order(n, 2)
    require(type(i) is int and type(j) is int and 0 <= i < j < n, (n, i, j))
    mu = list(staircase(n))
    mu[i] -= 1
    mu[j] -= 1
    if mu[-1] == 0:
        mu.pop()
    require(all(mu[k] > mu[k + 1] for k in range(len(mu) - 1)), (n, i, j, mu))
    require(sum(mu) == n * n - 2, (n, i, j, mu))
    return tuple(mu)


def double_corner_word(n: int, i: int, j: int) -> str:
    return strict.path_from_partition(n, double_corner_partition(n, i, j))


def area_two_group_sizes(n: int) -> tuple[int, int]:
    """Return sizes at e=n and e=n-1, retaining a zero group at n=2."""
    validate_order(n, 2)
    return (math.comb(n - 1, 2), n - 1)


def possible_forced_coefficients_from_sizes(sizes) -> list[int]:
    """Possible coefficients when each whole fiber either hits a label or not."""
    positive = [int(size) for size in sizes if size]
    require(all(size > 0 for size in positive), sizes)
    possible = {0}
    for size in positive:
        possible |= {value + size for value in tuple(possible)}
    return sorted(possible)


def possible_area_two_forced_coefficients(n: int) -> list[int]:
    validate_order(n, 2)
    return possible_forced_coefficients_from_sizes(area_two_group_sizes(n))


def path_record(word: str) -> dict:
    """Read only actual-path coordinates; no target data are consulted."""
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    two_row.validate_word(n, word)
    rows = two_row.tableau_from_word(word)
    require(two_row.word_from_tableau(rows) == word, word)
    east = word.count("E")
    shape = (len(rows[0]), len(rows[1]))
    require(shape == shape_for_east(n, east), (word, shape, east))
    mu = strict.root_filter_partition(n, word)
    require(strict.path_from_partition(n, mu) == word, (word, mu))
    require(len(mu) == east, (word, mu, east))
    area = research.area(word)
    require(area == n * n - sum(mu), (word, area, mu))
    return {
        "word": word,
        "area": area,
        "east_count": east,
        "two_row_shape": list(shape),
        "tableau": [list(rows[0]), list(rows[1])],
        "mu": list(mu),
        "strict_length_equals_east_count": True,
    }


def double_corner_record(n: int, i: int, j: int) -> dict:
    mu = double_corner_partition(n, i, j)
    word = double_corner_word(n, i, j)
    actual = path_record(word)
    east = n if j < n - 1 else n - 1
    expected = {
        "area": 2,
        "east_count": east,
        "two_row_shape": list(shape_for_east(n, east)),
        "mu": list(mu),
    }
    for key, value in expected.items():
        require(actual[key] == value, (n, i, j, key, actual[key], value))
    return {"order": n, "zero_based_rows": [i, j], "word": word,
            **expected, "closed_form_matches": True}


def closed_form_family_replays(n: int) -> list[dict]:
    validate_order(n, 2)
    return [double_corner_record(n, i, j)
            for i in range(n - 1) for j in range(i + 1, n)]


def arithmetic_replay(n: int) -> dict:
    validate_order(n, 2)
    sizes = area_two_group_sizes(n)
    possible = possible_forced_coefficients_from_sizes(sizes)
    obstruction = n >= 4 and 1 not in possible
    require(obstruction == (n >= 4), (n, sizes, possible))
    if n >= 4:
        require(all(size > 1 for size in sizes), (n, sizes))
    return {
        "order": n,
        "group_sizes_at_e_n_and_e_n_minus_1": list(sizes),
        "possible_coefficients_at_forced_cell": possible,
        "required_coefficient": 1,
        "target_free_obstruction": obstruction,
        "paths_or_saved_target_read": False,
    }


def verify_order(n: int) -> dict:
    """Finite replay only; the class exclusion itself is proved for every n>=4."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    words = sorted(research.enumerate_paths(n))
    records = [path_record(word) for word in words]
    require(len(words) == math.comb(2 * n, n), n)
    area_two = sorted((row for row in records if row["area"] == 2),
                      key=lambda row: row["word"])
    expected = sorted((double_corner_record(n, i, j)
                       for i in range(n - 1) for j in range(i + 1, n)),
                      key=lambda row: row["word"]) if n >= 2 else []
    require([row["word"] for row in area_two] == [row["word"] for row in expected],
            (n, area_two, expected))
    require(all(actual["mu"] == family["mu"] and
                actual["east_count"] == family["east_count"]
                for actual, family in zip(area_two, expected)), n)
    actual_histogram = Counter(row["east_count"] for row in area_two)
    if n >= 2:
        sizes = area_two_group_sizes(n)
        expected_histogram = Counter({n: sizes[0], n - 1: sizes[1]})
        possible = possible_area_two_forced_coefficients(n)
        obstruction = n >= 4 and 1 not in possible
        require(obstruction == (n >= 4), (n, possible))
    else:
        sizes = None
        expected_histogram = Counter()
        possible = None
        obstruction = False
    require(actual_histogram == expected_histogram, (n, actual_histogram, expected_histogram))
    return {
        "order": n,
        "paths_checked": len(words),
        "area_two_count": len(area_two),
        "area_two_count_formula": math.comb(n, 2),
        "area_two_words": [row["word"] for row in area_two],
        "area_two_east_histogram": {str(east): actual_histogram[east]
                                    for east in sorted(actual_histogram)},
        "group_sizes_at_e_n_and_e_n_minus_1": list(sizes) if sizes is not None else None,
        "forced_cell": [2, n * n - 2] if n >= 2 else None,
        "required_coefficient_from_unique_longest_string": 1 if n >= 2 else None,
        "possible_coefficients_at_forced_cell": possible,
        "target_free_obstruction": obstruction,
        "saved_target_compared": False,
    }


def metadata() -> dict:
    return {
        "round": 189,
        "section": 195,
        "date": "2026-12-07",
        "title": "Area and two-row-shape joint factorization obstruction",
        "fixed_class": (
            "All integer statistics s(D)=f(n,area(D),#E(D)), with arbitrary values at every "
            "(n,area,e); equivalently, all statistics factoring through area jointly with the "
            "two-row SYT shape or with (n,len(mu(D)))."
        ),
        "independent_structure_source": (
            "double-corner deletions of the strict shifted staircase and the unique longest SL2-string"
        ),
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "low_order_saved_target_audit_included": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "factorization_class": (
            "For each fixed n, allow an arbitrary integer f(n,a,e) on every occurring (area,e) fiber. "
            "Since the two-row shape is (2n-e,e) and len(mu)=e, this is exactly the class reading area "
            "jointly with two-row shape or strict-diagram length.  No cross-fiber or cross-order formula "
            "is required."
        ),
        "double_corner_classification": (
            "Area two is equivalent to |mu|=n^2-2.  The established complete classification says mu is "
            "delta_n with terminal cells deleted in two distinct zero-based rows i<j.  If j<n-1 the "
            "length remains n; if j=n-1 the last part 1 disappears and the length is n-1.  Hence the two "
            "shape fibers have sizes C(n-1,2) and n-1 respectively."
        ),
        "forced_cell": (
            "The unique longest SL2-string contains q^(n^2-2)t^2.  The area n^2-2 fiber is unique, and "
            "q,t-symmetry therefore forces target coefficient exactly one at (area,s)=(2,n^2-2).  This "
            "is an established target-independent necessary condition, not a saved-target lookup."
        ),
        "subset_sum_exclusion": (
            "Under s=f(n,area,e), each shape fiber either assigns its common label n^2-2 or does not. "
            "The coefficient at the forced cell is therefore a subset sum of C(n-1,2) and n-1.  For every "
            "n>=4 both sizes exceed one, so no such subset sum equals the required coefficient one.  Thus "
            "no member of the entire joint factorization class is an area partner."
        ),
        "low_order_boundary": (
            "At n=2 the only nonempty area-two group has size one; at n=3 the group sizes are one and two. "
            "The target-free subset-sum argument therefore does not exclude orders two or three.  Exact "
            "existence at orders one and two and nonexistence at order three are recorded only in a separate "
            "finite saved-target audit, never promoted to this arbitrary-order proof."
        ),
        "conclusion": (
            "For every fixed n>=4, no integer area partner factors through (area,#E), equivalently through "
            "area jointly with the two-row shape or strict-diagram length, even with wholly nonuniform fiber "
            "labels.  Statistics reading tableau entries, exact step positions, the full strict diagram, or "
            "other information are not covered."
        ),
        "direct_exclusion_for_all_n_at_least": 4,
        "finite_enumeration_used_in_proof": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    families = [row for n in FORMULA_REPLAY_ORDERS for row in closed_form_family_replays(n)]
    arithmetic = [arithmetic_replay(n) for n in ARITHMETIC_REPLAY_ORDERS]
    require(sum(row["paths_checked"] for row in finite) == 1274, finite)
    require(len(families) == math.comb(13, 3) == 286, len(families))
    require(all(row["target_free_obstruction"] for row in finite if row["order"] >= 4), finite)
    require(all(not row["target_free_obstruction"] for row in finite if row["order"] < 4), finite)
    require(all(row["target_free_obstruction"] == (row["order"] >= 4) for row in arithmetic), arithmetic)
    boundary = []
    for n in (2, 3, 4):
        row = arithmetic_replay(n)
        boundary.append({"order": n,
                         "group_sizes": row["group_sizes_at_e_n_and_e_n_minus_1"],
                         "possible_forced_coefficients": row["possible_coefficients_at_forced_cell"],
                         "required_coefficient": 1,
                         "target_free_obstruction": row["target_free_obstruction"]})
    require([row["possible_forced_coefficients"] for row in boundary] == [
        [0, 1], [0, 1, 2, 3], [0, 3, 6],
    ], boundary)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_verification": finite,
        "closed_form_family_replays": families,
        "pure_arithmetic_replays": arithmetic,
        "target_free_argument_boundary": boundary,
        "summary": {
            "area_shape_statistics_excluded_for_all_n_at_least": 4,
            "arbitrary_nonuniform_area_shape_labels_allowed": True,
            "orders_one_to_three_decided_by_this_target_free_theorem": False,
            "separate_saved_target_low_order_audit_included": False,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "paths_checked_per_order_sum": 1274,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_family_records": len(families),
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
                "The double-corner split, longest-string forced cell, and subset-sum contradiction are proved "
                "for every n>=4.  Exhaustion, formula replay, and high-order arithmetic are only checks."
            ),
            "low_orders": (
                "This witness deliberately does not decide the actual target at n=1,2,3.  A separate audit "
                "reads saved targets only at those orders.  Its finite evidence is not part of this theorem."
            ),
            "scope": (
                "Only statistics factoring through area jointly with #E, two-row shape, or strict-diagram "
                "length are excluded.  No statement covers tableau entries, exact positions, the full strict "
                "diagram, or all natural statistics.  No weighted, complemented, or endpoint-patched variants "
                "are scanned."
            ),
            "relation_to_round_188": (
                "Adding area unlocks the balanced zero/area-one collision used by the shape-only theorem.  "
                "The new obstruction is instead at area two and starts at n=4; it is not a restatement of the "
                "round-188 full-area transpose argument."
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
        "status": "ok", "round": 189, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
