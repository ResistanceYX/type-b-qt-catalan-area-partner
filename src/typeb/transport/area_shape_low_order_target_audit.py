#!/usr/bin/env python3
"""Round 189 isolated saved-target audit for orders one through three.

This module is deliberately separate from the target-free arbitrary-order
area/shape obstruction.  It reads data/polynomials.json, verifies exact
assignments at orders one and two, and proves the order-three obstruction from
the two-element area-one balanced-shape fiber and the saved area-one target row.
No solver is used and no order beyond three is audited here.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import math
import sys
from pathlib import Path

from typeb.core import research
from typeb.transport import area_shape_partner_obstruction as joint

ROOT = Path(__file__).resolve().parents[3]
TARGET_FILE = ROOT / "data" / "polynomials.json"
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-shape-low-order-target-audit.json"
AUDIT_ORDERS = (1, 2, 3)


class VerificationError(ValueError):
    """A low-order path, assignment, saved target, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def term_list(terms: Counter) -> list[list[int]]:
    return [[area, second, int(coefficient)]
            for (area, second), coefficient in sorted(terms.items())]


def is_symmetric(terms: Counter) -> bool:
    return all(terms[(area, second)] == terms[(second, area)]
               for area, second in terms)


def load_low_order_targets(path: Path = TARGET_FILE) -> dict[int, Counter]:
    """Load the committed file but expose only the three authorized audit orders."""
    targets = research.load_targets(path)
    require(set(targets) >= set(AUDIT_ORDERS), sorted(targets))
    return {n: targets[n] for n in AUDIT_ORDERS}


def actual_records(n: int) -> list[dict]:
    require(n in AUDIT_ORDERS, n)
    words = sorted(research.enumerate_paths(n))
    records = [joint.path_record(word) for word in words]
    require(len(records) == math.comb(2 * n, n), n)
    require(sum(row["area"] == 1 for row in records) == n, n)
    return records


def prescribed_assignment(n: int) -> dict[tuple[int, int], int]:
    if n == 1:
        pairs = [((0, 1), 1), ((1, 0), 0)]
    elif n == 2:
        pairs = [
            ((0, 2), 4), ((1, 1), 1), ((1, 2), 3),
            ((2, 1), 2), ((3, 1), 1), ((4, 0), 0),
        ]
    else:
        raise VerificationError(("no successful assignment is prescribed", n))
    return dict(pairs)


def exact_assignment_audit(n: int, saved_target: Counter) -> dict:
    """Verify a displayed assignment against every path and every saved term."""
    require(n in (1, 2), n)
    records = actual_records(n)
    assignment = prescribed_assignment(n)
    occurring = {(row["area"], row["east_count"]) for row in records}
    require(set(assignment) == occurring, (n, assignment, occurring))
    generated = Counter()
    assigned_records = []
    for row in records:
        key = (row["area"], row["east_count"])
        second = assignment[key]
        generated[(row["area"], second)] += 1
        assigned_records.append({**row, "assigned_second_exponent": second})
    require(generated == saved_target, (n, generated, saved_target))
    require(is_symmetric(generated) and is_symmetric(saved_target), n)
    polynomial = "q+t" if n == 1 else "t^4+qt+qt^3+q^2t^2+q^3t+q^4"
    return {
        "order": n,
        "paths_checked": len(records),
        "assignment": [
            {"area": area, "east_count": east, "second_exponent": assignment[(area, east)]}
            for area, east in sorted(assignment)
        ],
        "records": assigned_records,
        "generated_terms": term_list(generated),
        "saved_target_terms": term_list(saved_target),
        "joint_polynomial": polynomial,
        "exact_target_match": True,
        "q_t_symmetric": True,
        "assignment_is_target_guided_finite_witness": True,
        "natural_or_uniform_formula_claimed": False,
    }


def third_order_area_one_obstruction(saved_target: Counter) -> dict:
    """Exclude every integer label on the two-path balanced area-one fiber."""
    records = actual_records(3)
    area_one = [row for row in records if row["area"] == 1]
    require([(row["word"], row["east_count"]) for row in area_one] == [
        ("NENENN", 2), ("NENNEE", 3), ("NNEENE", 3),
    ], area_one)
    target_row = Counter({key: value for key, value in saved_target.items()
                          if key[0] == 1})
    require(term_list(target_row) == [[1, 4, 1], [1, 6, 1], [1, 8, 1]], target_row)
    balanced = [row for row in area_one if row["east_count"] == 3]
    singleton = [row for row in area_one if row["east_count"] == 2]
    require(len(balanced) == 2 and len(singleton) == 1, area_one)
    require(all(row["two_row_shape"] == [3, 3] for row in balanced), balanced)
    cases = []
    for label in (4, 6, 8):
        cases.append({
            "case": f"common_label_equals_{label}",
            "common_label": label,
            "common_label_domain": "the single integer specified by common_label",
            "generated_cell": [1, label],
            "generated_coefficient_from_balanced_fiber_alone": 2,
            "saved_target_coefficient": target_row[(1, label)],
            "contradiction": True,
        })
    cases.append({
        "case": "common_label_outside_4_6_8",
        "common_label": None,
        "common_label_domain": "any integer other than 4, 6, or 8; null is only a display marker",
        "generated_cell": None,
        "generated_coefficient_from_balanced_fiber_alone": 2,
        "saved_target_coefficient": 0,
        "contradiction": True,
    })
    require(all(row["contradiction"] for row in cases), cases)
    return {
        "order": 3,
        "area_one_paths": area_one,
        "balanced_area_one_words": [row["word"] for row in balanced],
        "balanced_area_one_shape": [3, 3],
        "balanced_area_one_fiber_size": 2,
        "singleton_area_one_word": singleton[0]["word"],
        "singleton_east_count": 2,
        "saved_target_area_one_terms": term_list(target_row),
        "common_label_cases": cases,
        "singleton_label_cannot_remove_the_multiplicity_two": True,
        "assignment_exists": False,
        "reason": (
            "Whatever integer label f(3,1,3) takes, the two balanced area-one paths contribute "
            "coefficient at least two at one cell. If that label is 4, 6, or 8 the saved coefficient "
            "is one; otherwise it is zero. The singleton path cannot cancel a nonnegative contribution."
        ),
        "solver_used": False,
        "finite_saved_target_evidence": True,
        "target_free_arbitrary_order_claim": False,
    }


def metadata() -> dict:
    return {
        "round": 189,
        "section": 195,
        "date": "2026-12-07",
        "title": "Isolated orders-one-to-three saved-target audit for area and shape",
        "fixed_class": (
            "All integer statistics s(D)=f(n,area(D),#E(D)); each occurring fiber may receive an "
            "independent integer label, with no cross-fiber or cross-order formula required."
        ),
        "saved_target_file": "data/polynomials.json",
        "target_file_read": True,
        "saved_target_compared": True,
        "saved_target_orders_compared": list(AUDIT_ORDERS),
        "target_free": False,
        "solver_used": False,
        "target_free_main_analysis_rebuilt": False,
        "orders_beyond_three_audited": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def build_analysis(target_path: Path = TARGET_FILE) -> dict:
    targets = load_low_order_targets(target_path)
    exact = [exact_assignment_audit(n, targets[n]) for n in (1, 2)]
    third = third_order_area_one_obstruction(targets[3])
    require([row["order"] for row in exact] == [1, 2], exact)
    require(all(row["exact_target_match"] for row in exact), exact)
    require(third["assignment_exists"] is False, third)
    return {
        "metadata": metadata(),
        "exact_low_order_assignments": exact,
        "third_order_area_one_obstruction": third,
        "summary": {
            "saved_target_orders_compared": list(AUDIT_ORDERS),
            "exact_area_shape_partner_assignment_exists_at_orders": [1, 2],
            "area_shape_partner_assignment_exists_at_order_3": False,
            "orders_one_to_three_classified_against_saved_targets": True,
            "order_3_obstruction_is_finite_saved_target_audit": True,
            "orders_at_least_4_claimed_by_this_audit": False,
            "target_free_arbitrary_order_theorem_included": False,
            "saved_target_coefficients_used": True,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "orders_one_and_two": (
                "The displayed fiber assignments exactly reproduce the committed saved targets and are "
                "q,t-symmetric. They are finite target-guided witnesses, not natural or uniform formulas."
            ),
            "order_three": (
                "Nonexistence at order three is proved only against the committed saved target. The "
                "area-one balanced fiber has two paths, while every saved area-one coefficient is one. "
                "This finite audit is not promoted to a target-free or arbitrary-order theorem."
            ),
            "relation_to_main_theorem": (
                "The separate target-free main witness excludes the class for every n>=4. Combining that "
                "theorem with this isolated audit gives existence at n=1,2 and nonexistence at every n>=3 "
                "for the actual saved targets, but the combined statement is not wholly target-free at n=3."
            ),
            "scope": (
                "Only area jointly with #E, two-row shape, or strict-diagram length is audited. No statement "
                "covers statistics using tableau entries, exact step positions, or the full strict diagram."
            ),
            "original_problem": (
                "No natural area partner, actual individual second exponent, arbitrary-order saved target, "
                "complete target decomposition, or global symmetry mechanism is constructed. The original "
                "problem remains unsolved."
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
        print("optimized mode is refused by the saved-target audit entry point", file=sys.stderr)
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
