#!/usr/bin/env python3
"""Round 188: no area partner factors through the two-row shape.

A shape-only statistic is s(D)=f(n,e(D)), where e(D)=#E(D), with completely
arbitrary integer values f(n,e).  The two-row shape is (2n-e,e), and the
strict root-filter partition has length e.  For every n>=2, the balanced-shape
collision between the zero-area path and n-1 area-one paths excludes the whole
class by joint q,t-symmetry.  The n=1 exception is exact.

The proof and this witness read no saved target polynomial and use no solver.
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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "two-row-shape-partner-obstruction.json"
EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (20, 50)


class VerificationError(ValueError):
    """A shape, strict-diagram, family, census, or witness check failed."""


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


def ballot_count(n: int, east: int) -> int:
    validate_order(n)
    require(type(east) is int and 0 <= east <= n, (n, east))
    return math.comb(2 * n, east) - (math.comb(2 * n, east - 1) if east else 0)


def extreme_word(n: int, family: str) -> str:
    validate_order(n)
    require(family in ("Z", "F"), family)
    return "NE" * n if family == "Z" else "N" * (2 * n)


def area_one_a_word(n: int, j: int) -> str:
    validate_order(n, 2)
    require(type(j) is int and 0 <= j <= n - 2, (n, j))
    return "NE" * j + "NNEE" + "NE" * (n - j - 2)


def area_one_b_word(n: int) -> str:
    validate_order(n)
    return "NE" * (n - 1) + "NN"


def forced_shape_value_if_partner(n: int, east: int) -> int | None:
    """Endpoint-forced labels; all nonendpoint shapes remain undetermined."""
    validate_order(n)
    require(type(east) is int and 0 <= east <= n, (n, east))
    if east == n:
        return n * n
    if east == 0:
        return 0
    return None


def path_record(word: str) -> dict:
    """Read only actual-path coordinates; no target data are consulted."""
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    two_row.validate_word(n, word)
    rows = two_row.tableau_from_word(word)
    require(two_row.word_from_tableau(rows) == word, word)
    east = word.count("E")
    shape = (len(rows[0]), len(rows[1]))
    require(shape == (2 * n - east, east), (word, shape, east))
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


def expected_family(n: int, family: str, parameter: int | None = None) -> dict:
    """Closed forms for the two endpoints and the one-corner deletions."""
    validate_order(n)
    delta = list(staircase(n))
    if family == "Z":
        require(parameter is None, (n, family, parameter))
        word = extreme_word(n, "Z")
        expected = {"area": 0, "east_count": n, "mu": delta}
    elif family == "F":
        require(parameter is None, (n, family, parameter))
        word = extreme_word(n, "F")
        expected = {"area": n * n, "east_count": 0, "mu": []}
    elif family == "A":
        validate_order(n, 2)
        require(parameter is not None and 0 <= parameter <= n - 2, (n, parameter))
        word = area_one_a_word(n, parameter)
        delta[parameter] -= 1
        expected = {"area": 1, "east_count": n, "mu": delta}
    elif family == "B":
        require(parameter is None, (n, family, parameter))
        word = area_one_b_word(n)
        delta.pop()
        expected = {"area": 1, "east_count": n - 1, "mu": delta}
    else:
        raise VerificationError((n, family, parameter))
    expected["two_row_shape"] = [2 * n - expected["east_count"], expected["east_count"]]
    return {"order": n, "family": family, "parameter": parameter,
            "word": word, **expected}


def family_replay(n: int, family: str, parameter: int | None = None) -> dict:
    expected = expected_family(n, family, parameter)
    actual = path_record(expected["word"])
    for key, value in expected.items():
        if key not in ("order", "family", "parameter"):
            require(actual[key] == value, (n, family, parameter, key, actual[key], value))
    return {**expected, "closed_form_matches": True}


def closed_form_family_replays(n: int) -> list[dict]:
    rows = [family_replay(n, "Z"), family_replay(n, "F"), family_replay(n, "B")]
    if n >= 2:
        rows.extend(family_replay(n, "A", j) for j in range(n - 1))
    return rows


def verify_order(n: int) -> dict:
    """Finite replay only; the class exclusion itself is proved for every n."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    words = sorted(research.enumerate_paths(n))
    records = [path_record(word) for word in words]
    require(len(words) == math.comb(2 * n, n), n)
    shape_histogram = Counter(tuple(row["two_row_shape"]) for row in records)
    require(shape_histogram == Counter({
        (2 * n - east, east): ballot_count(n, east) for east in range(n + 1)
    }), (n, shape_histogram))
    require(all(row["strict_length_equals_east_count"] for row in records), n)

    zero = [row for row in records if row["area"] == 0]
    full = [row for row in records if row["area"] == n * n]
    require([row["word"] for row in zero] == [extreme_word(n, "Z")], n)
    require([row["word"] for row in full] == [extreme_word(n, "F")], n)
    area_one_expected = [area_one_b_word(n)]
    if n >= 2:
        area_one_expected += [area_one_a_word(n, j) for j in range(n - 1)]
    area_one_words = sorted(row["word"] for row in records if row["area"] == 1)
    require(area_one_words == sorted(area_one_expected), (n, area_one_words))
    balanced_area_one = sorted(row["word"] for row in records
                               if row["area"] == 1 and row["east_count"] == n)
    expected_balanced_area_one = sorted(area_one_a_word(n, j) for j in range(n - 1))
    require(balanced_area_one == expected_balanced_area_one, n)

    # If s=f(n,e) is a partner, the established unique-longest-string endpoint
    # theorem forces f(n,n)=n^2 and f(n,0)=0.  Thus the source cell (1,n^2)
    # has n-1 contributions, while its transpose (n^2,1) has none.
    source_coefficient = sum(
        row["area"] == 1 and forced_shape_value_if_partner(n, row["east_count"]) == n * n
        for row in records
    )
    transpose_coefficient = sum(
        row["area"] == n * n and forced_shape_value_if_partner(n, row["east_count"]) == 1
        for row in records
    )
    require(source_coefficient == n - 1, (n, source_coefficient))
    require(transpose_coefficient == 0, n)
    return {
        "order": n,
        "paths_checked": len(words),
        "shape_histogram": {f"{2*n-e},{e}": shape_histogram[(2*n-e, e)]
                            for e in range(n + 1)},
        "balanced_shape": [n, n],
        "balanced_shape_count": ballot_count(n, n),
        "balanced_shape_count_is_catalan": ballot_count(n, n) == math.comb(2*n, n) // (n+1),
        "zero_area_word": zero[0]["word"],
        "full_area_word": full[0]["word"],
        "forced_f_n_n_if_partner": n * n,
        "forced_f_n_0_if_partner": 0,
        "area_one_count": len(area_one_words),
        "area_one_words": area_one_words,
        "balanced_area_one_words": balanced_area_one,
        "source_cell_if_partner": [1, n * n],
        "source_coefficient_if_partner": source_coefficient,
        "transpose_cell": [n * n, 1],
        "transpose_coefficient": transpose_coefficient,
        "shape_only_obstruction": n >= 2 and source_coefficient > 0 and transpose_coefficient == 0,
        "saved_target_compared": False,
    }


def metadata() -> dict:
    return {
        "round": 188,
        "section": 194,
        "date": "2026-12-07",
        "title": "Two-row shape-only area-partner obstruction",
        "fixed_class": (
            "All integer statistics s(D)=f(n,#E(D)), with arbitrary values at every (n,e); equivalently, "
            "all statistics factoring through the two-row SYT shape (2n-e,e) or through (n,len(mu(D)))."
        ),
        "independent_structure_source": "two-row standard Young tableaux and strict shifted diagrams",
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "powers_weights_or_endpoint_patches_scanned": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "shape_coordinates": (
            "For e=#E(D), the N/E position tableau has shape (2n-e,e), and the established root-filter "
            "identity gives len(mu(D))=e.  Hence s=f(n,e) is exactly the class of statistics factoring "
            "through the two-row shape, equivalently through (n,len(mu))."
        ),
        "necessary_endpoint_values": (
            "The established unique-longest-SL2-string theorem and q,t-symmetry force every actual area "
            "partner to satisfy s(Z_n)=n^2 and s(F_n)=0, where Z_n=(NE)^n and F_n=N^(2n).  For a "
            "shape-only statistic this says f(n,n)=n^2 and f(n,0)=0.  No saved target coefficient is read."
        ),
        "balanced_collision_family": (
            "For every n>=2 and 0<=j<=n-2, A_{n,j}=(NE)^j N^2 E^2 (NE)^(n-j-2) has area one and n E-steps. "
            "Its strict diagram is delta_n with zero-based row j shortened by one.  Thus Z_n and all these "
            "n-1 distinct area-one paths have the same balanced two-row shape (n,n)."
        ),
        "joint_cell_exclusion": (
            "If s=f(n,e) were a partner, then f(n,n)=s(Z_n)=n^2, so the A_{n,j} contribute n-1 paths with "
            "(area,s)=(1,n^2).  Joint symmetry would force coefficient at least n-1 at (n^2,1).  But F_n "
            "is the unique full-area path and s(F_n)=f(n,0)=0, so that coefficient is zero.  Since n-1>0, "
            "this is a contradiction for every n>=2."
        ),
        "first_order_sharpness": (
            "At n=1 there are only NE of shape (1,1), area 0, and NN of shape (2,0), area 1.  The shape "
            "values f(1,1)=1 and f(1,0)=0 give joint polynomial t+q, which is symmetric.  Thus n=1 is a "
            "genuine degenerate exception, not a missing case in the proof."
        ),
        "conclusion": (
            "No integer area partner factors through the two-row shape for any fixed n>=2, even if the "
            "shape labels f(n,e) are chosen independently and nonuniformly.  This closes the whole class; "
            "it does not exclude statistics using tableau entries, path positions, area jointly, or the "
            "full strict diagram."
        ),
        "direct_exclusion_for_all_n_at_least": 2,
        "finite_enumeration_used_in_proof": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    families = [row for n in FORMULA_REPLAY_ORDERS for row in closed_form_family_replays(n)]
    require(sum(row["paths_checked"] for row in finite) == 1274, finite)
    require(len(families) == 176, len(families))
    require(all(row["shape_only_obstruction"] for row in finite if row["order"] >= 2), finite)
    require(not finite[0]["shape_only_obstruction"], finite[0])
    second_order = []
    for word in sorted(research.enumerate_paths(2)):
        row = path_record(word)
        east = row["east_count"]
        row["shape_value_if_partner"] = forced_shape_value_if_partner(2, east)
        second_order.append(row)
    require([(row["word"], row["area"], row["east_count"], row["shape_value_if_partner"])
             for row in second_order] == [
        ("NENE", 0, 2, 4), ("NENN", 1, 1, None), ("NNEE", 1, 2, 4),
        ("NNEN", 2, 1, None), ("NNNE", 3, 1, None), ("NNNN", 4, 0, 0),
    ], second_order)
    first_order = [
        {"word": "NE", "two_row_shape": [1, 1], "area": 0, "shape_value": 1, "monomial": "t"},
        {"word": "NN", "two_row_shape": [2, 0], "area": 1, "shape_value": 0, "monomial": "q"},
    ]
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_verification": finite,
        "closed_form_family_replays": families,
        "second_order_table": second_order,
        "first_order_shape_partner": {
            "records": first_order,
            "joint_polynomial": "q+t",
            "q_t_symmetric": True,
        },
        "summary": {
            "shape_only_statistics_excluded_for_all_n_at_least": 2,
            "first_order_shape_partner_exists": True,
            "arbitrary_nonuniform_shape_labels_allowed": True,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "paths_checked_per_order_sum": 1274,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_family_records": len(families),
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
                "The shape collision, necessary endpoint values, full-area uniqueness, and resulting "
                "contradiction are proved in general.  Exhaustion and closed-form replay are only checks."
            ),
            "scope": (
                "Only shape-only statistics are excluded.  No statement covers statistics using more than "
                "(n,#E), nor all statistics derived from mu, nor all natural area partners.  No alternative "
                "power, weighting, complement, or endpoint patch was scanned."
            ),
            "relation_to_round_187": (
                "The Durfee-square statistic e^2 is one member of this class.  This round generalizes the "
                "earlier joint-cell obstruction to the whole shape factorization; it does not reproduce or "
                "replace the earlier independent one-fiber cardinality proof."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, saved-target decomposition, or global "
                "q,t-symmetry mechanism is constructed.  The original problem remains unsolved."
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
        "status": "ok", "round": 188, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
