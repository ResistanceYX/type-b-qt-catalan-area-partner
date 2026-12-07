#!/usr/bin/env python3
"""Round 187: arbitrary-order Durfee-square fiber obstruction.

For D in E_n, let mu(D) be its strict partition inside delta_n and let
gamma(D)=double(mu(D)).  The Durfee side of gamma is len(mu), so the fixed
statistic is d(D)=len(mu)^2.  It is not an area partner for any n>=2.

The arbitrary-order proof uses only strict-diagram deletion corners and the
root-filter geometry.  Finite enumeration is a separate consistency check.
No saved target polynomial is read and no solver is used.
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
from typeb.rowmotion import global_strict_partition as strict
from typeb.transport import central_dyck_cell_fold as fold

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "durfee-square-fiber-obstruction.json"
EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (20, 50)


class VerificationError(ValueError):
    """A diagram, ballot, closed-form family, census, or witness check failed."""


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


def ordinary_durfee_side(gamma) -> int:
    gamma = fold.validate_partition(gamma)
    side = 0
    while side < len(gamma) and gamma[side] >= side + 1:
        side += 1
    return side


def ballot_count(n: int, east: int) -> int:
    validate_order(n)
    require(type(east) is int and 0 <= east <= n, (n, east))
    value = math.comb(2 * n, east) - (math.comb(2 * n, east - 1) if east else 0)
    require(value == (2 * n - 2 * east + 1) * math.comb(2 * n, east)
            // (2 * n - east + 1), (n, east, value))
    return value


def one_part_word(n: int, k: int) -> str:
    validate_order(n)
    require(type(k) is int and 1 <= k <= 2 * n - 1, (n, k))
    return "N" * (2 * n - k) + "E" + "N" * (k - 1)


def area_one_a_word(n: int, j: int) -> str:
    validate_order(n, 2)
    require(type(j) is int and 0 <= j <= n - 2, (n, j))
    return "NE" * j + "NNEE" + "NE" * (n - j - 2)


def area_one_b_word(n: int) -> str:
    validate_order(n)
    return "NE" * (n - 1) + "NN"


def extreme_word(n: int, family: str) -> str:
    validate_order(n, 2 if family == "H" else 1)
    require(family in ("Z", "F", "H"), family)
    if family == "Z":
        return "NE" * n
    if family == "F":
        return "N" * (2 * n)
    return "N" * (2 * n - 1) + "E"


def path_record(word: str) -> dict:
    """Read the established coordinates; do not read any saved target."""
    record = fold.local_fold_coordinates(word)
    n = len(word) // 2
    mu = tuple(record["mu"])
    gamma = tuple(record["gamma"])
    require(strict.root_filter_partition(n, word) == mu, (word, mu))
    require(strict.path_from_partition(n, mu) == word, (word, mu))
    require(record["area"] == n * n - sum(mu), (word, record["area"], mu))
    require(fold.double_strict_partition(mu) == gamma, (word, mu, gamma))
    side = ordinary_durfee_side(gamma)
    require(side == len(mu), (word, gamma, mu, side))
    east = word.count("E")
    require(side == east, (word, side, east))
    return {
        "word": word,
        "area": record["area"],
        "east_count": east,
        "mu": list(mu),
        "gamma": list(gamma),
        "durfee_side": side,
        "durfee_statistic": side * side,
    }


def expected_family(n: int, family: str, parameter: int | None = None) -> dict:
    """Closed forms for the endpoint and one-deletion families."""
    validate_order(n)
    delta = list(staircase(n))
    if family == "P":
        require(parameter is not None, (n, family))
        word = one_part_word(n, parameter)
        expected = {"mu": [parameter], "area": n * n - parameter,
                    "east_count": 1, "durfee_side": 1, "durfee_statistic": 1}
    elif family == "A":
        validate_order(n, 2)
        require(parameter is not None and 0 <= parameter <= n - 2, (n, parameter))
        word = area_one_a_word(n, parameter)
        delta[parameter] -= 1
        expected = {"mu": delta, "area": 1, "east_count": n,
                    "durfee_side": n, "durfee_statistic": n * n}
    elif family == "B":
        require(parameter is None, (n, family, parameter))
        word = area_one_b_word(n)
        delta.pop()
        expected = {"mu": delta, "area": 1, "east_count": n - 1,
                    "durfee_side": n - 1, "durfee_statistic": (n - 1) ** 2}
    elif family in ("Z", "F", "H"):
        require(parameter is None, (n, family, parameter))
        word = extreme_word(n, family)
        if family == "Z":
            expected = {"mu": delta, "area": 0, "east_count": n,
                        "durfee_side": n, "durfee_statistic": n * n}
        elif family == "F":
            expected = {"mu": [], "area": n * n, "east_count": 0,
                        "durfee_side": 0, "durfee_statistic": 0}
        else:
            validate_order(n, 2)
            expected = {"mu": [1], "area": n * n - 1, "east_count": 1,
                        "durfee_side": 1, "durfee_statistic": 1}
    else:
        raise VerificationError((n, family, parameter))
    return {"order": n, "family": family, "parameter": parameter,
            "word": word, **expected}


def family_replay(n: int, family: str, parameter: int | None = None) -> dict:
    expected = expected_family(n, family, parameter)
    actual = path_record(expected["word"])
    for key, value in expected.items():
        if key not in ("order", "family", "parameter"):
            require(actual[key] == value, (n, family, parameter, key, actual[key], value))
    return {**expected, "closed_form_matches": True}


def representative_family_replays(n: int) -> list[dict]:
    rows = [family_replay(n, "Z"), family_replay(n, "F"), family_replay(n, "B")]
    if n >= 2:
        rows.append(family_replay(n, "H"))
    for k in sorted({1, n, 2 * n - 1}):
        rows.append(family_replay(n, "P", k))
    if n >= 2:
        for j in sorted({0, n - 2}):
            rows.append(family_replay(n, "A", j))
    return rows


def verify_order(n: int) -> dict:
    """Finite verification only; the exclusion theorem itself is arbitrary-order."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    words = sorted(research.enumerate_paths(n))
    records = [path_record(word) for word in words]
    require(len(words) == math.comb(2 * n, n), n)
    east_histogram = Counter(row["east_count"] for row in records)
    require(east_histogram == Counter({e: ballot_count(n, e) for e in range(n + 1)}),
            (n, east_histogram))
    require(all(row["durfee_side"] == len(row["mu"]) == row["east_count"]
                for row in records), n)
    one_part_words = sorted(one_part_word(n, k) for k in range(1, 2 * n))
    durfee_one_words = sorted(row["word"] for row in records
                              if row["durfee_statistic"] == 1)
    require(durfee_one_words == one_part_words, (n, durfee_one_words, one_part_words))
    area_one_expected = [area_one_b_word(n)]
    if n >= 2:
        area_one_expected += [area_one_a_word(n, j) for j in range(n - 1)]
    area_one_words = sorted(row["word"] for row in records if row["area"] == 1)
    require(area_one_words == sorted(area_one_expected), (n, area_one_words))
    area_one_durfee = Counter(row["durfee_statistic"] for row in records if row["area"] == 1)
    expected_area_one = Counter({(n - 1) ** 2: 1})
    if n >= 2:
        expected_area_one[n * n] = n - 1
    require(area_one_durfee == expected_area_one, (n, area_one_durfee, expected_area_one))
    full_area = [row for row in records if row["area"] == n * n]
    require(len(full_area) == 1 and full_area[0]["word"] == extreme_word(n, "F"), n)
    require(full_area[0]["durfee_statistic"] == 0, (n, full_area))
    reflected_count = sum(row["area"] == n * n and row["durfee_statistic"] == 1
                          for row in records)
    require(reflected_count == 0, (n, reflected_count))
    return {
        "order": n,
        "paths_checked": len(words),
        "east_histogram": {str(e): east_histogram[e] for e in range(n + 1)},
        "ballot_formula_matches": True,
        "durfee_side_equals_east_count_for_every_path": True,
        "durfee_one_count": len(durfee_one_words),
        "durfee_one_words": durfee_one_words,
        "area_one_count": len(area_one_words),
        "area_one_words": area_one_words,
        "area_one_durfee_histogram": {str(key): area_one_durfee[key]
                                      for key in sorted(area_one_durfee)},
        "area_one_durfee_n_squared_count": area_one_durfee[n * n],
        "full_area_durfee_one_count": reflected_count,
        "one_fiber_mismatch": 2 * n - 1 != n,
        "joint_symmetry_obstruction": n >= 2 and n - 1 > 0 and reflected_count == 0,
        "saved_target_compared": False,
    }


def metadata() -> dict:
    return {
        "round": 187,
        "section": 193,
        "date": "2026-12-07",
        "title": "Durfee square one-fiber and joint-symmetry obstruction",
        "scope": (
            "The fixed target-independent statistic d(D)=len(mu(D))^2, equivalently the Durfee-square "
            "area of double(mu(D)), is decided for every order. No exponent or endpoint patch is scanned."
        ),
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "weighted_or_endpoint_patched_variants_scanned": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "durfee_identity": (
            "For strict mu and gamma=double(mu), every shifted row r<len(mu) contains its diagonal cell, "
            "so gamma_r>=r+1. At r=len(mu) there is no new shifted row, so gamma_r<=r. Hence the Durfee "
            "side of gamma is exactly len(mu), and d=len(mu)^2 is its Durfee-square area."
        ),
        "east_count_identity": (
            "Let e=#E(D), r=2n-e=#N(D), and x_j be the number of E steps before the N step at height j. "
            "In the root-filter complement, an N-row cell (i,j) occurs only for i<x_j. Terminal rows j>=r "
            "occur exactly when i+j<=2n-1. Thus shifted row i is nonempty for every 0<=i<e because terminal "
            "rows exist, and is empty for every i>=e because neither terminal nor N-row cells can occur. "
            "Therefore len(mu)=e for every n and every path."
        ),
        "complete_durfee_marginal": (
            "sum_{D in E_n} t^{d(D)} = sum_{e=0}^n (C(2n,e)-C(2n,e-1)) t^{e^2} = "
            "sum_{e=0}^n ((2n-2e+1)/(2n-e+1)) C(2n,e) t^{e^2}; the e-fiber count is the ballot formula."
        ),
        "one_part_fiber": (
            "The strict one-part partitions inside delta_n are exactly (k), 1<=k<=2n-1, with paths "
            "P_{n,k}=N^(2n-k) E N^(k-1), area n^2-k, and d=1. Hence #{D:d(D)=1}=2n-1."
        ),
        "area_one_classification": (
            "Area one means |mu|=n^2-1, hence mu is delta_n with one legal shifted corner deleted. For "
            "0<=j<=n-2, shorten row j by one; this gives A_{n,j}=(NE)^j NN EE (NE)^(n-j-2), with n rows "
            "and d=n^2. The last corner gives B_n=(NE)^(n-1)NN, with n-1 rows and d=(n-1)^2. Thus "
            "#{D:area(D)=1}=n, including the degenerate n=1 case."
        ),
        "one_fiber_exclusion": (
            "If d were an area partner, q=1 specialization and joint symmetry would force the t^1 "
            "coefficients of sum t^d and sum t^area to agree. They are 2n-1 and n, unequal for every n>=2."
        ),
        "joint_cell_exclusion": (
            "For n>=2, the area-one fiber contains n-1 paths with (area,d)=(1,n^2). Joint symmetry would "
            "require n-1 paths with (area,d)=(n^2,1). But the unique full-area path F_n=N^(2n) has d=0, "
            "so that cell is empty. This second proof does not use the one-part fiber count."
        ),
        "conclusion": (
            "d(D)=len(mu(D))^2=(#E(D))^2 is not an area partner for any n>=2. At n=1 the two-element "
            "polynomial is symmetric and the obstruction is vacuous; this says nothing about a general partner."
        ),
        "direct_exclusion_for_all_n_at_least": 2,
        "finite_enumeration_used_in_proof": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    families = [row for n in FORMULA_REPLAY_ORDERS for row in representative_family_replays(n)]
    require(sum(row["paths_checked"] for row in finite) == 1274, finite)
    require(all(row["one_fiber_mismatch"] for row in finite if row["order"] >= 2), finite)
    require(all(row["joint_symmetry_obstruction"] for row in finite if row["order"] >= 2), finite)
    second_order = [path_record(word) for word in sorted(research.enumerate_paths(2))]
    require([(row["word"], row["area"], row["durfee_statistic"]) for row in second_order] == [
        ("NENE", 0, 4), ("NENN", 1, 1), ("NNEE", 1, 4),
        ("NNEN", 2, 1), ("NNNE", 3, 1), ("NNNN", 4, 0),
    ], second_order)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_verification": finite,
        "closed_form_family_replays": families,
        "second_order_table": second_order,
        "summary": {
            "durfee_statistic_excluded_for_all_n_at_least": 2,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "paths_checked_per_order_sum": 1274,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_family_records": len(families),
            "east_count_identity_proved": True,
            "complete_ballot_marginal_proved": True,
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
                "The Durfee identity, E-count identity, deletion-corner classification, and both exclusions "
                "are proved in general. Finite enumeration is not part of any arbitrary-order implication."
            ),
            "scope": (
                "Only the fixed Durfee-square statistic is excluded. No claim covers other powers, weighted "
                "variants, endpoint patches, or every statistic derived from mu; none of those was scanned."
            ),
            "direction_screening": (
                "Earlier direction screening inspected low-order target structure to reject unrelated rational "
                "shortcuts. It did not select the Durfee construction, its exponent, its proof, or its witnesses; "
                "the main construction, formal replay, and independent verifier read no saved target."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, saved-target decomposition, or global "
                "q,t-symmetry mechanism is constructed. The original problem remains unsolved."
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
        "status": "ok", "round": 187, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
