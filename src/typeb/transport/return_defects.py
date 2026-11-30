#!/usr/bin/env python3
"""Joint return gaps and defect-magnitude palindromes for cutting valleys.

Round 35 proves the general statements in 成果.md §40.  The construction uses
only Round 34's target-independent promotion routines and exact combinatorial
formulas.  It reads no target coefficients, invokes no solver, and adds no
official chain.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.transport import promotion_covers as pc


class VerificationError(ValueError):
    """A return-gap identity, defect coefficient, or witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def central(m: int) -> int:
    require(type(m) is int and m >= 0, m)
    return math.comb(2 * m, m)


def catalan(j: int) -> int:
    require(type(j) is int and j >= 0, j)
    return math.comb(2 * j, j) // (j + 1)


def cutting_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return central(n) // 2 - catalan(n - 1)


def expected_finite_by_pair(n: int) -> dict[tuple[int, int], int]:
    """Counts indexed by original k and suffix/cover return gap t."""
    require(type(n) is int and n >= 1, n)
    return {
        (k, t): catalan(k - 1) * catalan(t - 1) * central(n - k - t)
        for k in range(1, n)
        for t in range(1, n - k + 1)
    }


def expected_no_return_by_k(n: int) -> dict[int, int]:
    require(type(n) is int and n >= 1, n)
    return {k: catalan(k - 1) * central(n - k) // 2 for k in range(1, n)}


def expected_finite_by_t(n: int) -> dict[int, int]:
    require(type(n) is int and n >= 1, n)
    return {t: catalan(t - 1) * central(n - t) // 2 for t in range(1, n)}


def defect_polynomial(n: int) -> dict[int, int]:
    """Coefficients of F_n(x), indexed by positive defect magnitude."""
    result = collections.Counter()
    for t, value in expected_finite_by_t(n).items():
        result[2 * t - 1] += value
        result[2 * n - 2 * t] += value
    return dict(sorted(result.items()))


def expected_counts(n: int) -> dict[str, int]:
    require(type(n) is int and n >= 1, n)
    finite_pairs = expected_finite_by_pair(n)
    no_return = expected_no_return_by_k(n)
    by_t = expected_finite_by_t(n)
    poly = defect_polynomial(n)
    total = cutting_count(n)
    finite = sum(finite_pairs.values())
    infinite = sum(no_return.values())
    require(finite == infinite and finite + infinite == total, n)
    for t in range(1, n):
        require(sum(value for (k, u), value in finite_pairs.items() if u == t)
                == by_t[t] == no_return[t], (n, t))
    require(sum(poly.values()) == total, n)
    require(all(poly[e] == poly.get(2 * n - 1 - e, 0) for e in poly), n)
    total_abs = sum(e * value for e, value in poly.items())
    valley_edges = (n - 1) * central(n) // 2
    require(total_abs == valley_edges, n)
    require(2 * total_abs == (2 * n - 1) * total, n)
    require(central(n) == 2 * (2 * n - 1) * catalan(n - 1), n)
    return {
        "cutting_valleys": total,
        "finite_return_cutting_valleys": finite,
        "no_return_cutting_valleys": infinite,
        "total_abs_defect": total_abs,
        "all_valley_edges": valley_edges,
    }


def digest_update(digest: "hashlib._Hash", record: dict) -> None:
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def cutting_record(word: str, promotions: dict[str, dict] | None = None) -> dict | None:
    """Return the unique cutting valley at word's first return, if present."""
    pc.validate_word(word)
    require(len(word) % 2 == 0, word)
    n = len(word) // 2
    k = pc.first_return(word)
    if k is None or k >= n or word[2 * k - 1:2 * k + 1] != "EN":
        return None
    start = 2 * k - 1
    cover = word[:start] + "NE" + word[start + 2:]
    require(cover in pc.local_covers(word), (word, cover))
    record = pc.valley_record(word, cover, promotions)
    require(record["kind"] == "first_return_cutting_valley", record)
    ell = record["cover_first_return_k"]
    suffix = word[2 * k:]
    require(len(suffix) == 2 * (n - k) and suffix.startswith("N"), (word, suffix))
    h = pc.first_return(suffix)
    require((ell is None and h is None) or (h is not None and ell == k + h),
            (word, cover, k, ell, h))
    gap = record["image_area_gap"]
    expected_gap = 1 - 2 * h if h is not None else 2 * k - 2 * n
    require(gap == expected_gap < 0, (word, cover, gap, expected_gap))
    return {
        "word": word,
        "cover": cover,
        "primitive_dyck_prefix": word[:2 * k],
        "nonnegative_suffix": suffix,
        "first_return_k": k,
        "suffix_first_return_h": h,
        "cover_first_return_ell": ell,
        "finite_return_gap_t": h,
        "promoted_area_gap": gap,
        "defect_magnitude": -gap,
    }


def verify_return_defects(max_n: int = 8) -> list[dict]:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    reports = []
    for n in range(1, max_n + 1):
        path_list = pc.paths(n)
        promotions = {word: pc.promotion_record(word) for word in path_list}
        finite_pairs = collections.Counter()
        no_return = collections.Counter()
        by_t = collections.Counter()
        poly = collections.Counter()
        rows = hashlib.sha256()
        for word in path_list:
            record = cutting_record(word, promotions)
            if record is None:
                continue
            k, h = record["first_return_k"], record["suffix_first_return_h"]
            magnitude = record["defect_magnitude"]
            if h is None:
                no_return[k] += 1
                require(magnitude == 2 * (n - k), record)
            else:
                finite_pairs[(k, h)] += 1
                by_t[h] += 1
                require(magnitude == 2 * h - 1, record)
            poly[magnitude] += 1
            digest_update(rows, record)
        expected_pairs = expected_finite_by_pair(n)
        expected_none = expected_no_return_by_k(n)
        expected_t = expected_finite_by_t(n)
        expected_poly = defect_polynomial(n)
        require(dict(finite_pairs) == expected_pairs, (n, finite_pairs, expected_pairs))
        require({k: no_return[k] for k in range(1, n)} == expected_none, n)
        require({t: by_t[t] for t in range(1, n)} == expected_t, n)
        require(dict(sorted(poly.items())) == expected_poly, (n, poly, expected_poly))
        expected = expected_counts(n)
        total_abs = sum(e * value for e, value in poly.items())
        require(total_abs == expected["total_abs_defect"] == expected["all_valley_edges"], n)
        reports.append({
            "n": n,
            "paths_checked": len(path_list),
            "cutting_valleys_checked": sum(poly.values()),
            "finite_return_cutting_valleys": sum(finite_pairs.values()),
            "no_return_cutting_valleys": sum(no_return.values()),
            "finite_by_original_k_and_return_gap_t": {
                f"{k},{t}": finite_pairs[(k, t)] for k, t in sorted(expected_pairs)
            },
            "no_return_by_original_k": {str(k): no_return[k] for k in range(1, n)},
            "finite_by_return_gap_t": {str(t): by_t[t] for t in range(1, n)},
            "defect_magnitude_coefficients": {
                str(e): poly[e] for e in sorted(expected_poly)
            },
            "palindrome_partner_exponent_sum": 2 * n - 1,
            "defect_palindrome_checked": True,
            "total_abs_defect": total_abs,
            "all_valley_edges": expected["all_valley_edges"],
            "total_defect_mass_equals_all_valley_edges": True,
            "mean_abs_defect_identity_checked": True,
            "return_defect_rows_sha256": rows.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
        for key in ("cutting_valleys", "finite_return_cutting_valleys",
                    "no_return_cutting_valleys"):
            field = key + "_checked" if key == "cutting_valleys" else key
            require(reports[-1][field] == expected[key], (n, key))
    if max_n == 8:
        require(sum(row["cutting_valleys_checked"] for row in reports) == 8162, reports)
        require(sum(row["finite_return_cutting_valleys"] for row in reports) == 4081,
                reports)
        require(sum(row["no_return_cutting_valleys"] for row in reports) == 4081,
                reports)
        require(sum(row["total_abs_defect"] for row in reports) == 58283, reports)
    return reports


def representative_examples() -> dict:
    finite = cutting_record("NENE")
    infinite = cutting_record("NENN")
    require(finite is not None and finite["suffix_first_return_h"] == 1
            and finite["promoted_area_gap"] == -1, finite)
    require(infinite is not None and infinite["suffix_first_return_h"] is None
            and infinite["promoted_area_gap"] == -2, infinite)
    return {
        "finite_return": finite,
        "no_return": infinite,
        "defect_polynomials": {
            str(n): {str(e): value for e, value in defect_polynomial(n).items()}
            for n in range(1, 5)
        },
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    for n in range(1, 81):
        expected_counts(n)
    for order in range(41):
        pc.convolution_identity(order)
    return {
        "metadata": {
            "witness_kind": "return-defects-round35-v1",
            "round": 35,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §40",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependency": "promotion_covers.py",
            "closed_formulas_checked_through_order": 80,
            "convolution_identities_checked_through_order": 40,
            "general_results": [
                "For a cutting valley w=AQ, the cover return is k+h when Q has first return h, and is absent exactly when Q has no return.",
                "Finite joint counts are Catalan(k-1) Catalan(t-1) binomial(2n-2k-2t,n-k-t).",
                "The no-return count at fixed k is Catalan(k-1) binomial(2n-2k,n-k)/2.",
                "The defect-magnitude polynomial is palindromic under e -> 2n-1-e.",
                "Total cutting-valley defect mass equals all valley edges, (n-1)binomial(2n,n)/2.",
            ],
            "path_level_defect_involution_constructed": False,
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "return_defect_regression": verify_return_defects(max_n),
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "return_defect_regression", "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "return-defects-round35-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    rows = saved["return_defect_regression"]
    return {
        "n_records": len(rows),
        "paths_checked": sum(row["paths_checked"] for row in rows),
        "cutting_valleys_checked": sum(row["cutting_valleys_checked"] for row in rows),
        "finite_return_cutting_valleys": sum(
            row["finite_return_cutting_valleys"] for row in rows),
        "no_return_cutting_valleys": sum(row["no_return_cutting_valleys"] for row in rows),
        "total_abs_defect": sum(row["total_abs_defect"] for row in rows),
        "target_file_read": False,
        "path_level_defect_involution_constructed": False,
        "new_chains_added_to_official_family": 0,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main() -> None:
    if not __debug__:
        raise SystemExit("optimized mode disables construction checks; refusing to run")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    require(not (args.output and args.verify), "choose --output or --verify")
    if args.verify:
        require(not args.force, "--force is meaningless with --verify")
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    result = build_analysis(args.max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        if args.output.exists() and not args.force:
            raise SystemExit(f"refusing to overwrite {args.output}; pass --force explicitly")
        args.output.write_text(text, encoding="utf-8")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
