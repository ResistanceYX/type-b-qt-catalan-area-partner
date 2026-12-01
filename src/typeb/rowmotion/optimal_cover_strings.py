#!/usr/bin/env python3
"""Round 51: string-parameter obstruction for the optimal induced cover.

The Round-50 cover is first converted to closed endpoint formulas without
reading any target polynomial.  A general parity argument then proves that the
whole cover cannot be a target SL2-string family for any n>=5.  Gaussian length
multiplicities are necessary residual checks only, not full q,t compatibility.

A separate post-construction audit can compare the already fixed (m,L) pairs
with the saved targets.  That audit is deliberately excluded from the
construction and from the target-free witness produced by ``build_analysis``.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import induced_path_cover as ipc


class VerificationError(ValueError):
    """An endpoint formula, parity classification, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 5, n)


def cover_labels(n: int) -> list[str]:
    validate_order(n)
    return (["H", "A*C3"] + [f"C{t}" for t in range(4, 2 * n - 3)]
            + ["P-", "Q-"])


def closed_parameters(n: int, label: str) -> dict[str, int | str]:
    """Closed (bottom area, top area, vertex count) for one cover path."""
    validate_order(n)
    if label == "H":
        m, top, length = 0, n * n, n * n + 1
    elif label == "A*C3":
        m, top, length = 1, 3 * n - 4, 3 * n - 4
    elif label == "P-":
        m, top, length = n * n - n - 3, n * n - 5, n - 1
    elif label == "Q-":
        m, top, length = n * n - n - 1, n * n - 3, n - 1
    else:
        require(label.startswith("C") and label[1:].isdigit(), (n, label))
        t = int(label[1:])
        require(4 <= t <= 2 * n - 4, (n, label))
        if t <= n - 1:
            h = (t - 1) * (t - 1) // 4
            m = (t - 1) * n - h
            top = t * (n - 1) - h
            length = n - t + 1
        else:
            length = n
            if t % 2 == 0:
                u = t // 2
                m = (u - 1) * (2 * n - u) + 1
            else:
                u = (t - 1) // 2
                m = (2 * u - 1) * n - u * u + 1
            top = m + n - 1
    require(length >= 1 and 0 <= m <= top <= n * n, (n, label, m, top, length))
    require(top == m + length - 1, (n, label, m, top, length))
    return {
        "label": label,
        "m": m,
        "top_area": top,
        "L": length,
        "two_kappa": n * n + 1 - length,
        "two_r_req": n * n - m - top,
    }


def closed_cover_parameters(n: int) -> list[dict[str, int | str]]:
    return [closed_parameters(n, label) for label in cover_labels(n)]


def actual_cover_parameters(n: int) -> list[dict[str, int | str]]:
    """Read only the fixed Round-50 paths, never any target coefficients."""
    validate_order(n)
    labels = cover_labels(n)
    cover = ipc.optimal_path_cover(n)
    require(len(labels) == len(cover) == 2 * n - 3, (n, len(labels), len(cover)))
    records = []
    for label, path in zip(labels, cover):
        require(path, (n, label))
        areas = [research.area(word) for word in path]
        require(areas == list(range(areas[0], areas[0] + len(path))), (n, label, "areas"))
        records.append({
            "label": label,
            "m": areas[0],
            "top_area": areas[-1],
            "L": len(path),
            "two_kappa": n * n + 1 - len(path),
            "two_r_req": n * n - areas[0] - areas[-1],
        })
    return records


def verify_order(n: int) -> dict:
    """Check endpoint formulas and all diagonal necessary conditions at one n."""
    validate_order(n)
    records = closed_cover_parameters(n)
    require(records == actual_cover_parameters(n), (n, "closed endpoint formulas"))

    coefficients = research.central_gaussian_coefficients(n)
    require(len(coefficients) == n * n + 1, (n, "Gaussian degree"))
    expected_integral_labels = (["H"]
                                + [f"C{2 * u}" for u in range(2, (n - 1) // 2 + 1)]
                                + ["P-", "Q-"])
    demand = collections.Counter()
    owners: dict[int, list[str]] = collections.defaultdict(list)
    enriched = []
    parity_failures = []
    range_failures = []
    for record in records:
        row = dict(record)
        two_kappa = int(row["two_kappa"])
        two_r = int(row["two_r_req"])
        require(two_kappa % 2 == two_r % 2, (n, row["label"], "inconsistent parity"))
        if two_kappa % 2:
            row.update({"integrality": "parity_obstruction", "kappa": None,
                        "r_req": None, "length_multiplicity": 0})
            parity_failures.append(str(row["label"]))
        else:
            kappa = two_kappa // 2
            row.update({"integrality": "integral", "kappa": kappa,
                        "r_req": kappa - int(row["m"])})
            if not 0 <= kappa <= n * n // 2:
                row["integrality"] = "rank_range_obstruction"
                row["length_multiplicity"] = 0
                range_failures.append(str(row["label"]))
            else:
                previous = coefficients[kappa - 1] if kappa else 0
                multiplicity = coefficients[kappa] - previous
                require(multiplicity >= 0, (n, kappa, "negative Gaussian difference"))
                row["length_multiplicity"] = multiplicity
                demand[kappa] += 1
                owners[kappa].append(str(row["label"]))
        require((two_r % 2 == 0) == (row["integrality"] != "parity_obstruction"),
                (n, row["label"], "r parity"))
        enriched.append(row)

    integral_labels = [str(row["label"]) for row in enriched
                       if row["integrality"] == "integral"]
    require(integral_labels == expected_integral_labels,
            (n, integral_labels, expected_integral_labels))
    require(not range_failures, (n, range_failures))
    require(len(parity_failures) == 2 * n - 5 - (n - 1) // 2,
            (n, parity_failures))
    require(len(integral_labels) == (n - 1) // 2 + 2, (n, integral_labels))

    # Among integral candidates, only P^- and Q^- share a Gaussian start rank.
    require(owners[0] == ["H"] and demand[0] == 1, (n, owners[0]))
    require(demand[0] == coefficients[0] == 1, (n, "longest string"))
    base = (n * n - n) // 2
    for u in range(1, (n - 1) // 2 + 1):
        kappa = base + u
        expected_owners = ["P-", "Q-"] if u == 1 else [f"C{2 * u}"]
        require(owners[kappa] == expected_owners, (n, u, owners[kappa]))
        require(demand[kappa] == len(expected_owners), (n, u, demand[kappa]))
    require(set(demand) == {0} | {base + u for u in range(1, (n - 1) // 2 + 1)},
            (n, "unexpected Gaussian start ranks"))

    multiplicity_rows = []
    excess_rows = []
    zero_multiplicity_labels = []
    for kappa in sorted(demand):
        previous = coefficients[kappa - 1] if kappa else 0
        capacity = coefficients[kappa] - previous
        row = {
            "kappa": kappa,
            "length": n * n + 1 - 2 * kappa,
            "labels": owners[kappa],
            "demand": demand[kappa],
            "g_previous": previous,
            "g": coefficients[kappa],
            "capacity": capacity,
        }
        multiplicity_rows.append(row)
        if capacity == 0:
            zero_multiplicity_labels.extend(owners[kappa])
        if demand[kappa] > capacity:
            excess_rows.append({"kappa": kappa, "labels": owners[kappa],
                                "excess": demand[kappa] - capacity})

    return {
        "n": n,
        "cover_paths": len(records),
        "integral_candidate_paths": len(integral_labels),
        "parity_obstruction_paths": len(parity_failures),
        "integral_candidate_labels": integral_labels,
        "parity_obstruction_labels": parity_failures,
        "whole_cover_string_compatible": False,
        "residual_diagonal_compatible": not excess_rows,
        "zero_length_multiplicity_labels": zero_multiplicity_labels,
        "residual_length_excess": excess_rows,
        "endpoint_records": enriched,
        "multiplicity_records": multiplicity_rows,
        "endpoint_records_sha256": canonical_digest(enriched),
        "finite_checks_are_not_general_proof": True,
    }


def verify_formula_range(min_n: int, max_n: int) -> dict:
    require(type(min_n) is int and type(max_n) is int and 5 <= min_n <= max_n <= 60,
            (min_n, max_n))
    rows = [verify_order(n) for n in range(min_n, max_n + 1)]
    return {
        "orders_checked": [min_n, max_n],
        "orders_count": len(rows),
        "cover_paths_checked": sum(row["cover_paths"] for row in rows),
        "parity_obstruction_paths": sum(row["parity_obstruction_paths"] for row in rows),
        "integral_candidate_paths": sum(row["integral_candidate_paths"] for row in rows),
        "all_whole_covers_string_incompatible": all(not row["whole_cover_string_compatible"]
                                                   for row in rows),
        "residual_diagonal_obstruction_orders": [row["n"] for row in rows
                                                 if not row["residual_diagonal_compatible"]],
        "finite_checks_are_not_general_proof": True,
    }


def build_analysis(case_max_n: int = 10, formula_max_n: int = 40) -> dict:
    require(type(case_max_n) is int and 5 <= case_max_n <= 14, case_max_n)
    require(type(formula_max_n) is int and case_max_n < formula_max_n <= 60,
            (case_max_n, formula_max_n))
    return {
        "metadata": {
            "witness_kind": "optimal-cover-string-obstruction-round51-v1",
            "round": 51,
            "date": "2026-11-30",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "old_official_family_modified": False,
            "general_proof": "文档/定理/最优覆盖的弦参数障碍.md",
            "arbitrary_order_parity_obstruction": True,
            "optimal_cover_string_compatible_for_n_at_least_5": False,
            "r_req_is_only_a_model_forced_parameter": True,
            "negative_r_req_alone_used_as_obstruction": False,
            "gaussian_length_capacity_implies_full_target_compatibility": False,
            "postconstruction_saved_target_audit_in_this_witness": False,
            "new_official_chains_added": 0,
            "official_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "generation": {"case_max_n": case_max_n, "formula_max_n": formula_max_n},
        "case_regression": [verify_order(n) for n in range(5, case_max_n + 1)],
        "closed_formula_regression": verify_formula_range(case_max_n + 1, formula_max_n),
    }


def audit_saved_targets(path: str | Path, max_n: int = 9) -> list[dict]:
    """Post-construction audit only; never called by ``build_analysis``."""
    require(type(max_n) is int and 5 <= max_n <= 9, max_n)
    targets = research.load_targets(path)
    results = []
    for n in range(5, max_n + 1):
        target_strings = collections.Counter(research.sl2_decompose(targets[n]))
        records = closed_cover_parameters(n)
        matches = []
        required = collections.Counter()
        for record in records:
            pair = (int(record["m"]), int(record["L"]))
            required[pair] += 1
            if target_strings[pair]:
                matches.append({"label": record["label"], "m": pair[0], "L": pair[1],
                                "target_multiplicity": target_strings[pair]})
        results.append({
            "n": n,
            "target_status": "committed_direct_record" if n <= 6 else "conditional_completion",
            "matches": matches,
            "non_H_matching_paths": sum(item["label"] != "H" for item in matches),
            "whole_cover_pair_multiset_subset": not bool(required - target_strings),
            "construction_predates_target_read": True,
            "finite_audit_is_not_arbitrary_order_proof": True,
        })
    return results


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("case_max_n"), generation.get("formula_max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["closed_formula_regression"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case-max-n", type=int, default=10)
    parser.add_argument("--formula-max-n", type=int, default=40)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.case_max_n, args.formula_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output),
                          "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
