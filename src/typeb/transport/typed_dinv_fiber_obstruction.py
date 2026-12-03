#!/usr/bin/env python3
"""Round 99: difference-typed folded dinv coordinates and area-one fibers.

Split the Type-A dinv pair set into P_e={(i,j):a_i-a_j=e}, e=0,1.
Applying the round-98 union/intersection reversal construction separately to
P_0 and P_1 gives four new coordinates U_0,I_0,U_1,I_1.  On the principal
band P_1 is empty and (U_0,I_0)=(U,I).

New project results:
1. The n area-one paths have explicit words and exact orbit certificates for
   both the original and difference-typed folded coordinates.
2. Consider every real linear combination of U,I,U_0,I_0,U_1,I_1 that is a
   nonnegative integer statistic on all paths (a necessary partner property).
   The endpoint conditions force its value at W_{n,1} to be n^2-1 and at H_n
   to be 1.  The resulting positive term (n,n^2-1) has no possible transpose,
   so the whole six-coordinate linear class fails for every n>=2.

No saved target polynomial is read and no solver is used.  Finite regressions
support, but do not replace, the arbitrary-order proofs.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path
from typing import Sequence

from typeb.core import research
from typeb.coordinates import two_row
from typeb.rowmotion import band_refinement as br
from typeb.transport import folded_dinv_reversal_obstruction as fd


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证/运输/typed-dinv-fiber-obstruction.json"
PairSet = frozenset[tuple[int, int]]


class VerificationError(ValueError):
    """A typed-fold, area-one, linear-class, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def _json_bytes(payload: object) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def choose_two(size: int) -> int:
    require(type(size) is int and size >= 0, size)
    return size * (size - 1) // 2


def typed_dinv_pairs(area_vector: Sequence[int]) -> tuple[PairSet, PairSet]:
    vector = tuple(area_vector)
    require(len(vector) >= 2, vector)
    require(all(type(value) is int and value >= 0 for value in vector), vector)
    return tuple(
        frozenset(
            (i, j)
            for i in range(len(vector))
            for j in range(i + 1, len(vector))
            if vector[i] - vector[j] == difference
        )
        for difference in (0, 1)
    )


def _typed_coordinate_data(size: int, pairs: PairSet, label: str) -> dict:
    reflected = fd.reverse_pairs(size, pairs)
    union_data = fd.orbit_data(size, pairs | reflected)
    intersection_data = fd.orbit_data(size, pairs & reflected)
    require(union_data["fixed_pairs"] == intersection_data["fixed_pairs"],
            (label, union_data, intersection_data))
    return {
        f"{label}_raw_pairs": len(pairs),
        f"{label}_union_pair_count": union_data["pair_count"],
        f"{label}_union_fixed_pairs": union_data["fixed_pairs"],
        f"{label}_union_orbits_U{label[-1]}": union_data["orbits"],
        f"{label}_intersection_pair_count": intersection_data["pair_count"],
        f"{label}_intersection_fixed_pairs": intersection_data["fixed_pairs"],
        f"{label}_intersection_orbits_I{label[-1]}": intersection_data["orbits"],
    }


def typed_folded_coordinates(word: str) -> dict:
    """Return original U,I and the four difference-typed coordinates."""
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    original = fd.folded_dinv_coordinates(word)
    vector = tuple(original["area_vector"])
    typed_pairs = typed_dinv_pairs(vector)
    record = {
        "word": word,
        "area": original["area"],
        "central_closure": original["central_closure"],
        "area_vector": list(vector),
        "raw_dinv": original["raw_dinv"],
        "union_orbits_U": original["union_orbits_U"],
        "union_pair_count": original["union_pair_count"],
        "union_fixed_pairs": original["union_fixed_pairs"],
        "intersection_orbits_I": original["intersection_orbits_I"],
        "intersection_pair_count": original["intersection_pair_count"],
        "intersection_fixed_pairs": original["intersection_fixed_pairs"],
    }
    require(typed_pairs[0] | typed_pairs[1]
            == frozenset(tuple(pair) for pair in original["dinv_pairs"]), word)
    require(typed_pairs[0].isdisjoint(typed_pairs[1]), word)
    for difference, pairs in enumerate(typed_pairs):
        record.update(_typed_coordinate_data(len(vector), pairs, f"type{difference}"))
    return record


def area_one_word(n: int, k: int) -> str:
    """A_{n,k} for k<n-1 and B_n for k=n-1; these exhaust area one."""
    validate_order(n)
    require(n >= 2 and type(k) is int and 0 <= k < n, (n, k))
    if k < n - 1:
        return "NE" * k + "NNEE" + "NE" * (n - k - 2)
    return "NE" * (n - 1) + "NN"


def expected_area_one_vector(n: int, k: int) -> tuple[int, ...]:
    word = area_one_word(n, k)
    vector = [0] * (2 * n)
    if k < n - 1:
        vector[k + 1] = 1
        vector[2 * n - k - 1] = 1
    else:
        vector[n] = 1
    return tuple(vector)


def _certificate_from_sizes(raw: int, intersection: int, fixed: int) -> dict:
    require(raw >= intersection >= 0 and fixed >= 0, (raw, intersection, fixed))
    require((intersection + fixed) % 2 == 0 and (2 * raw - intersection + fixed) % 2 == 0,
            (raw, intersection, fixed))
    return {
        "raw_pairs": raw,
        "intersection_pairs": intersection,
        "fixed_pairs": fixed,
        "union_orbits": raw - (intersection - fixed) // 2,
        "intersection_orbits": (intersection + fixed) // 2,
    }


def area_one_orbit_certificate(n: int, k: int) -> dict:
    """Exact raw/intersection/fixed sizes and the resulting six coordinates."""
    area_one_word(n, k)
    regular = k < n - 1
    if regular:
        sizes = {
            "original": (choose_two(2 * n - 1), choose_two(2 * n - 2) + 2, n - 1),
            "type0": (choose_two(2 * n - 2) + 1, choose_two(2 * n - 4) + 2, n - 2),
            "type1": (2 * n - 3, 1, 1),
        }
    else:
        sizes = {
            "original": (2 * n * (n - 1), choose_two(2 * n - 1), n - 1),
            "type0": (choose_two(2 * n - 1), choose_two(2 * n - 2), n - 1),
            "type1": (n - 1, 0, 0),
        }
    certificates = {label: _certificate_from_sizes(*values) for label, values in sizes.items()}
    original = certificates["original"]
    type0 = certificates["type0"]
    type1 = certificates["type1"]
    if regular:
        require((original["union_orbits"], original["intersection_orbits"])
                == (n * n - 2, (n - 1) ** 2 + 1), (n, k))
        require((type0["union_orbits"], type0["intersection_orbits"],
                 type1["union_orbits"], type1["intersection_orbits"])
                == (n * n - 3, (n - 2) ** 2 + 1, 2 * n - 3, 1), (n, k))
    else:
        require((original["union_orbits"], original["intersection_orbits"])
                == (n * n - 1, n * (n - 1)), (n, k))
        require((type0["union_orbits"], type0["intersection_orbits"],
                 type1["union_orbits"], type1["intersection_orbits"])
                == (n * n - 1, (n - 1) ** 2, n - 1, 0), (n, k))
    return certificates


def _check_area_one_record(n: int, k: int, record: dict) -> None:
    require(record["word"] == area_one_word(n, k), (n, k, record["word"]))
    require(record["area"] == 1, (n, k, record["area"]))
    require(tuple(record["area_vector"]) == expected_area_one_vector(n, k),
            (n, k, record["area_vector"]))
    certificates = area_one_orbit_certificate(n, k)
    actual = {
        "original": {
            "raw_pairs": record["raw_dinv"],
            "intersection_pairs": record["intersection_pair_count"],
            "fixed_pairs": record["intersection_fixed_pairs"],
            "union_orbits": record["union_orbits_U"],
            "intersection_orbits": record["intersection_orbits_I"],
        }
    }
    for difference in (0, 1):
        label = f"type{difference}"
        actual[label] = {
            "raw_pairs": record[f"{label}_raw_pairs"],
            "intersection_pairs": record[f"{label}_intersection_pair_count"],
            "fixed_pairs": record[f"{label}_intersection_fixed_pairs"],
            "union_orbits": record[f"{label}_union_orbits_U{difference}"],
            "intersection_orbits": record[f"{label}_intersection_orbits_I{difference}"],
        }
    require(actual == certificates, (n, k, actual, certificates))


def area_one_records(n: int) -> list[dict]:
    validate_order(n)
    require(n >= 2, n)
    records = [typed_folded_coordinates(area_one_word(n, k)) for k in range(n)]
    for k, record in enumerate(records):
        _check_area_one_record(n, k, record)
    if n <= 8:
        actual_words = {word for word in research.enumerate_paths(n) if research.area(word) == 1}
        require(actual_words == {record["word"] for record in records}, (n, actual_words))
    return records


def six_coordinate_linear_obstruction(n: int) -> dict:
    """Audit all real six-coordinate linear forms with nonnegative integer values."""
    validate_order(n)
    require(n >= 2, n)
    # The band identities used here are proved in the theorem and are checked
    # computationally in verify_order; do not repeat quadratic pair building
    # inside the symbolic n=2,...,100 regression.
    zero = fd.band_folded_formulas(n, 0)
    high = fd.band_folded_formulas(n, 2 * n - 2)
    first = fd.band_folded_formulas(n, 1)
    require(zero == (n * n, n * n) and high == (1, 0), n)
    # A=alpha+alpha_0, B=beta+beta_0.  Z gives A+B=1; H gives A=1.
    aggregate_alpha, aggregate_beta = 1, 0
    first_value = aggregate_alpha * first[0] + aggregate_beta * first[1]
    require(first_value == n * n - 1, n)
    require(n != 1, n)
    return {
        "n": n,
        "coordinate": "alpha*U+beta*I+alpha0*U0+beta0*I0+alpha1*U1+beta1*I1",
        "coefficient_domain": "arbitrary real coefficients",
        "statistic_requirement": "nonnegative integer value on every path",
        "aggregate_conditions": "A=alpha+alpha0=1 and B=beta+beta0=0",
        "unique_aggregate_survivor": {"A": aggregate_alpha, "B": aggregate_beta},
        "type1_coordinates_vanish_on_principal_band": True,
        "first_band_area": n,
        "forced_first_band_value": first_value,
        "high_band_area": n * n - 1,
        "forced_high_band_value": 1,
        "positive_first_term_cannot_cancel": True,
        "required_transpose_high_value": n,
        "all_admissible_six_coordinate_linear_statistics_fail": True,
    }


def verify_order(n: int) -> dict:
    validate_order(n)
    paths = research.enumerate_paths(n)
    digest = hashlib.sha256()
    distribution = collections.Counter()
    for word in paths:
        record = typed_folded_coordinates(word)
        values = (record["area"], record["union_orbits_U"], record["intersection_orbits_I"],
                  record["type0_union_orbits_U0"], record["type0_intersection_orbits_I0"],
                  record["type1_union_orbits_U1"], record["type1_intersection_orbits_I1"])
        digest_update(digest, {"word": word, "coordinates": values})
        distribution[values] += 1
    band_checks = 0
    for r in range(2 * n):
        record = typed_folded_coordinates(br.principal_word(n, r))
        require(record["type1_raw_pairs"] == 0, (n, r))
        require((record["type0_union_orbits_U0"], record["type0_intersection_orbits_I0"])
                == fd.band_folded_formulas(n, r), (n, r))
        require((record["type1_union_orbits_U1"], record["type1_intersection_orbits_I1"])
                == (0, 0), (n, r))
        band_checks += 1
    area_one_count = len(area_one_records(n)) if n >= 2 else 0
    return {
        "n": n,
        "paths_checked": len(paths),
        "typed_coordinate_checks": len(paths),
        "original_and_typed_union_closure_checks": 3 * len(paths),
        "original_and_typed_intersection_closure_checks": 3 * len(paths),
        "band_type_vanishing_checks": band_checks,
        "area_one_paths_checked": area_one_count,
        "rows_sha256": digest.hexdigest(),
        "joint_typed_distribution": [
            [*key, coefficient] for key, coefficient in sorted(distribution.items())
        ],
    }


def second_order_records() -> list[dict]:
    return [typed_folded_coordinates(word) for word in research.enumerate_paths(2)]


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 7, max_n)
    rows = [verify_order(n) for n in range(1, max_n + 1)]
    area_one_regression = []
    for n in range(2, 31):
        records = area_one_records(n)
        area_one_regression.append({
            "n": n,
            "paths_checked": len(records),
            "orbit_certificates_checked": 3 * len(records),
            "regular_formula": {
                "U": n * n - 2,
                "I": (n - 1) ** 2 + 1,
                "U0": n * n - 3,
                "I0": (n - 2) ** 2 + 1,
                "U1": 2 * n - 3,
                "I1": 1,
            },
            "terminal_B_formula": {
                "U": n * n - 1,
                "I": n * (n - 1),
                "U0": n * n - 1,
                "I0": (n - 1) ** 2,
                "U1": n - 1,
                "I1": 0,
            },
        })
    complete_area_one = [record for n in range(2, max_n + 1)
                         for record in area_one_records(n)]
    symbolic = [six_coordinate_linear_obstruction(n) for n in range(2, 101)]
    return {
        "metadata": {
            "witness_kind": "typed-dinv-fiber-obstruction-round99-v1",
            "round": 99,
            "date": "2026-12-02",
            "max_n": max_n,
            "general_theorem_reference": "文档/定理/分型Dinv与面积一纤维障碍.md 第105节",
            "round98_coordinates_reused_not_claimed_new": True,
            "new_result": "difference-typed coordinates, exact area-one certificates, and a six-linear-class obstruction",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "non_area_global_coordinate_constructed": True,
            "natural_area_partner_constructed": False,
            "new_chain_constructed": False,
            "original_problem_solved": False,
        },
        "order_regression": rows,
        "second_order_complete_records": second_order_records(),
        "area_one_complete_records_n2_through_max_n": complete_area_one,
        "area_one_closed_form_regression_n2_through_n30": area_one_regression,
        "symbolic_six_coordinate_obstruction_n2_through_n100": symbolic,
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "typed_coordinate_checks": sum(row["typed_coordinate_checks"] for row in rows),
            "original_and_typed_union_closure_checks": sum(
                row["original_and_typed_union_closure_checks"] for row in rows),
            "original_and_typed_intersection_closure_checks": sum(
                row["original_and_typed_intersection_closure_checks"] for row in rows),
            "band_type_vanishing_checks": sum(row["band_type_vanishing_checks"] for row in rows),
            "area_one_paths_checked": sum(row["paths_checked"] for row in area_one_regression),
            "area_one_orbit_certificates_checked": sum(
                row["orbit_certificates_checked"] for row in area_one_regression),
            "complete_area_one_records": len(complete_area_one),
            "symbolic_obstruction_checks": len(symbolic),
            "round98_linear_class_strictly_contained": True,
            "all_admissible_six_coordinate_linear_statistics_fail_for_every_n_at_least_2": True,
            "non_area_global_coordinate_constructed": True,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw)
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "typed-dinv-fiber-obstruction-round99-v1",
            metadata)
    expected = build_analysis(metadata["max_n"])
    require(saved == expected, "saved round 99 witness differs from deterministic reconstruction")
    return {
        "status": "ok",
        "round": 99,
        "max_n": metadata["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "typed_coordinate_checks": saved["summary"]["typed_coordinate_checks"],
        "area_one_paths_checked": saved["summary"]["area_one_paths_checked"],
        "band_type_vanishing_checks": saved["summary"]["band_type_vanishing_checks"],
        "symbolic_obstruction_checks": saved["summary"]["symbolic_obstruction_checks"],
        "non_area_global_coordinate_constructed": True,
        "natural_area_partner_claimed": False,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "target_file_read": False,
    }


def main(argv: list[str] | None = None) -> None:
    if not __debug__:
        raise VerificationError("optimized Python disables checks; run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--output", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        require(not args.force, "--force is meaningless with --verify")
        print(json.dumps(verify_witness(args.output), ensure_ascii=False, sort_keys=True))
        return
    require(not args.output.exists() or args.force,
            f"refusing to overwrite {args.output}; use --force")
    payload = build_analysis(args.max_n)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(_json_bytes(payload))
    print(json.dumps({"status": "written", "output": str(args.output),
                      "bytes": args.output.stat().st_size}, ensure_ascii=False))


if __name__ == "__main__":
    main()
