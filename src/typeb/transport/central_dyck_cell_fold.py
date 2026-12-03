#!/usr/bin/env python3
"""Round 100: central Dyck cells equal the doubled global strict diagram.

For a Type-B path D, let a be the Type-A area vector of its central closure
and put gamma_{2n-1-i}=i-a_i.  The original dinv pairs are counted by Dyck
cells with arm-leg in {0,1}.  The initially suspected distinction between the
upper strict diagram nu of gamma and the round-59 global strict partition mu
is false: the correct theorem is nu=mu and gamma=double(mu).  Indeed, the
root-coordinate map Psi(i,j)=(2n-1-j,i) turns central reflection into cell
transpose, so theorem 46.1 gives exactly this doubled diagram.

Four target-independent local coordinates count upper cells, lower cells,
transpose-union orbits and transpose-intersection orbits in the dinv cell set.
All pass the three endpoint values and satisfy s=n^2-area on the principal
band.  Complete order-two records nevertheless refute joint q,t symmetry for
every one of the four.  No saved target is read and no solver is used.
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
from typeb.rowmotion import global_strict_partition as gsp
from typeb.transport import folded_dinv_reversal_obstruction as fd


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证/运输/central-dyck-cell-fold.json"
Partition = tuple[int, ...]
Cell = tuple[int, int]
CellSet = frozenset[Cell]
LABELS = ("s_plus", "s_minus", "s_union", "s_intersection")


class VerificationError(ValueError):
    """A Dyck-cell, doubled-diagram, band, or witness check failed."""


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


def validate_band_index(n: int, r: int) -> None:
    validate_order(n)
    require(type(r) is int and 0 <= r < 2 * n, (n, r))


def validate_partition(partition: Sequence[int], *, strict: bool = False) -> Partition:
    result = tuple(partition)
    require(all(type(value) is int and value > 0 for value in result), result)
    if strict:
        require(all(result[i] > result[i + 1] for i in range(len(result) - 1)), result)
    else:
        require(all(result[i] >= result[i + 1] for i in range(len(result) - 1)), result)
    return result


def conjugate_partition(gamma: Sequence[int]) -> Partition:
    gamma = validate_partition(gamma)
    width = gamma[0] if gamma else 0
    return tuple(sum(row > column for row in gamma) for column in range(width))


def strict_upper_partition(gamma: Sequence[int]) -> Partition:
    """Read positive gamma_r-r from a self-conjugate ordinary diagram."""
    gamma = validate_partition(gamma)
    require(conjugate_partition(gamma) == gamma, gamma)
    nu = tuple(row - r for r, row in enumerate(gamma) if row > r)
    require(validate_partition(nu, strict=True) == nu, (gamma, nu))
    return nu


def double_strict_partition(mu: Sequence[int]) -> Partition:
    """Double a shifted strict diagram by transposing its off-diagonal cells."""
    mu = validate_partition(mu, strict=True)
    cells: set[Cell] = set()
    for r, part in enumerate(mu):
        for c in range(r, r + part):
            cells.add((r, c))
            if r != c:
                cells.add((c, r))
    height = max(len(mu), mu[0] if mu else 0)
    gamma = tuple(sum(rr == r for rr, _ in cells) for r in range(height))
    gamma = validate_partition(gamma)
    require(conjugate_partition(gamma) == gamma, (mu, gamma))
    require(strict_upper_partition(gamma) == mu, (mu, gamma))
    return gamma


def dyck_partition(area_vector: Sequence[int]) -> Partition:
    """Convert a Type-A area vector to its zero-padded, then trimmed, Dyck diagram."""
    vector = tuple(area_vector)
    m = len(vector)
    require(m >= 2 and m % 2 == 0, vector)
    require(all(type(value) is int and 0 <= value <= i
                for i, value in enumerate(vector)), vector)
    padded = [0] * m
    for i, value in enumerate(vector):
        padded[m - 1 - i] = i - value
    while padded and padded[-1] == 0:
        padded.pop()
    return validate_partition(padded)


def transpose_cells(cells: CellSet) -> CellSet:
    require(isinstance(cells, frozenset), type(cells))
    return frozenset((c, r) for r, c in cells)


def dinv_cells(gamma: Sequence[int]) -> CellSet:
    gamma = validate_partition(gamma)
    cells = set()
    for r, row in enumerate(gamma):
        for c in range(row):
            arm = row - c - 1
            leg = sum(gamma[s] > c for s in range(r + 1, len(gamma)))
            if arm - leg in (0, 1):
                cells.add((r, c))
    return frozenset(cells)


def cell_orbit_data(cells: CellSet) -> dict:
    require(transpose_cells(cells) == cells, "cell set is not transpose-stable")
    fixed = sum(r == c for r, c in cells)
    require((len(cells) + fixed) % 2 == 0, (cells, fixed))
    orbits = (len(cells) + fixed) // 2
    unseen = set(cells)
    deletion_count = 0
    while unseen:
        cell = unseen.pop()
        image = (cell[1], cell[0])
        if image != cell:
            unseen.remove(image)
        deletion_count += 1
    require(deletion_count == orbits, (deletion_count, orbits))
    return {"cell_count": len(cells), "fixed_cells": fixed, "orbits": orbits}


def coordinates_from_gamma(gamma: Sequence[int], *, include_cells: bool = False) -> dict:
    gamma = validate_partition(gamma)
    q = dinv_cells(gamma)
    tq = transpose_cells(q)
    union = q | tq
    intersection = q & tq
    union_data = cell_orbit_data(union)
    intersection_data = cell_orbit_data(intersection)
    record = {
        "q_cell_count": len(q),
        "s_plus": sum(r <= c for r, c in q),
        "s_minus": sum(r >= c for r, c in q),
        "s_union": union_data["orbits"],
        "s_intersection": intersection_data["orbits"],
        "union_cell_count": union_data["cell_count"],
        "union_fixed_cells": union_data["fixed_cells"],
        "intersection_cell_count": intersection_data["cell_count"],
        "intersection_fixed_cells": intersection_data["fixed_cells"],
    }
    if include_cells:
        record["q_cells"] = [list(cell) for cell in sorted(q)]
    return record


def local_fold_coordinates(word: str, *, include_cells: bool = False) -> dict:
    """Return gamma, mu=nu and all four local coordinates for an actual path."""
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    gsp.validate_word(n, word)
    closure = two_row.central_closure(word)
    vector = two_row.area_vector_type_a(closure)
    pairs = fd.dinv_pairs(vector)
    gamma = dyck_partition(vector)
    mu = gsp.root_filter_partition(n, word)
    doubled = double_strict_partition(mu)
    nu = strict_upper_partition(gamma)
    require(conjugate_partition(gamma) == gamma, (word, gamma))
    require(doubled == gamma, (word, gamma, mu, doubled))
    require(nu == mu, (word, mu, nu))
    record = {
        "word": word,
        "area": research.area(word),
        "central_closure": closure,
        "area_vector": list(vector),
        "gamma": list(gamma),
        "mu": list(mu),
        "nu": list(nu),
        "raw_dinv": len(pairs),
        "gamma_equals_doubled_mu": True,
        "nu_equals_mu": True,
    }
    record.update(coordinates_from_gamma(gamma, include_cells=include_cells))
    require(record["q_cell_count"] == len(pairs), (word, pairs, record))
    require(sum(record["mu"]) == n * n - record["area"], (word, record))
    return record


def band_formula(n: int, r: int) -> int:
    validate_band_index(n, r)
    size = 2 * n - r
    return size * size // 4


def band_certificate(n: int, r: int) -> dict:
    validate_band_index(n, r)
    word = br.principal_word(n, r)
    record = local_fold_coordinates(word)
    size = 2 * n - r
    expected_gamma = tuple(range(size - 1, 0, -1))
    require(tuple(record["gamma"]) == expected_gamma, (n, r, record["gamma"]))
    q = dinv_cells(expected_gamma)
    require(len(q) == sum(expected_gamma), (n, r, "not every staircase cell has arm=leg"))
    require(transpose_cells(q) == q, (n, r))
    expected = band_formula(n, r)
    values = tuple(record[label] for label in LABELS)
    require(values == (expected,) * 4, (n, r, values, expected))
    require(record["area"] == br.band_area(n, r), (n, r, record["area"]))
    require(expected + record["area"] == n * n, (n, r))
    return {
        "n": n,
        "r": r,
        "word": word,
        "area": record["area"],
        "gamma": list(expected_gamma),
        "q_cell_count": len(q),
        "values": list(values),
        "band_formula": expected,
        "area_plus_statistic_equals_n_squared": True,
    }


def endpoint_certificate(n: int) -> dict:
    validate_order(n)
    require(n >= 2, n)
    indices = {"Z_n": 0, "F_n": 2 * n - 1, "H_n": 2 * n - 2}
    expected_areas = {"Z_n": 0, "F_n": n * n, "H_n": n * n - 1}
    expected_values = {"Z_n": n * n, "F_n": 0, "H_n": 1}
    rows = {}
    for name, r in indices.items():
        value = band_formula(n, r)
        area = br.band_area(n, r)
        require(area == expected_areas[name] and value == expected_values[name], (n, name))
        rows[name] = {"band_index": r, "area": area, "all_four_values": value}
    return {"n": n, "endpoints": rows, "all_three_necessary_conditions_pass": True}


def second_order_records() -> list[dict]:
    return [local_fold_coordinates(word, include_cells=True)
            for word in research.enumerate_paths(2)]


def second_order_symmetry_obstruction(records: list[dict] | None = None) -> list[dict]:
    """Compare exact positive coefficients at transposed (area,s) positions."""
    records = second_order_records() if records is None else records
    distributions = {}
    for label in LABELS:
        counter = collections.Counter((row["area"], row[label]) for row in records)
        distributions[label] = counter
    specifications = {
        "s_plus": ((1, 2), (2, 1)),
        "s_minus": ((1, 2), (2, 1)),
        "s_union": ((1, 3), (3, 1)),
        "s_intersection": ((3, 1), (1, 3)),
    }
    expected = {
        "s_plus": (1, 0),
        "s_minus": (1, 0),
        "s_union": (2, 1),
        "s_intersection": (1, 0),
    }
    result = []
    for label in LABELS:
        left, right = specifications[label]
        coefficients = (distributions[label][left], distributions[label][right])
        require(coefficients == expected[label], (label, coefficients))
        require(coefficients[0] != coefficients[1], (label, coefficients))
        result.append({
            "coordinate": label,
            "joint_distribution": [[area, value, coefficient]
                                   for (area, value), coefficient in sorted(distributions[label].items())],
            "term": list(left),
            "term_coefficient": coefficients[0],
            "required_transpose": list(right),
            "transpose_coefficient": coefficients[1],
            "joint_q_t_symmetry_fails": True,
        })
    return result


def verify_order(n: int) -> dict:
    validate_order(n)
    paths = research.enumerate_paths(n)
    digest = hashlib.sha256()
    distribution = collections.Counter()
    for word in paths:
        record = local_fold_coordinates(word)
        values = tuple(record[label] for label in LABELS)
        digest_update(digest, {
            "word": word,
            "area": record["area"],
            "gamma": record["gamma"],
            "mu": record["mu"],
            "values": values,
        })
        distribution[(record["area"], *values)] += 1
    band_records = [band_certificate(n, r) for r in range(2 * n)]
    return {
        "n": n,
        "paths_checked": len(paths),
        "arm_leg_pair_identity_checks": len(paths),
        "self_conjugacy_checks": len(paths),
        "doubled_global_partition_identity_checks": len(paths),
        "strict_upper_identity_checks": len(paths),
        "four_coordinate_checks": 4 * len(paths),
        "band_formula_checks": len(band_records),
        "rows_sha256": digest.hexdigest(),
        "joint_local_distribution": [[*key, coefficient]
                                     for key, coefficient in sorted(distribution.items())],
        "band_records": band_records,
    }


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 7, max_n)
    rows = [verify_order(n) for n in range(1, max_n + 1)]
    second = second_order_records()
    obstruction = second_order_symmetry_obstruction(second)
    band_regression = []
    for n in range(2, 31):
        certificates = [band_certificate(n, r) for r in range(2 * n)]
        band_regression.append({
            "n": n,
            "band_positions_checked": len(certificates),
            "all_four_coordinates_agree": True,
            "area_plus_statistic_equals_n_squared": True,
        })
    endpoints = [endpoint_certificate(n) for n in range(2, 101)]
    return {
        "metadata": {
            "witness_kind": "central-dyck-cell-fold-round100-v1",
            "round": 100,
            "date": "2026-12-02",
            "max_n": max_n,
            "general_theorem_reference": "文档/定理/中心闭包Dyck图格折叠障碍.md 第106节",
            "published_type_a_dinv_reproduced_not_claimed_new": True,
            "central_closure_reproduced_not_claimed_new": True,
            "round59_global_partition_reused_not_claimed_new": True,
            "initial_nu_neq_mu_claim_corrected": True,
            "new_result": "gamma=double(mu), nu=mu, four local band formulas, and order-two joint-symmetry obstructions",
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
        "second_order_complete_records": second,
        "second_order_joint_symmetry_obstruction": obstruction,
        "band_closed_form_regression_n2_through_n30": band_regression,
        "endpoint_certificates_n2_through_n100": endpoints,
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "arm_leg_pair_identity_checks": sum(row["arm_leg_pair_identity_checks"] for row in rows),
            "self_conjugacy_checks": sum(row["self_conjugacy_checks"] for row in rows),
            "doubled_global_partition_identity_checks": sum(
                row["doubled_global_partition_identity_checks"] for row in rows),
            "strict_upper_identity_checks": sum(row["strict_upper_identity_checks"] for row in rows),
            "four_coordinate_checks": sum(row["four_coordinate_checks"] for row in rows),
            "band_formula_checks": sum(row["band_formula_checks"] for row in rows),
            "extended_band_formula_checks": sum(row["band_positions_checked"] for row in band_regression),
            "second_order_complete_records": len(second),
            "second_order_obstructions": len(obstruction),
            "endpoint_certificates": len(endpoints),
            "gamma_equals_doubled_mu_for_every_checked_path": True,
            "nu_equals_mu_for_every_checked_path": True,
            "all_four_coordinates_fail_order_two_joint_symmetry": True,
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
    require(metadata.get("witness_kind") == "central-dyck-cell-fold-round100-v1", metadata)
    expected = build_analysis(metadata["max_n"])
    require(saved == expected, "saved round 100 witness differs from deterministic reconstruction")
    return {
        "status": "ok",
        "round": 100,
        "max_n": metadata["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "doubled_global_partition_identity_checks": saved["summary"][
            "doubled_global_partition_identity_checks"],
        "band_formula_checks": saved["summary"]["band_formula_checks"],
        "extended_band_formula_checks": saved["summary"]["extended_band_formula_checks"],
        "second_order_obstructions": saved["summary"]["second_order_obstructions"],
        "endpoint_certificates": saved["summary"]["endpoint_certificates"],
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
