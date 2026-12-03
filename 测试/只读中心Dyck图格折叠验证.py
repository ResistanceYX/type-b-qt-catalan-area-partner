#!/usr/bin/env python3
"""Standard-library independent verifier for round 100.

No project module or saved target polynomial is imported or read.  The global
strict partition is rebuilt from root-filter cells, independently of the formal
module.  Every path checks |P(a)|=|Q(gamma)|, gamma=double(mu), nu=mu and all
four local coordinates; the complete saved JSON is then compared field by field.
"""

import collections
import hashlib
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/central-dyck-cell-fold.json"
LABELS = ("s_plus", "s_minus", "s_union", "s_intersection")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate_partition(partition, strict=False):
    result = tuple(partition)
    require(all(type(value) is int and value > 0 for value in result), result)
    if strict:
        require(all(result[i] > result[i + 1] for i in range(len(result) - 1)), result)
    else:
        require(all(result[i] >= result[i + 1] for i in range(len(result) - 1)), result)
    return result


def paths(n):
    result = []

    def visit(x, y, prefix):
        if len(prefix) == 2 * n:
            result.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")

    visit(0, 0, "")
    return result


def area(word):
    n = len(word) // 2
    x = y = total = 0
    for step in word:
        if step == "N":
            total += min(y, 2 * n - y) - x
            y += 1
        else:
            x += 1
    return total


def path_cells(word):
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            for i in range(x, capacity):
                cells.add((i, y))
            y += 1
        else:
            x += 1
    return frozenset(cells)


def root_cells(n):
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def global_partition(n, word):
    transformed = frozenset((i, 2 * n - 1 - j)
                            for i, j in root_cells(n) - path_cells(word))
    lengths = []
    a = 0
    while any(left == a for left, _ in transformed):
        row = sorted(right for left, right in transformed if left == a)
        require(row == list(range(a, a + len(row))), (n, word, a, row))
        lengths.append(len(row))
        a += 1
    mu = validate_partition(lengths, strict=True)
    shifted = frozenset((r, c) for r, part in enumerate(mu)
                        for c in range(r, r + part))
    require(shifted == transformed, (n, word, mu))
    require(sum(mu) == n * n - area(word), (n, word, mu))
    return mu


def closure_and_vector(word):
    closure = word + "".join("E" if step == "N" else "N"
                            for step in reversed(word))
    x = y = 0
    vector = []
    for step in closure:
        if step == "N":
            vector.append(y - x)
            y += 1
        else:
            x += 1
    require(x == y == len(word), (word, closure))
    return closure, tuple(vector)


def dyck_partition(vector):
    m = len(vector)
    padded = [0] * m
    for i, value in enumerate(vector):
        require(0 <= value <= i, (i, value))
        padded[m - 1 - i] = i - value
    while padded and padded[-1] == 0:
        padded.pop()
    return validate_partition(padded)


def conjugate(gamma):
    gamma = validate_partition(gamma)
    return tuple(sum(row > c for row in gamma)
                 for c in range(gamma[0] if gamma else 0))


def strict_upper(gamma):
    gamma = validate_partition(gamma)
    require(conjugate(gamma) == gamma, gamma)
    nu = tuple(row - r for r, row in enumerate(gamma) if row > r)
    require(validate_partition(nu, strict=True) == nu, (gamma, nu))
    return nu


def doubled(mu):
    mu = validate_partition(mu, strict=True)
    cells = set()
    for r, part in enumerate(mu):
        for c in range(r, r + part):
            cells.add((r, c))
            if r != c:
                cells.add((c, r))
    height = max(len(mu), mu[0] if mu else 0)
    gamma = validate_partition(sum(rr == r for rr, _ in cells) for r in range(height))
    require(conjugate(gamma) == gamma, (mu, gamma))
    require(strict_upper(gamma) == mu, (mu, gamma))
    return gamma


def transpose(cells):
    return frozenset((c, r) for r, c in cells)


def dinv_cells(gamma):
    gamma = validate_partition(gamma)
    result = set()
    for r, row in enumerate(gamma):
        for c in range(row):
            arm = row - c - 1
            leg = sum(gamma[s] > c for s in range(r + 1, len(gamma)))
            if arm - leg in (0, 1):
                result.add((r, c))
    return frozenset(result)


def orbit_data(cells):
    require(transpose(cells) == cells, cells)
    fixed = sum(r == c for r, c in cells)
    require((len(cells) + fixed) % 2 == 0, cells)
    count = (len(cells) + fixed) // 2
    remaining = set(cells)
    deleted = 0
    while remaining:
        cell = remaining.pop()
        image = (cell[1], cell[0])
        if image != cell:
            remaining.remove(image)
        deleted += 1
    require(deleted == count, (deleted, count))
    return len(cells), fixed, count


def coordinate_values(gamma, include_cells=False):
    q = dinv_cells(gamma)
    tq = transpose(q)
    union_size, union_fixed, union_orbits = orbit_data(q | tq)
    intersection_size, intersection_fixed, intersection_orbits = orbit_data(q & tq)
    record = {
        "q_cell_count": len(q),
        "s_plus": sum(r <= c for r, c in q),
        "s_minus": sum(r >= c for r, c in q),
        "s_union": union_orbits,
        "s_intersection": intersection_orbits,
        "union_cell_count": union_size,
        "union_fixed_cells": union_fixed,
        "intersection_cell_count": intersection_size,
        "intersection_fixed_cells": intersection_fixed,
    }
    if include_cells:
        record["q_cells"] = [list(cell) for cell in sorted(q)]
    return record


def local_record(word, include_cells=False):
    n = len(word) // 2
    closure, vector = closure_and_vector(word)
    pairs = frozenset((i, j) for i in range(len(vector))
                      for j in range(i + 1, len(vector))
                      if vector[i] - vector[j] in (0, 1))
    gamma = dyck_partition(vector)
    mu = global_partition(n, word)
    nu = strict_upper(gamma)
    require(doubled(mu) == gamma, (word, gamma, mu))
    require(nu == mu, (word, nu, mu))
    record = {
        "word": word,
        "area": area(word),
        "central_closure": closure,
        "area_vector": list(vector),
        "gamma": list(gamma),
        "mu": list(mu),
        "nu": list(nu),
        "raw_dinv": len(pairs),
        "gamma_equals_doubled_mu": True,
        "nu_equals_mu": True,
    }
    record.update(coordinate_values(gamma, include_cells))
    require(record["q_cell_count"] == len(pairs), (word, record))
    return record


def principal_word(n, r):
    return "N" * (r + 1) + "".join(
        "E" if index % 2 == 0 else "N" for index in range(2 * n - r - 1))


def band_area(n, r):
    return r * n - r * r // 4


def band_formula(n, r):
    require(0 <= r < 2 * n, (n, r))
    size = 2 * n - r
    return size * size // 4


def band_certificate(n, r):
    word = principal_word(n, r)
    record = local_record(word)
    size = 2 * n - r
    gamma = tuple(range(size - 1, 0, -1))
    require(tuple(record["gamma"]) == gamma, (n, r, record["gamma"]))
    q = dinv_cells(gamma)
    require(len(q) == sum(gamma) and transpose(q) == q, (n, r))
    expected = band_formula(n, r)
    values = tuple(record[label] for label in LABELS)
    require(values == (expected,) * 4, (n, r, values))
    require(record["area"] == band_area(n, r), (n, r))
    require(expected + record["area"] == n * n, (n, r))
    return {
        "n": n,
        "r": r,
        "word": word,
        "area": record["area"],
        "gamma": list(gamma),
        "q_cell_count": len(q),
        "values": list(values),
        "band_formula": expected,
        "area_plus_statistic_equals_n_squared": True,
    }


def endpoint_certificate(n):
    require(n >= 2, n)
    indices = {"Z_n": 0, "F_n": 2 * n - 1, "H_n": 2 * n - 2}
    expected_areas = {"Z_n": 0, "F_n": n * n, "H_n": n * n - 1}
    expected_values = {"Z_n": n * n, "F_n": 0, "H_n": 1}
    rows = {}
    for name, r in indices.items():
        value = band_formula(n, r)
        area_value = band_area(n, r)
        require(area_value == expected_areas[name], (n, name, area_value))
        require(value == expected_values[name], (n, name, value))
        rows[name] = {"band_index": r, "area": area_value, "all_four_values": value}
    return {"n": n, "endpoints": rows, "all_three_necessary_conditions_pass": True}


def second_records():
    return [local_record(word, True) for word in paths(2)]


def second_obstruction(records):
    distributions = {}
    for label in LABELS:
        distributions[label] = collections.Counter(
            (row["area"], row[label]) for row in records)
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
            "joint_distribution": [[area_value, value, coefficient]
                                   for (area_value, value), coefficient
                                   in sorted(distributions[label].items())],
            "term": list(left),
            "term_coefficient": coefficients[0],
            "required_transpose": list(right),
            "transpose_coefficient": coefficients[1],
            "joint_q_t_symmetry_fails": True,
        })
    return result


def update(digest, value):
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def order_row(n):
    all_paths = paths(n)
    digest = hashlib.sha256()
    distribution = collections.Counter()
    for word in all_paths:
        record = local_record(word)
        values = tuple(record[label] for label in LABELS)
        update(digest, {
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
        "paths_checked": len(all_paths),
        "arm_leg_pair_identity_checks": len(all_paths),
        "self_conjugacy_checks": len(all_paths),
        "doubled_global_partition_identity_checks": len(all_paths),
        "strict_upper_identity_checks": len(all_paths),
        "four_coordinate_checks": 4 * len(all_paths),
        "band_formula_checks": len(band_records),
        "rows_sha256": digest.hexdigest(),
        "joint_local_distribution": [[*key, coefficient]
                                     for key, coefficient in sorted(distribution.items())],
        "band_records": band_records,
    }


def build(max_n):
    require(type(max_n) is int and 1 <= max_n <= 7, max_n)
    rows = [order_row(n) for n in range(1, max_n + 1)]
    second = second_records()
    obstruction = second_obstruction(second)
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


def main():
    if not __debug__:
        raise ValueError("optimized Python is not an accepted verification mode")
    require(len(sys.argv) <= 2, "usage: verifier.py [witness.json]")
    witness = Path(sys.argv[1]) if len(sys.argv) > 1 else WITNESS
    raw = witness.read_bytes()
    saved = json.loads(raw)
    rebuilt = build(saved["metadata"]["max_n"])
    require(saved == rebuilt, "independent round 100 reconstruction differs")
    print(json.dumps({
        "status": "ok",
        "round": 100,
        "max_n": saved["metadata"]["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "doubled_global_partition_identity_checks": saved["summary"][
            "doubled_global_partition_identity_checks"],
        "band_formula_checks": saved["summary"]["band_formula_checks"],
        "extended_band_formula_checks": saved["summary"]["extended_band_formula_checks"],
        "second_order_obstructions": saved["summary"]["second_order_obstructions"],
        "endpoint_certificates": saved["summary"]["endpoint_certificates"],
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "standard_library_only": True,
        "project_module_imported": False,
        "target_file_read": False,
        "natural_area_partner_claimed": False,
    }, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
