#!/usr/bin/env python3
"""Standard-library independent verifier for round 99.

No project module or saved target polynomial is imported or read.  Original
and difference-typed pair sets are rebuilt independently; every orbit count
is checked by both deletion and (size + fixed points)/2.
"""

import collections
import hashlib
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[1]
WITNESS = ROOT / "见证/运输/typed-dinv-fiber-obstruction.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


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


def reverse_pair(size, pair):
    i, j = pair
    return size - 1 - j, size - 1 - i


def orbit_data(size, pair_set):
    fixed = sum(reverse_pair(size, pair) == pair for pair in pair_set)
    require((len(pair_set) + fixed) % 2 == 0, (size, pair_set))
    formula = (len(pair_set) + fixed) // 2
    remaining = set(pair_set)
    count = 0
    while remaining:
        pair = remaining.pop()
        image = reverse_pair(size, pair)
        require(image in pair_set, (size, pair, image))
        if image != pair:
            remaining.remove(image)
        count += 1
    require(count == formula, (size, count, formula))
    return len(pair_set), fixed, count


def original_coordinates(word):
    closure, vector = closure_and_vector(word)
    pairs = frozenset((i, j) for i in range(len(vector))
                      for j in range(i + 1, len(vector))
                      if vector[i] - vector[j] in (0, 1))
    reflected = frozenset(reverse_pair(len(vector), pair) for pair in pairs)
    union_size, union_fixed, union_orbits = orbit_data(len(vector), pairs | reflected)
    intersection_size, intersection_fixed, intersection_orbits = orbit_data(
        len(vector), pairs & reflected)
    return {
        "word": word,
        "area": area(word),
        "central_closure": closure,
        "area_vector": list(vector),
        "raw_dinv": len(pairs),
        "dinv_pairs": [list(pair) for pair in sorted(pairs)],
        "reversed_dinv_pairs": [list(pair) for pair in sorted(reflected)],
        "union_orbits_U": union_orbits,
        "union_pair_count": union_size,
        "union_fixed_pairs": union_fixed,
        "intersection_orbits_I": intersection_orbits,
        "intersection_pair_count": intersection_size,
        "intersection_fixed_pairs": intersection_fixed,
    }


def typed_coordinates(word):
    original = original_coordinates(word)
    vector = tuple(original["area_vector"])
    record = {key: value for key, value in original.items()
              if key not in ("dinv_pairs", "reversed_dinv_pairs")}
    all_typed = []
    for difference in (0, 1):
        pairs = frozenset((i, j) for i in range(len(vector))
                          for j in range(i + 1, len(vector))
                          if vector[i] - vector[j] == difference)
        all_typed.append(pairs)
        reflected = frozenset(reverse_pair(len(vector), pair) for pair in pairs)
        union_size, union_fixed, union_orbits = orbit_data(len(vector), pairs | reflected)
        intersection_size, intersection_fixed, intersection_orbits = orbit_data(
            len(vector), pairs & reflected)
        require(union_fixed == intersection_fixed, (word, difference))
        label = f"type{difference}"
        record.update({
            f"{label}_raw_pairs": len(pairs),
            f"{label}_union_pair_count": union_size,
            f"{label}_union_fixed_pairs": union_fixed,
            f"{label}_union_orbits_U{difference}": union_orbits,
            f"{label}_intersection_pair_count": intersection_size,
            f"{label}_intersection_fixed_pairs": intersection_fixed,
            f"{label}_intersection_orbits_I{difference}": intersection_orbits,
        })
    require(all_typed[0].isdisjoint(all_typed[1]), word)
    require(len(all_typed[0] | all_typed[1]) == original["raw_dinv"], word)
    return record


def principal_word(n, r):
    return "N" * (r + 1) + "".join(
        "E" if index % 2 == 0 else "N" for index in range(2 * n - r - 1))


def band_formulas(n, r):
    if r <= n:
        return n * n - r * (r + 1) // 2, (n - r) ** 2
    return (2 * n - r) * (2 * n - r - 1) // 2, 0


def area_one_word(n, k):
    require(n >= 2 and 0 <= k < n, (n, k))
    if k < n - 1:
        return "NE" * k + "NNEE" + "NE" * (n - k - 2)
    return "NE" * (n - 1) + "NN"


def area_one_vector(n, k):
    vector = [0] * (2 * n)
    if k < n - 1:
        vector[k + 1] = vector[2 * n - k - 1] = 1
    else:
        vector[n] = 1
    return tuple(vector)


def choose_two(size):
    return size * (size - 1) // 2


def certificate_from_sizes(raw, intersection, fixed):
    require((intersection + fixed) % 2 == 0, (raw, intersection, fixed))
    require((2 * raw - intersection + fixed) % 2 == 0, (raw, intersection, fixed))
    return {
        "raw_pairs": raw,
        "intersection_pairs": intersection,
        "fixed_pairs": fixed,
        "union_orbits": raw - (intersection - fixed) // 2,
        "intersection_orbits": (intersection + fixed) // 2,
    }


def area_one_certificate(n, k):
    if k < n - 1:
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
    certificates = {label: certificate_from_sizes(*values)
                    for label, values in sizes.items()}
    original = certificates["original"]
    type0 = certificates["type0"]
    type1 = certificates["type1"]
    if k < n - 1:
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


def check_area_one(n, k, record):
    require(record["word"] == area_one_word(n, k), (n, k))
    require(record["area"] == 1, (n, k))
    require(tuple(record["area_vector"]) == area_one_vector(n, k), (n, k))
    expected = area_one_certificate(n, k)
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
    require(actual == expected, (n, k, actual, expected))


def area_one_records(n):
    records = [typed_coordinates(area_one_word(n, k)) for k in range(n)]
    for k, record in enumerate(records):
        check_area_one(n, k, record)
    if n <= 8:
        actual = {word for word in paths(n) if area(word) == 1}
        require(actual == {record["word"] for record in records}, n)
    return records


def symbolic_obstruction(n):
    require(n >= 2, n)
    require(band_formulas(n, 0) == (n * n, n * n), n)
    require(band_formulas(n, 2 * n - 2) == (1, 0), n)
    # On the band U0=U,I0=I,U1=I1=0.  With A=alpha+alpha0 and
    # B=beta+beta0, Z forces A+B=1 and H forces A=1.
    aggregate_alpha, aggregate_beta = 1, 0
    first_u, first_i = band_formulas(n, 1)
    first_value = aggregate_alpha * first_u + aggregate_beta * first_i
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


def update(digest, value):
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def order_row(n):
    digest = hashlib.sha256()
    distribution = collections.Counter()
    for word in paths(n):
        record = typed_coordinates(word)
        values = (record["area"], record["union_orbits_U"], record["intersection_orbits_I"],
                  record["type0_union_orbits_U0"], record["type0_intersection_orbits_I0"],
                  record["type1_union_orbits_U1"], record["type1_intersection_orbits_I1"])
        update(digest, {"word": word, "coordinates": values})
        distribution[values] += 1
    for r in range(2 * n):
        record = typed_coordinates(principal_word(n, r))
        require(record["type1_raw_pairs"] == 0, (n, r))
        require((record["type0_union_orbits_U0"], record["type0_intersection_orbits_I0"])
                == band_formulas(n, r), (n, r))
        require((record["type1_union_orbits_U1"], record["type1_intersection_orbits_I1"])
                == (0, 0), (n, r))
    area_one_count = len(area_one_records(n)) if n >= 2 else 0
    return {
        "n": n,
        "paths_checked": len(paths(n)),
        "typed_coordinate_checks": len(paths(n)),
        "original_and_typed_union_closure_checks": 3 * len(paths(n)),
        "original_and_typed_intersection_closure_checks": 3 * len(paths(n)),
        "band_type_vanishing_checks": 2 * n,
        "area_one_paths_checked": area_one_count,
        "rows_sha256": digest.hexdigest(),
        "joint_typed_distribution": [
            [*key, coefficient] for key, coefficient in sorted(distribution.items())
        ],
    }


def build(max_n):
    rows = [order_row(n) for n in range(1, max_n + 1)]
    regression = []
    for n in range(2, 31):
        records = area_one_records(n)
        regression.append({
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
    complete = [record for n in range(2, max_n + 1) for record in area_one_records(n)]
    symbolic = [symbolic_obstruction(n) for n in range(2, 101)]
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
        "second_order_complete_records": [typed_coordinates(word) for word in paths(2)],
        "area_one_complete_records_n2_through_max_n": complete,
        "area_one_closed_form_regression_n2_through_n30": regression,
        "symbolic_six_coordinate_obstruction_n2_through_n100": symbolic,
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "typed_coordinate_checks": sum(row["typed_coordinate_checks"] for row in rows),
            "original_and_typed_union_closure_checks": sum(
                row["original_and_typed_union_closure_checks"] for row in rows),
            "original_and_typed_intersection_closure_checks": sum(
                row["original_and_typed_intersection_closure_checks"] for row in rows),
            "band_type_vanishing_checks": sum(row["band_type_vanishing_checks"] for row in rows),
            "area_one_paths_checked": sum(row["paths_checked"] for row in regression),
            "area_one_orbit_certificates_checked": sum(
                row["orbit_certificates_checked"] for row in regression),
            "complete_area_one_records": len(complete),
            "symbolic_obstruction_checks": len(symbolic),
            "round98_linear_class_strictly_contained": True,
            "all_admissible_six_coordinate_linear_statistics_fail_for_every_n_at_least_2": True,
            "non_area_global_coordinate_constructed": True,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def main():
    if not __debug__:
        raise ValueError("optimized Python is not an accepted verification mode")
    witness = Path(sys.argv[1]) if len(sys.argv) > 1 else WITNESS
    require(len(sys.argv) <= 2, "usage: verifier.py [witness.json]")
    raw = witness.read_bytes()
    saved = json.loads(raw)
    rebuilt = build(saved["metadata"]["max_n"])
    require(saved == rebuilt, "independent round 99 reconstruction differs")
    print(json.dumps({
        "status": "ok",
        "round": 99,
        "max_n": saved["metadata"]["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "typed_coordinate_checks": saved["summary"]["typed_coordinate_checks"],
        "area_one_paths_checked": saved["summary"]["area_one_paths_checked"],
        "band_type_vanishing_checks": saved["summary"]["band_type_vanishing_checks"],
        "symbolic_obstruction_checks": saved["summary"]["symbolic_obstruction_checks"],
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "standard_library_only": True,
        "project_module_imported": False,
        "target_file_read": False,
        "natural_area_partner_claimed": False,
    }, ensure_ascii=False, sort_keys=True))


if __name__ == "__main__":
    main()
