#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/行运动/central-dynamics.json.

No project module or target file is imported/read and no file is written.  Ballot
words, both root posets, central folding, generator and toggle rowmotion, cover
transport, orbits, Gaussian coefficients, and q-Lucas evaluations are rebuilt
independently.  Explicit exceptions remain active under ``python3 -O``.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def update(digest, record):
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def words(n):
    require(type(n) is int and n >= 1, n)
    result = []

    def visit(word, height):
        if len(word) == 2 * n:
            result.append(word)
            return
        visit(word + "N", height + 1)
        if height:
            visit(word + "E", height - 1)

    visit("", 0)
    require(len(result) == math.comb(2 * n, n), n)
    return result


def area(word):
    n = len(word) // 2
    x = y = value = 0
    for step in word:
        if step == "N":
            value += (y if y < n else 2 * n - y) - x
            y += 1
        else:
            x += 1
    return value


def b_poset(n):
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def a_poset(n):
    return frozenset((i, j) for i in range(2 * n) for j in range(i + 1, 2 * n))


def axis(n):
    return frozenset((i, 2 * n - 1 - i) for i in range(n))


def mirror(cell, n):
    i, j = cell
    image = (2 * n - 1 - j, 2 * n - 1 - i)
    require(image in a_poset(n), (n, cell))
    return image


def b_cells(word):
    n = len(word) // 2
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            result.update((i, y) for i in range(x, capacity))
            y += 1
        else:
            x += 1
    require(sum(len([p for p in result if p[1] == j]) for j in range(2 * n)) == area(word), word)
    return frozenset(result)


def closure(word):
    suffix = "".join("E" if step == "N" else "N" for step in reversed(word))
    result = word + suffix
    height = 0
    for step in result:
        height += 1 if step == "N" else -1
        require(height >= 0, word)
    require(height == 0 and result.count("N") == result.count("E") == len(word), word)
    return result


def a_cells(word):
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            result.update((i, y) for i in range(x, y))
            y += 1
        else:
            require(y > x, word)
            x += 1
    require(x == y and len(word) == 2 * x, word)
    return frozenset(result)


def a_vector(word):
    x = y = 0
    result = []
    for step in word:
        if step == "N":
            result.append(y - x)
            y += 1
        else:
            x += 1
    return result


def folded(word):
    return a_cells(closure(word))


def relations(poset):
    below = {}
    above = {}
    for i, j in poset:
        below[i, j] = frozenset((a, b) for a, b in poset
                                if a >= i and b <= j and (a, b) != (i, j))
        above[i, j] = frozenset((a, b) for a, b in poset
                                if a <= i and b >= j and (a, b) != (i, j))
    return below, above


def ideal(cells, poset, below):
    return cells <= poset and all(below[p] <= cells for p in cells)


def generate_row(cells, poset, below):
    require(ideal(cells, poset, below), "generator input")
    outside = poset - cells
    generators = {p for p in outside if not (below[p] & outside)}
    result = frozenset(q for p in generators for q in below[p] | {p})
    require(ideal(result, poset, below), "generator output")
    return result


def toggle_row(cells, poset, below, above):
    require(ideal(cells, poset, below), "toggle input")
    remaining = set(poset)
    extension = []
    while remaining:
        available = sorted(p for p in remaining if not (below[p] & remaining))
        require(bool(available), "cycle")
        chosen = available[0]
        extension.append(chosen)
        remaining.remove(chosen)
    current = set(cells)
    for p in reversed(extension):
        if p in current:
            if not (above[p] & current):
                current.remove(p)
        elif below[p] <= current:
            current.add(p)
    result = frozenset(current)
    require(ideal(result, poset, below), "toggle output")
    return result


def covers(word):
    result = []
    for i in range(1, len(word)):
        if word[i - 1:i + 1] == "EN":
            image = word[:i - 1] + "NE" + word[i + 1:]
            require(area(image) == area(word) + 1, (word, image))
            result.append(image)
    if word.endswith("E"):
        image = word[:-1] + "N"
        require(area(image) == area(word) + 1, (word, image))
        result.append(image)
    return result


def orbits(n):
    poset = b_poset(n)
    below, _ = relations(poset)
    path_list = words(n)
    lookup = {b_cells(word): word for word in path_list}
    require(len(lookup) == len(path_list), n)
    images = {word: lookup[generate_row(b_cells(word), poset, below)] for word in path_list}
    require(set(images.values()) == set(path_list), n)
    unseen = set(path_list)
    result = []
    while unseen:
        start = min(unseen)
        orbit = []
        word = start
        while word not in orbit:
            require(word in unseen, (n, start, word))
            orbit.append(word)
            unseen.remove(word)
            word = images[word]
        require(word == start and 2 * n % len(orbit) == 0, (n, orbit))
        result.append(orbit)
    return sorted(result, key=lambda orbit: orbit[0])


def gaussian(n):
    def qbinomial(total, choose):
        if choose < 0 or choose > total:
            return [0]
        if choose == 0 or choose == total:
            return [1]
        left = qbinomial(total - 1, choose - 1)
        right = qbinomial(total - 1, choose)
        size = max(len(left), len(right) + choose)
        result = [0] * size
        for i, value in enumerate(left):
            result[i] += value
        for i, value in enumerate(right):
            result[i + choose] += value
        return result

    result = qbinomial(2 * n, n)
    return result + [0] * (n * n + 1 - len(result))


def area_ranks(n):
    counter = collections.Counter(area(word) for word in words(n))
    return [counter[i] for i in range(n * n + 1)]


def root_value(n, step):
    require(type(step) is int and 0 <= step < 2 * n, (n, step))
    order = 2 * n // math.gcd(2 * n, step)
    if n % order:
        return 0
    return math.comb(2 * n // order, n // order)


def fixed_values(orbit_list, n):
    return [sum(len(orbit) for orbit in orbit_list if step % len(orbit) == 0)
            for step in range(2 * n)]


def mobius(value):
    result, factor = 1, 2
    while factor * factor <= value:
        if value % factor == 0:
            value //= factor
            if value % factor == 0:
                return 0
            result = -result
        factor += 1
    return -result if value > 1 else result


def divisors(value):
    return [d for d in range(1, value + 1) if value % d == 0]


def phi(value):
    return sum(mobius(d) * (value // d) for d in divisors(value))


def primitive_necklaces(d):
    numerator = sum(mobius(e) * math.comb(2 * d // e, d // e) for e in divisors(d))
    require(numerator % (2 * d) == 0, d)
    return numerator // (2 * d)


def expected_histogram(n):
    return {2 * d: primitive_necklaces(d) for d in divisors(n)}


def closed_formula_regression(max_n=80):
    for n in range(1, max_n + 1):
        histogram = expected_histogram(n)
        require(sum(size * count for size, count in histogram.items()) == math.comb(2 * n, n), n)
        burnside = sum(phi(n // d) * math.comb(2 * d, d) for d in divisors(n))
        require(burnside % (2 * n) == 0 and burnside // (2 * n) == sum(histogram.values()), n)
        for step in range(2 * n):
            fixed = sum(size * count for size, count in histogram.items() if step % size == 0)
            require(fixed == root_value(n, step), (n, step))


def order_record(n):
    path_list = words(n)
    B, A, Delta = b_poset(n), a_poset(n), axis(n)
    require(B <= A and Delta <= B and len(B) == n * n, n)
    require(len(A) == n * (2 * n - 1) and len(Delta) == n, n)
    B_below, B_above = relations(B)
    A_below, _ = relations(A)
    lookup = {b_cells(word): word for word in path_list}
    require(len(lookup) == len(path_list), n)
    path_digest = hashlib.sha256()
    cover_digest = hashlib.sha256()
    row_images = {}
    valley_count = terminal_count = 0
    folded_sum = axis_sum = pair_sum = 0
    for word in path_list:
        I, J = b_cells(word), folded(word)
        closed = closure(word)
        k = word.count("N") - n
        a = area(word)
        require(closed[:2 * n] == word and closure(closed[:2 * n]) == closed, (n, word))
        require(ideal(I, B, B_below) and ideal(J, A, A_below), (n, word))
        require(J & B == I, (n, word))
        require(J == frozenset(p for p in J if mirror(p, n) in J), (n, word))
        require(J == I | frozenset(mirror(p, n) for p in I), (n, word))
        require(len(I & Delta) == k and len(J) == 2 * a - k, (n, word))
        require(sum(a_vector(closed)) == len(J), (n, word))
        folded_sum += len(J)
        axis_sum += k
        pair_sum += a - k
        require(a - k >= 0, (n, word))
        row_B = generate_row(I, B, B_below)
        row_A = generate_row(J, A, A_below)
        require(toggle_row(I, B, B_below, B_above) == row_B, (n, word))
        require(row_A & B == row_B, (n, word))
        require(row_A == row_B | frozenset(mirror(p, n) for p in row_B), (n, word))
        image = lookup[row_B]
        row_images[word] = image
        update(path_digest, {"word": word, "k": k, "area": a, "axis_cells": k,
                             "closure": closed, "folded_area": len(J), "rowmotion": image})
        for cover in covers(word):
            new_I, new_J = b_cells(cover), folded(cover)
            new_k = cover.count("N") - n
            require(new_I - I and not (I - new_I) and len(new_I) == a + 1, (n, word, cover))
            added_B = next(iter(new_I - I))
            added_A = new_J - J
            require(not (J - new_J), (n, word, cover))
            terminal = cover[:-1] == word[:-1] and word.endswith("E") and cover.endswith("N")
            if terminal:
                terminal_count += 1
                require(new_k == k + 1 and added_B in Delta, (n, word, cover))
                require(added_A == {added_B} and len(new_J) == len(J) + 1, (n, word, cover))
                kind = "terminal"
            else:
                valley_count += 1
                require(new_k == k and added_B not in Delta, (n, word, cover))
                require(added_A == {added_B, mirror(added_B, n)}
                        and len(new_J) == len(J) + 2, (n, word, cover))
                kind = "valley"
            update(cover_digest, {"source": word, "target": cover, "kind": kind,
                                  "area_jump": 1, "k_jump": new_k - k,
                                  "folded_area_jump": len(new_J) - len(J),
                                  "added_B_cell": added_B})
    orbit_list = orbits(n)
    require(sum(map(len, orbit_list)) == len(path_list), n)
    require({word for orbit in orbit_list for word in orbit} == set(path_list), n)
    for orbit in orbit_list:
        for index, word in enumerate(orbit):
            require(row_images[word] == orbit[(index + 1) % len(orbit)], (n, word))
    fixed = fixed_values(orbit_list, n)
    roots = [root_value(n, step) for step in range(2 * n)]
    require(fixed == roots, (n, fixed, roots))
    area_coefficients = area_ranks(n)
    gaussian_coefficients = gaussian(n)
    require(sum(area_coefficients) == sum(gaussian_coefficients) == len(path_list), n)
    orbit_digest = hashlib.sha256()
    for orbit in orbit_list:
        update(orbit_digest, orbit)
    histogram = collections.Counter(len(orbit) for orbit in orbit_list)
    expected = expected_histogram(n)
    require(dict(histogram) == expected, (n, histogram, expected))
    return {
        "n": n, "paths_checked": len(path_list), "central_closures_checked": len(path_list),
        "fundamental_domain_reconstructions": len(path_list),
        "central_symmetry_checks": len(path_list), "axis_cell_count_checks": len(path_list),
        "folded_area_identity_checks": len(path_list), "folded_area_sum": folded_sum,
        "axis_cell_sum": axis_sum, "off_axis_mirror_pair_sum": pair_sum,
        "generator_toggle_rowmotion_matches": len(path_list),
        "ab_rowmotion_equivariance_checks": len(path_list),
        "valley_covers_checked": valley_count, "terminal_covers_checked": terminal_count,
        "valley_folded_rank_jump": 2, "terminal_folded_rank_jump": 1,
        "path_rows_sha256": path_digest.hexdigest(), "cover_rows_sha256": cover_digest.hexdigest(),
        "rowmotion_order_divides": 2 * n, "orbit_count": len(orbit_list),
        "orbit_size_histogram": {str(size): histogram[size] for size in sorted(histogram)},
        "primitive_necklace_formula_histogram": {str(size): count for size, count in sorted(expected.items())},
        "orbit_size_formula_regression_passed": True,
        "orbit_rows_sha256": orbit_digest.hexdigest(),
        "fixed_points_by_rowmotion_power": fixed,
        "gaussian_root_values_by_q_lucas": roots, "known_csp_regression_passed": True,
        "area_rank_coefficients": area_coefficients, "gaussian_coefficients": gaussian_coefficients,
        "area_polynomial_equals_csp_polynomial": area_coefficients == gaussian_coefficients,
        "finite_regression_not_general_proof": True,
    }


def detail(word):
    n = len(word) // 2
    closed = closure(word)
    I = b_cells(word)
    return {"word": word, "k": word.count("N") - n, "area": area(word),
            "axis_cells": [list(cell) for cell in sorted(I & axis(n))],
            "closure": closed, "folded_area": len(folded(word)),
            "type_a_area_vector": a_vector(closed)}


def cover_example(word, cover):
    require(cover in covers(word), (word, cover))
    source, target = detail(word), detail(cover)
    terminal = cover[:-1] == word[:-1] and word.endswith("E") and cover.endswith("N")
    source.update({"cover": cover, "kind": "terminal" if terminal else "valley",
                   "area_jump": target["area"] - source["area"],
                   "k_jump": target["k"] - source["k"],
                   "folded_area_jump": target["folded_area"] - source["folded_area"]})
    require(source["area_jump"] == 1, source)
    require(source["folded_area_jump"] == (1 if terminal else 2), source)
    return source


def examples():
    orbit_list = orbits(2)
    require([len(orbit) for orbit in orbit_list] == [4, 2], orbit_list)
    return {
        "zero_and_full_folding": [detail("NENE"), detail("NNNN")],
        "ordinary_dyck_area_doubling": detail("NNEE"),
        "minimum_valley_cover": cover_example("NENE", "NNEE"),
        "minimum_terminal_cover": cover_example("NE", "NN"),
        "order_two_orbits": orbit_list,
        "order_two_folded_records": [detail(word) for word in words(2)],
        "order_two_csp": {
            "fixed_points": fixed_values(orbit_list, 2),
            "gaussian_root_values": [root_value(2, step) for step in range(4)],
            "area_rank_coefficients": area_ranks(2), "gaussian_coefficients": gaussian(2),
            "area_and_csp_polynomials_are_distinct": True,
            "orbit_size_formula": {str(size): count for size, count in expected_histogram(2).items()},
        },
    }


def build(max_n):
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    closed_formula_regression(80)
    return {
        "metadata": {
            "witness_kind": "central-fold-rowmotion-round41-v1", "round": 41,
            "date": "2026-11-30", "max_n": max_n, "general_theorem_reference": "成果.md §46",
            "construction_reads_target_coefficients": False, "target_file_read": False,
            "solver_used": False, "project_dependencies": ["research.py", "two_row.py"],
            "general_results": [
                "For I=area(D), the central closure ideal is J=I union theta(I), and J intersect T_n=I.",
                "The number of axis cells in I is k=#N-n, hence area_A(Sigma(D))=2 area(D)-k.",
                "Central closure intertwines Type B rowmotion on T_n with Type A rowmotion restricted to centrally symmetric ideals.",
                "Valley covers add an off-axis theta-pair and folded area 2; terminal covers add one axis cell and folded area 1.",
                "The known order 2n and Gaussian CSP, compared with balanced binary-word rotation, give 1/(2d) sum_{e|d} mu(e) binomial(2d/e,d/e) rowmotion orbits of size 2d when d divides n, and no other orbit sizes.",
            ],
            "known_csp_reproduced_not_claimed_new": True,
            "balanced_word_equivariant_bijection_constructed": False,
            "orbit_formula_derivation": "Burnside-Mobius on balanced words; fixed-point equality transfers orbit multiplicities via the known Type B order and CSP",
            "closed_orbit_and_fixed_point_formulas_checked_through_order": 80,
            "csp_polynomial": "ordinary Gaussian binomial [2n choose n]_q",
            "csp_evaluation_method": "exact q-Lucas evaluation at roots of unity",
            "area_generating_polynomial_used_for_csp": False,
            "rowmotion_toggle_order": "reverse linear extension (maximal-first)",
            "finite_enumeration_used_as_orbit_classification_proof": False,
            "new_chains_added_to_official_family": 0, "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False, "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "folding_and_rowmotion_regression": [order_record(n) for n in range(1, max_n + 1)],
        "representative_examples": examples(),
    }


def verify(path, expected_hash=None):
    file_path = Path(path)
    if expected_hash is not None:
        actual = hashlib.sha256(file_path.read_bytes()).hexdigest()
        require(actual == expected_hash, (actual, expected_hash))
    saved = json.loads(file_path.read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "folding_and_rowmotion_regression", "representative_examples",
    }, "top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "central-fold-rowmotion-round41-v1", metadata)
    require(saved == build(metadata.get("max_n")), "deterministic reconstruction mismatch")
    rows = saved["folding_and_rowmotion_regression"]
    return {
        "n_records": len(rows), "paths_checked": sum(row["paths_checked"] for row in rows),
        "folded_area_identity_checks": sum(row["folded_area_identity_checks"] for row in rows),
        "ab_rowmotion_equivariance_checks": sum(row["ab_rowmotion_equivariance_checks"] for row in rows),
        "generator_toggle_rowmotion_matches": sum(row["generator_toggle_rowmotion_matches"] for row in rows),
        "valley_covers_checked": sum(row["valley_covers_checked"] for row in rows),
        "terminal_covers_checked": sum(row["terminal_covers_checked"] for row in rows),
        "known_csp_regressions_passed": sum(row["known_csp_regression_passed"] for row in rows),
        "target_file_read": False, "new_chains_added_to_official_family": 0,
        "natural_area_partner_claimed": False, "complete_decomposition_claimed": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    print(json.dumps(verify(args.witness, args.sha256), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
