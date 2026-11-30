#!/usr/bin/env python3
"""Central folding, root-ideal rowmotion, and exact CSP regression.

Round 41 proves the statements in 成果.md §46.  The central closure identifies
Type B root ideals with centrally symmetric Type A root ideals.  It transports
area with an axis correction and intertwines the two rowmotion actions.  The
ordinary Gaussian binomial is used only for the known rowmotion CSP regression;
it is not confused with the Type B area generating polynomial.

No target coefficients or solvers are used, and no official chain is added.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.coordinates import two_row


Cell = tuple[int, int]


class VerificationError(ValueError):
    """A folding, cover, rowmotion, CSP, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def digest_update(digest: "hashlib._Hash", record: object) -> None:
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def type_a_poset(n: int) -> frozenset[Cell]:
    """Positive-root poset A_(2n-1), indexed by Dyck area cells."""
    validate_order(n)
    return frozenset((i, j) for i in range(2 * n) for j in range(i + 1, 2 * n))


def theta(cell: Cell, n: int) -> Cell:
    validate_order(n)
    i, j = cell
    image = (2 * n - 1 - j, 2 * n - 1 - i)
    require(image in type_a_poset(n), (n, cell, image))
    return image


def axis_cells(n: int) -> frozenset[Cell]:
    validate_order(n)
    return frozenset((i, 2 * n - 1 - i) for i in range(n))


def type_a_area_cells(word: str) -> frozenset[Cell]:
    """Area cells of a Dyck word, independently of its area-vector sum."""
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    require(set(word) <= {"N", "E"}, word)
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            cells.update((i, y) for i in range(x, y))
            y += 1
        else:
            require(y > x, word)
            x += 1
    require(x == y and len(word) == 2 * x, word)
    return frozenset(cells)


def folded_ideal(word: str) -> frozenset[Cell]:
    """Return the Type A area ideal of the central closure of a Type B word."""
    two_row.shape_of(word)
    return type_a_area_cells(two_row.central_closure(word))


def shape_excess(word: str) -> int:
    n, k = two_row.shape_of(word)
    require(n == len(word) // 2, word)
    return k


def relation_data(poset: frozenset[Cell]):
    """Return strict predecessors and successors in the interval root order."""
    below = {}
    above = {}
    for i, j in poset:
        below[i, j] = frozenset(
            (a, b) for a, b in poset if a >= i and b <= j and (a, b) != (i, j)
        )
        above[i, j] = frozenset(
            (a, b) for a, b in poset if a <= i and b >= j and (a, b) != (i, j)
        )
    return below, above


def is_ideal(cells: frozenset[Cell], poset: frozenset[Cell],
             below: dict[Cell, frozenset[Cell]] | None = None) -> bool:
    if not cells <= poset:
        return False
    below = below or relation_data(poset)[0]
    return all(below[p] <= cells for p in cells)


def rowmotion(cells: frozenset[Cell], poset: frozenset[Cell],
              below: dict[Cell, frozenset[Cell]] | None = None) -> frozenset[Cell]:
    """Rowmotion: take minimal complement elements and generate an ideal."""
    below = below or relation_data(poset)[0]
    require(is_ideal(cells, poset, below), "rowmotion input is not an order ideal")
    outside = poset - cells
    generators = {p for p in outside if not (below[p] & outside)}
    image = frozenset(q for p in generators for q in below[p] | {p})
    require(is_ideal(image, poset, below), "rowmotion output is not an order ideal")
    return image


def reverse_linear_extension(poset: frozenset[Cell],
                             below: dict[Cell, frozenset[Cell]]) -> list[Cell]:
    """A deterministic linear extension, reversed for the rowmotion toggles."""
    remaining = set(poset)
    extension = []
    while remaining:
        available = sorted(p for p in remaining if not (below[p] & remaining))
        require(bool(available), "root poset cycle detected")
        chosen = available[0]
        extension.append(chosen)
        remaining.remove(chosen)
    return list(reversed(extension))


def toggle_rowmotion(cells: frozenset[Cell], poset: frozenset[Cell],
                     below: dict[Cell, frozenset[Cell]] | None = None,
                     above: dict[Cell, frozenset[Cell]] | None = None) -> frozenset[Cell]:
    """Independent maximal-first toggle implementation of rowmotion."""
    if below is None or above is None:
        below, above = relation_data(poset)
    require(is_ideal(cells, poset, below), "toggle input is not an order ideal")
    current = set(cells)
    for p in reverse_linear_extension(poset, below):
        if p in current:
            if not (above[p] & current):
                current.remove(p)
        elif below[p] <= current:
            current.add(p)
    result = frozenset(current)
    require(is_ideal(result, poset, below), "toggle output is not an order ideal")
    return result


def rowmotion_orbits(n: int) -> list[list[str]]:
    """Canonical B-type rowmotion orbits, sorted by their least word."""
    validate_order(n)
    poset = research.root_poset_cells(n)
    below, _ = relation_data(poset)
    paths = research.enumerate_paths(n)
    lookup = {research.path_cells(word): word for word in paths}
    require(len(lookup) == len(paths), n)
    images = {
        word: lookup[rowmotion(research.path_cells(word), poset, below)]
        for word in paths
    }
    require(set(images.values()) == set(paths), n)
    unseen = set(paths)
    orbits = []
    while unseen:
        start = min(unseen)
        orbit = []
        word = start
        while word not in orbit:
            require(word in unseen, (n, start, word))
            orbit.append(word)
            unseen.remove(word)
            word = images[word]
        require(word == start and len(orbit) >= 1, (n, start, orbit))
        require(2 * n % len(orbit) == 0, (n, orbit))
        orbits.append(orbit)
    return sorted(orbits, key=lambda orbit: orbit[0])


def gaussian_coefficients(n: int) -> list[int]:
    return list(research.central_gaussian_coefficients(n))


def area_coefficients(n: int) -> list[int]:
    validate_order(n)
    counter = collections.Counter(research.area(word) for word in research.enumerate_paths(n))
    return [counter[i] for i in range(n * n + 1)]


def gaussian_root_value(n: int, step: int) -> int:
    """q-Lucas evaluation of [2n choose n]_q at exp(2*pi*i*step/(2n))."""
    validate_order(n)
    require(type(step) is int and 0 <= step < 2 * n, (n, step))
    order = 2 * n // math.gcd(2 * n, step)
    if n % order:
        return 0
    return math.comb(2 * n // order, n // order)


def fixed_points_from_orbits(orbits: list[list[str]], n: int) -> list[int]:
    validate_order(n)
    result = []
    for step in range(2 * n):
        result.append(sum(len(orbit) for orbit in orbits if step % len(orbit) == 0))
    return result


def mobius(value: int) -> int:
    require(type(value) is int and value >= 1, value)
    result = 1
    factor = 2
    remaining = value
    while factor * factor <= remaining:
        if remaining % factor == 0:
            remaining //= factor
            if remaining % factor == 0:
                return 0
            result = -result
        factor += 1
    if remaining > 1:
        result = -result
    return result


def primitive_balanced_necklace_count(d: int) -> int:
    """Number of full 2d-cycle orbits in any larger balanced-word rotation set."""
    validate_order(d)
    numerator = sum(mobius(e) * math.comb(2 * (d // e), d // e)
                    for e in range(1, d + 1) if d % e == 0)
    require(numerator % (2 * d) == 0, (d, numerator))
    return numerator // (2 * d)


def euler_phi(value: int) -> int:
    validate_order(value)
    return sum(mobius(e) * (value // e) for e in range(1, value + 1)
               if value % e == 0)


def expected_orbit_histogram(n: int) -> dict[int, int]:
    validate_order(n)
    return {2 * d: primitive_balanced_necklace_count(d)
            for d in range(1, n + 1) if n % d == 0}


def verify_closed_formulas(max_n: int = 80) -> None:
    """Cross-check the necklace formula, fixed-point formula, and q-Lucas."""
    require(type(max_n) is int and 1 <= max_n <= 80, max_n)
    for n in range(1, max_n + 1):
        histogram = expected_orbit_histogram(n)
        require(sum(size * multiplicity for size, multiplicity in histogram.items())
                == math.comb(2 * n, n), n)
        require(sum(histogram.values())
                == sum(euler_phi(n // d) * math.comb(2 * d, d)
                       for d in range(1, n + 1) if n % d == 0) // (2 * n), n)
        for step in range(2 * n):
            fixed = sum(size * multiplicity for size, multiplicity in histogram.items()
                        if step % size == 0)
            require(fixed == gaussian_root_value(n, step), (n, step, fixed))


def verify_order(n: int) -> dict:
    """Exhaustive folding, cover, rowmotion, orbit, and CSP checks at one order."""
    validate_order(n)
    paths = research.enumerate_paths(n)
    require(len(paths) == math.comb(2 * n, n), n)
    B = research.root_poset_cells(n)
    A = type_a_poset(n)
    Delta = axis_cells(n)
    require(B <= A and Delta <= B and len(B) == n * n, n)
    require(len(A) == n * (2 * n - 1) and len(Delta) == n, n)
    B_below, B_above = relation_data(B)
    A_below, _ = relation_data(A)
    lookup = {research.path_cells(word): word for word in paths}
    require(len(lookup) == len(paths), n)
    path_digest = hashlib.sha256()
    cover_digest = hashlib.sha256()
    row_images = {}
    valley_covers = terminal_covers = 0
    folded_sum = axis_sum = pair_sum = 0

    for word in paths:
        I = research.path_cells(word)
        closure = two_row.central_closure(word)
        J = folded_ideal(word)
        k = shape_excess(word)
        area = research.area(word)
        require(two_row.central_open(closure) == word, (n, word))
        require(is_ideal(I, B, B_below) and is_ideal(J, A, A_below), (n, word))
        require(J & B == I, (n, word, "fundamental domain"))
        require(J == frozenset(p for p in J if theta(p, n) in J), (n, word))
        require(J == I | frozenset(theta(p, n) for p in I), (n, word))
        require(len(I & Delta) == k, (n, word, I & Delta, k))
        require(len(J) == 2 * area - k, (n, word, len(J), area, k))
        require(sum(two_row.area_vector_type_a(closure)) == len(J), (n, word))
        folded_sum += len(J)
        axis_sum += k
        pair_sum += area - k
        require(area - k >= 0, (n, word, area, k))

        row_B = rowmotion(I, B, B_below)
        row_A = rowmotion(J, A, A_below)
        require(toggle_rowmotion(I, B, B_below, B_above) == row_B, (n, word, "toggle"))
        require(row_A & B == row_B, (n, word, "equivariance"))
        require(row_A == row_B | frozenset(theta(p, n) for p in row_B), (n, word))
        image = lookup[row_B]
        row_images[word] = image
        digest_update(path_digest, {
            "word": word, "k": k, "area": area, "axis_cells": k,
            "closure": closure, "folded_area": len(J),
            "rowmotion": image,
        })

        for cover in research.local_covers(word):
            new_I = research.path_cells(cover)
            new_J = folded_ideal(cover)
            new_k = shape_excess(cover)
            require(new_I - I and not (I - new_I), (n, word, cover))
            require(len(new_I) == area + 1, (n, word, cover))
            added_B = next(iter(new_I - I))
            added_A = new_J - J
            require(not (J - new_J), (n, word, cover))
            terminal = cover[:-1] == word[:-1] and word.endswith("E") and cover.endswith("N")
            if terminal:
                terminal_covers += 1
                require(new_k == k + 1 and added_B in Delta, (n, word, cover))
                require(added_A == {added_B} and len(new_J) == len(J) + 1,
                        (n, word, cover, added_A))
                kind = "terminal"
            else:
                valley_covers += 1
                require(new_k == k and added_B not in Delta, (n, word, cover))
                require(added_A == {added_B, theta(added_B, n)}
                        and len(new_J) == len(J) + 2, (n, word, cover, added_A))
                kind = "valley"
            digest_update(cover_digest, {
                "source": word, "target": cover, "kind": kind,
                "area_jump": 1, "k_jump": new_k - k,
                "folded_area_jump": len(new_J) - len(J),
                "added_B_cell": added_B,
            })

    orbits = rowmotion_orbits(n)
    require(sum(map(len, orbits)) == len(paths), n)
    require({word for orbit in orbits for word in orbit} == set(paths), n)
    for orbit in orbits:
        for index, word in enumerate(orbit):
            require(row_images[word] == orbit[(index + 1) % len(orbit)], (n, word))
    fixed = fixed_points_from_orbits(orbits, n)
    roots = [gaussian_root_value(n, step) for step in range(2 * n)]
    require(fixed == roots, (n, fixed, roots))
    area_ranks = area_coefficients(n)
    gaussian = gaussian_coefficients(n)
    require(sum(area_ranks) == sum(gaussian) == len(paths), n)
    orbit_digest = hashlib.sha256()
    for orbit in orbits:
        digest_update(orbit_digest, orbit)
    histogram = collections.Counter(len(orbit) for orbit in orbits)
    expected_histogram = expected_orbit_histogram(n)
    require(dict(histogram) == expected_histogram, (n, histogram, expected_histogram))
    return {
        "n": n,
        "paths_checked": len(paths),
        "central_closures_checked": len(paths),
        "fundamental_domain_reconstructions": len(paths),
        "central_symmetry_checks": len(paths),
        "axis_cell_count_checks": len(paths),
        "folded_area_identity_checks": len(paths),
        "folded_area_sum": folded_sum,
        "axis_cell_sum": axis_sum,
        "off_axis_mirror_pair_sum": pair_sum,
        "generator_toggle_rowmotion_matches": len(paths),
        "ab_rowmotion_equivariance_checks": len(paths),
        "valley_covers_checked": valley_covers,
        "terminal_covers_checked": terminal_covers,
        "valley_folded_rank_jump": 2,
        "terminal_folded_rank_jump": 1,
        "path_rows_sha256": path_digest.hexdigest(),
        "cover_rows_sha256": cover_digest.hexdigest(),
        "rowmotion_order_divides": 2 * n,
        "orbit_count": len(orbits),
        "orbit_size_histogram": {str(size): histogram[size] for size in sorted(histogram)},
        "primitive_necklace_formula_histogram": {str(size): count for size, count
                                                   in sorted(expected_histogram.items())},
        "orbit_size_formula_regression_passed": True,
        "orbit_rows_sha256": orbit_digest.hexdigest(),
        "fixed_points_by_rowmotion_power": fixed,
        "gaussian_root_values_by_q_lucas": roots,
        "known_csp_regression_passed": True,
        "area_rank_coefficients": area_ranks,
        "gaussian_coefficients": gaussian,
        "area_polynomial_equals_csp_polynomial": area_ranks == gaussian,
        "finite_regression_not_general_proof": True,
    }


def detailed_record(word: str) -> dict:
    n = len(word) // 2
    two_row.validate_word(n, word)
    closure = two_row.central_closure(word)
    I = research.path_cells(word)
    return {
        "word": word,
        "k": shape_excess(word),
        "area": research.area(word),
        "axis_cells": [list(cell) for cell in sorted(I & axis_cells(n))],
        "closure": closure,
        "folded_area": len(folded_ideal(word)),
        "type_a_area_vector": list(two_row.area_vector_type_a(closure)),
    }


def cover_example(word: str, cover: str) -> dict:
    require(cover in research.local_covers(word), (word, cover))
    n = len(word) // 2
    source = detailed_record(word)
    target = detailed_record(cover)
    terminal = cover[:-1] == word[:-1] and word.endswith("E") and cover.endswith("N")
    source.update({
        "cover": cover,
        "kind": "terminal" if terminal else "valley",
        "area_jump": target["area"] - source["area"],
        "k_jump": target["k"] - source["k"],
        "folded_area_jump": target["folded_area"] - source["folded_area"],
    })
    require(source["area_jump"] == 1, source)
    require(source["folded_area_jump"] == (1 if terminal else 2), source)
    return source


def representative_examples() -> dict:
    orbits = rowmotion_orbits(2)
    require([len(orbit) for orbit in orbits] == [4, 2], orbits)
    return {
        "zero_and_full_folding": [detailed_record("NENE"), detailed_record("NNNN")],
        "ordinary_dyck_area_doubling": detailed_record("NNEE"),
        "minimum_valley_cover": cover_example("NENE", "NNEE"),
        "minimum_terminal_cover": cover_example("NE", "NN"),
        "order_two_orbits": orbits,
        "order_two_folded_records": [detailed_record(word) for word in research.enumerate_paths(2)],
        "order_two_csp": {
            "fixed_points": fixed_points_from_orbits(orbits, 2),
            "gaussian_root_values": [gaussian_root_value(2, step) for step in range(4)],
            "area_rank_coefficients": area_coefficients(2),
            "gaussian_coefficients": gaussian_coefficients(2),
            "area_and_csp_polynomials_are_distinct": True,
            "orbit_size_formula": {str(size): count for size, count
                                    in expected_orbit_histogram(2).items()},
        },
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    verify_closed_formulas(80)
    return {
        "metadata": {
            "witness_kind": "central-fold-rowmotion-round41-v1",
            "round": 41,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §46",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependencies": ["research.py", "two_row.py"],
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
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "folding_and_rowmotion_regression": [verify_order(n) for n in range(1, max_n + 1)],
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "folding_and_rowmotion_regression", "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "central-fold-rowmotion-round41-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    rows = saved["folding_and_rowmotion_regression"]
    return {
        "n_records": len(rows),
        "paths_checked": sum(row["paths_checked"] for row in rows),
        "folded_area_identity_checks": sum(row["folded_area_identity_checks"] for row in rows),
        "ab_rowmotion_equivariance_checks": sum(row["ab_rowmotion_equivariance_checks"] for row in rows),
        "generator_toggle_rowmotion_matches": sum(row["generator_toggle_rowmotion_matches"] for row in rows),
        "valley_covers_checked": sum(row["valley_covers_checked"] for row in rows),
        "terminal_covers_checked": sum(row["terminal_covers_checked"] for row in rows),
        "known_csp_regressions_passed": sum(row["known_csp_regression_passed"] for row in rows),
        "target_file_read": False,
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
