#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/行运动/band-refinement.json (round 42)."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def update(digest, value):
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def check_n(n):
    require(type(n) is int and n >= 1, n)


def check_band(n, r):
    check_n(n)
    require(type(r) is int and 0 <= r <= 2 * n - 1, (n, r))


def all_words(n):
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


def poset(n):
    return frozenset((i, j) for i in range(2 * n) for j in range(i + 1, 2 * n)
                     if i + j <= 2 * n - 1)


def ideal_of(word):
    n = len(word) // 2
    x = y = 0
    result = set()
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            for i in range(x, capacity):
                result.add((i, y))
            y += 1
        else:
            require(y > x, word)
            x += 1
    require(x + y == 2 * n and y >= x, word)
    return frozenset(result)


def area_of(word):
    n = len(word) // 2
    x = y = 0
    result = 0
    for step in word:
        if step == "N":
            result += (y if y < n else 2 * n - y) - x
            y += 1
        else:
            x += 1
    return result


def below_table(cells):
    return {p: frozenset(q for q in cells if q != p and q[0] >= p[0] and q[1] <= p[1])
            for p in cells}


def row_motion(ideal, cells, below):
    outside = cells - ideal
    generators = {p for p in outside if not (below[p] & outside)}
    return frozenset(q for p in generators for q in below[p] | {p})


def band(n, r):
    check_band(n, r)
    return frozenset(p for p in poset(n) if p[1] - p[0] <= r)


def diagonal(n, r):
    check_n(n)
    require(type(r) is int and 0 <= r <= 2 * n - 2, (n, r))
    return tuple(sorted(p for p in poset(n) if p[1] - p[0] == r + 1))


def word_at(n, r):
    check_band(n, r)
    tail = "".join("E" if t % 2 == 0 else "N" for t in range(2 * n - r - 1))
    return "N" * (r + 1) + tail


def area_formula(n, r):
    check_band(n, r)
    return r * n - (r * r) // 4


def k_formula(n, r):
    check_band(n, r)
    return (r + 1) // 2


def diagonal_count(n, r):
    check_n(n)
    require(type(r) is int and 0 <= r <= 2 * n - 2, (n, r))
    return n - (r + 1) // 2


def chain_count(n):
    check_n(n)
    return math.factorial(n) * math.prod(math.factorial(h) ** 2 for h in range(1, n))


def jump_sequence_count(n):
    check_n(n)
    return math.factorial(n)


def canonical_roots(n):
    return tuple(p for r in range(2 * n - 1) for p in diagonal(n, r))


def ideal_chain(n, choice=None):
    check_n(n)
    if choice is None:
        choice = tuple(diagonal(n, r) for r in range(2 * n - 1))
    require(len(choice) == 2 * n - 1, n)
    current = frozenset()
    result = [current]
    for r, permutation in enumerate(choice):
        expected = diagonal(n, r)
        require(len(permutation) == len(expected) and set(permutation) == set(expected),
                (n, r))
        for p in permutation:
            current = current | {p}
            result.append(current)
    require(current == poset(n) and len(result) == n * n + 1, n)
    return result


def chain_words(n, choice=None, lookup=None):
    if lookup is None:
        words = all_words(n)
        lookup = {ideal_of(word): word for word in words}
        require(len(lookup) == len(words), n)
    return [lookup[ideal] for ideal in ideal_chain(n, choice)]


def choices(n):
    check_n(n)
    require(n <= 4, n)
    blocks = [list(itertools.permutations(diagonal(n, r))) for r in range(2 * n - 1)]
    return itertools.product(*blocks)


def closed_regression(max_n=80):
    require(type(max_n) is int and 1 <= max_n <= 80, max_n)
    previous = None
    for n in range(1, max_n + 1):
        for r in range(2 * n):
            by_rows = sum(min(r, 2 * n - 1 - 2 * i) for i in range(n))
            require(by_rows == area_formula(n, r), (n, r))
            by_axis = sum(2 * n - 1 - 2 * i <= r for i in range(n))
            require(by_axis == k_formula(n, r), (n, r))
            if r < 2 * n - 1:
                require(area_formula(n, r + 1) - area_formula(n, r)
                        == diagonal_count(n, r), (n, r))
        sizes = [diagonal_count(n, r) for r in range(2 * n - 1)]
        require(sizes == [n] + [h for h in range(n - 1, 0, -1) for _ in (0, 1)], n)
        require(sum(sizes) == n * n, n)
        require(jump_sequence_count(n) == math.factorial(n), n)
        count = chain_count(n)
        if previous is not None:
            require(count == previous * n * math.factorial(n - 1) ** 2, n)
        previous = count


def legal_word(word):
    if len(word) % 2 or set(word) - {"N", "E"}:
        return False
    n = len(word) // 2
    x = y = 0
    for step in word:
        if step == "N":
            y += 1
        else:
            if x >= y:
                return False
            x += 1
    return x + y == 2 * n


def covers_of(word):
    result = []
    for index in range(len(word) - 1):
        if word[index:index + 2] == "EN":
            candidate = word[:index] + "NE" + word[index + 2:]
            if legal_word(candidate):
                result.append(candidate)
    if word.endswith("E"):
        candidate = word[:-1] + "N"
        if legal_word(candidate):
            result.append(candidate)
    return result


def order_row(n, exhaustive=False):
    check_n(n)
    words = all_words(n)
    lookup = {ideal_of(word): word for word in words}
    require(len(lookup) == len(words), n)
    cells = poset(n)
    below = below_table(cells)
    axis = frozenset((i, 2 * n - 1 - i) for i in range(n))
    band_digest = hashlib.sha256()
    records = []
    for r in range(2 * n):
        ideal = band(n, r)
        word = word_at(n, r)
        require(lookup[ideal] == word and ideal_of(word) == ideal, (n, r))
        require(area_of(word) == len(ideal) == area_formula(n, r), (n, r))
        k = word.count("N") - n
        require(k == len(ideal & axis) == k_formula(n, r), (n, r))
        image = row_motion(ideal, cells, below)
        require(image == band(n, (r + 1) % (2 * n)), (n, r))
        if r < 2 * n - 1:
            new = diagonal(n, r)
            require(len(new) == diagonal_count(n, r), (n, r))
            require(image - ideal == frozenset(new) and not (ideal - image), (n, r))
            outside = cells - ideal
            generators = frozenset(p for p in outside if not (below[p] & outside))
            require(generators == frozenset(new), (n, r))
        record = {
            "r": r,
            "word": word,
            "area": area_of(word),
            "k": k,
            "folded_area": 2 * area_of(word) - k,
            "diagonal_to_next": list(map(list, diagonal(n, r))) if r < 2 * n - 1 else [],
        }
        records.append(record)
        update(band_digest, record)

    roots = canonical_roots(n)
    chain = chain_words(n, lookup=lookup)
    require([area_of(word) for word in chain] == list(range(n * n + 1)), n)
    require(len(set(chain)) == n * n + 1, n)
    require(all(upper in covers_of(lower) for lower, upper in zip(chain, chain[1:])), n)
    for r in range(2 * n):
        require(chain[area_formula(n, r)] == word_at(n, r), (n, r))
    jumps = []
    for index, p in enumerate(roots):
        lower, upper = chain[index], chain[index + 1]
        require(ideal_of(upper) - ideal_of(lower) == {p}, (n, index))
        jump = (2 * area_of(upper) - (upper.count("N") - n)) - (
            2 * area_of(lower) - (lower.count("N") - n))
        require(jump == (1 if p in axis else 2), (n, index, p))
        jumps.append(jump)
    for r in range(2 * n - 1):
        block = diagonal(n, r)
        on_axis = [p for p in block if p in axis]
        require(len(on_axis) == (1 if r % 2 == 0 else 0), (n, r))
        if on_axis:
            require(block[-1] == on_axis[0], (n, r))

    chain_digest = hashlib.sha256()
    count = 0
    jump_sequences = set()
    if exhaustive:
        require(n <= 4, n)
        seen = set()
        for choice in choices(n):
            refined = tuple(chain_words(n, choice, lookup))
            require(refined not in seen, (n, "duplicate"))
            seen.add(refined)
            require([area_of(word) for word in refined] == list(range(n * n + 1)), n)
            require(all(upper in covers_of(lower)
                        for lower, upper in zip(refined, refined[1:])), n)
            sequence = tuple((2 * area_of(upper) - (upper.count("N") - n)) - (
                2 * area_of(lower) - (lower.count("N") - n))
                for lower, upper in zip(refined, refined[1:]))
            require(set(sequence) <= {1, 2}, (n, sequence))
            jump_sequences.add(sequence)
            update(chain_digest, refined)
            count += 1
        require(count == chain_count(n) == len(seen), (n, count))
        require(len(jump_sequences) == jump_sequence_count(n), (n, len(jump_sequences)))

    return {
        "n": n,
        "paths_in_ambient_set": len(words),
        "principal_orbit_length": 2 * n,
        "principal_orbit": [record["word"] for record in records],
        "principal_areas": [record["area"] for record in records],
        "principal_axis_counts": [record["k"] for record in records],
        "principal_folded_areas": [record["folded_area"] for record in records],
        "band_rows_sha256": band_digest.hexdigest(),
        "band_rowmotion_cycles_checked": 2 * n,
        "minimal_complement_diagonal_checks": 2 * n - 1,
        "diagonal_sizes": [diagonal_count(n, r) for r in range(2 * n - 1)],
        "canonical_axis_last_chain": chain,
        "canonical_chain_saturated": True,
        "canonical_chain_areas": list(range(n * n + 1)),
        "canonical_string_parameters": {"m": 0, "L": n * n + 1, "r": 0},
        "canonical_folded_rank_jumps": jumps,
        "refinement_multiplicity_formula": chain_count(n),
        "folded_jump_sequence_multiplicity_formula": jump_sequence_count(n),
        "exhaustive_refinement_orders_checked": count,
        "exhaustive_refinements_are_distinct": count == chain_count(n) if exhaustive else None,
        "exhaustive_chains_sha256": chain_digest.hexdigest() if exhaustive else None,
        "exhaustive_folded_jump_sequence_count": len(jump_sequences) if exhaustive else None,
        "band_records": records,
    }


def examples():
    return {
        "order_two_all_refinements": [chain_words(2, choice) for choice in choices(2)],
        "order_three_axis_last_chain": chain_words(3),
        "order_three_principal_orbit": [word_at(3, r) for r in range(6)],
        "first_three_existing_principal_root_cells": [[2, 3], [1, 2], [1, 3]],
        "first_three_band_diagonal_cells_are_not_forced_into_that_order": True,
        "meaning_of_multiplicity": "alternative longest-chain realizations, not disjoint target strings",
    }


def build(max_n=8):
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    closed_regression(80)
    metadata = {
        "witness_kind": "principal-band-refinement-round42-v1",
        "round": 42,
        "date": "2026-11-30",
        "max_n": max_n,
        "general_theorem_reference": "成果.md §47",
        "construction_reads_target_coefficients": False,
        "target_file_read": False,
        "solver_used": False,
        "project_dependencies": ["research.py", "central_dynamics.py"],
        "general_results": [
            "Rowmotion sends the diagonal band j-i<=r to j-i<=r+1 modulo 2n.",
            "The r-th principal-orbit word is N^(r+1) followed by an alternating E,N tail.",
            "Its area is rn-floor(r^2/4), its axis count is floor((r+1)/2).",
            "Between consecutive bands, all new diagonal cells are minimal complement elements and may be added in any order.",
            "There are n!*prod_{h=1}^{n-1}(h!)^2 alternative saturated longest-chain refinements, all with (m,L,r)=(0,n^2+1,0).",
            "The canonical increasing-i order puts the unique axis cell last on each even-indexed new diagonal.",
            "Independent axis positions give n! distinct folded rank-jump sequences, each entry being 1 or 2.",
        ],
        "closed_formulas_checked_through_order": 80,
        "actual_word_and_rowmotion_orders": list(range(1, max_n + 1)),
        "exhaustive_diagonal_order_orders": list(range(1, 5)),
        "known_principal_string_preexisting": True,
        "new_chain_family_is_pairwise_disjoint": False,
        "refinement_multiplicity_is_target_string_multiplicity": False,
        "new_chains_added_to_official_family": 0,
        "chain_count_or_coverage_changed": False,
        "natural_area_partner_found": False,
        "complete_path_decomposition": False,
        "finite_regressions_are_not_general_proofs": True,
    }
    return {
        "metadata": metadata,
        "band_refinement_regression": [order_row(n, n <= 4) for n in range(1, max_n + 1)],
        "representative_examples": examples(),
    }


def verify(path):
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "band_refinement_regression", "representative_examples",
    }, "unexpected top-level fields")
    require(saved.get("metadata", {}).get("witness_kind")
            == "principal-band-refinement-round42-v1", "witness kind")
    require(saved == build(saved["metadata"].get("max_n")),
            "saved witness differs from independent reconstruction")
    rows = saved["band_refinement_regression"]
    return {
        "n_records": len(rows),
        "principal_orbits_checked": len(rows),
        "band_rowmotion_cycles_checked": sum(row["band_rowmotion_cycles_checked"] for row in rows),
        "saturated_refinement_orders_checked": sum(row["exhaustive_refinement_orders_checked"]
                                                    for row in rows),
        "target_file_read": False,
        "project_modules_imported": False,
        "new_chains_added_to_official_family": 0,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    if args.sha256:
        digest = hashlib.sha256(args.witness.read_bytes()).hexdigest()
        require(digest == args.sha256, (digest, args.sha256))
    print(json.dumps(verify(args.witness), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
