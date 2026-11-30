#!/usr/bin/env python3
"""Round 42: the principal rowmotion band orbit and its saturated refinements.

For 0<=r<=2n-1, the r-th band ideal in the Type B root poset is
I_{n,r}={(i,j): j-i<=r}.  Rowmotion raises r by one, modulo 2n.  Every new
diagonal consists of minimal complement elements, so its cells can be added in
any order.  This gives saturated longest chains from the empty ideal to T_n.

This module is target-independent.  The many refinements are alternative
chains, not pairwise disjoint chains and not additional target strings.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path

from typeb.rowmotion import central_dynamics as cd
from typeb.core import research


Cell = tuple[int, int]


class VerificationError(ValueError):
    """A band, rowmotion, refinement, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_band(n: int, r: int) -> None:
    validate_order(n)
    require(type(r) is int and 0 <= r <= 2 * n - 1, (n, r))


def band_ideal(n: int, r: int) -> frozenset[Cell]:
    validate_band(n, r)
    return frozenset((i, j) for i, j in research.root_poset_cells(n) if j - i <= r)


def diagonal_cells(n: int, r: int) -> tuple[Cell, ...]:
    """Cells added between bands r and r+1, in canonical axis-last order."""
    validate_order(n)
    require(type(r) is int and 0 <= r <= 2 * n - 2, (n, r))
    return tuple(sorted((i, j) for i, j in research.root_poset_cells(n)
                        if j - i == r + 1))


def principal_word(n: int, r: int) -> str:
    """N^(r+1), followed by the alternating E,N tail of the required length."""
    validate_band(n, r)
    return "N" * (r + 1) + "".join("E" if index % 2 == 0 else "N"
                                    for index in range(2 * n - r - 1))


def principal_orbit(n: int) -> list[str]:
    validate_order(n)
    return [principal_word(n, r) for r in range(2 * n)]


def band_area(n: int, r: int) -> int:
    validate_band(n, r)
    return r * n - (r * r) // 4


def band_axis_count(n: int, r: int) -> int:
    validate_band(n, r)
    return (r + 1) // 2


def diagonal_size(n: int, r: int) -> int:
    validate_order(n)
    require(type(r) is int and 0 <= r <= 2 * n - 2, (n, r))
    return n - (r + 1) // 2


def refinement_multiplicity(n: int) -> int:
    """Number of diagonal-order refinements; these chains are not disjoint."""
    validate_order(n)
    return math.factorial(n) * math.prod(math.factorial(h) ** 2 for h in range(1, n))


def folded_jump_sequence_multiplicity(n: int) -> int:
    """Axis positions in the n even-indexed diagonal blocks are independent."""
    validate_order(n)
    return math.factorial(n)


def canonical_root_order(n: int) -> tuple[Cell, ...]:
    validate_order(n)
    return tuple(cell for r in range(2 * n - 1) for cell in diagonal_cells(n, r))


def refined_ideal_chain(n: int, choice=None) -> list[frozenset[Cell]]:
    """Refine all band jumps using a chosen permutation of each new diagonal."""
    validate_order(n)
    if choice is None:
        choice = tuple(diagonal_cells(n, r) for r in range(2 * n - 1))
    require(len(choice) == 2 * n - 1, (n, "choice length"))
    current = frozenset()
    chain = [current]
    for r, permutation in enumerate(choice):
        diagonal = diagonal_cells(n, r)
        require(len(permutation) == len(diagonal) and set(permutation) == set(diagonal),
                (n, r, permutation))
        for cell in permutation:
            current = current | {cell}
            chain.append(current)
    require(current == research.root_poset_cells(n), (n, "not full"))
    require(len(chain) == n * n + 1, (n, len(chain)))
    return chain


def refined_word_chain(n: int, choice=None, lookup=None) -> list[str]:
    if lookup is None:
        paths = research.enumerate_paths(n)
        lookup = {research.path_cells(word): word for word in paths}
        require(len(lookup) == len(paths), n)
    return [lookup[ideal] for ideal in refined_ideal_chain(n, choice)]


def all_refinement_choices(n: int):
    """Iterate all diagonal orders; exhaustive verification is capped at n=4."""
    validate_order(n)
    require(n <= 4, "exhaustive refinement enumeration is capped at n=4")
    permutations = [list(itertools.permutations(diagonal_cells(n, r)))
                    for r in range(2 * n - 1)]
    return itertools.product(*permutations)


def verify_closed_formulas(max_n: int = 80) -> None:
    require(type(max_n) is int and 1 <= max_n <= 80, max_n)
    previous_count = None
    for n in range(1, max_n + 1):
        for r in range(2 * n):
            row_sum = sum(min(r, 2 * n - 1 - 2 * i) for i in range(n))
            require(row_sum == band_area(n, r), (n, r, row_sum))
            axis_sum = sum(2 * n - 1 - 2 * i <= r for i in range(n))
            require(axis_sum == band_axis_count(n, r), (n, r, axis_sum))
            if r < 2 * n - 1:
                require(band_area(n, r + 1) - band_area(n, r)
                        == diagonal_size(n, r), (n, r))
        sizes = [diagonal_size(n, r) for r in range(2 * n - 1)]
        require(sum(sizes) == n * n, (n, sizes))
        require(sizes == [n] + [h for h in range(n - 1, 0, -1) for _ in (0, 1)], n)
        count = refinement_multiplicity(n)
        require(folded_jump_sequence_multiplicity(n) == math.factorial(n), n)
        if previous_count is not None:
            require(count == previous_count * n * math.factorial(n - 1) ** 2,
                    (n, count, previous_count))
        previous_count = count


def verify_order(n: int, exhaustive: bool = False) -> dict:
    validate_order(n)
    paths = research.enumerate_paths(n)
    lookup = {research.path_cells(word): word for word in paths}
    require(len(lookup) == len(paths), n)
    B = research.root_poset_cells(n)
    below, _ = cd.relation_data(B)
    axis = cd.axis_cells(n)
    band_digest = hashlib.sha256()
    band_records = []
    for r in range(2 * n):
        ideal = band_ideal(n, r)
        word = principal_word(n, r)
        require(lookup[ideal] == word, (n, r, word))
        require(research.path_cells(word) == ideal, (n, r))
        require(research.area(word) == len(ideal) == band_area(n, r), (n, r))
        require(cd.shape_excess(word) == len(ideal & axis) == band_axis_count(n, r), (n, r))
        image = cd.rowmotion(ideal, B, below)
        require(image == band_ideal(n, (r + 1) % (2 * n)), (n, r))
        if r < 2 * n - 1:
            diagonal = diagonal_cells(n, r)
            require(len(diagonal) == diagonal_size(n, r), (n, r))
            require(len(image) - len(ideal) == len(diagonal), (n, r))
            require(image - ideal == frozenset(diagonal), (n, r))
            require(not (ideal - image), (n, r))
            outside = B - ideal
            generators = frozenset(p for p in outside if not (below[p] & outside))
            require(generators == frozenset(diagonal), (n, r))
        record = {
            "r": r,
            "word": word,
            "area": research.area(word),
            "k": cd.shape_excess(word),
            "folded_area": 2 * research.area(word) - cd.shape_excess(word),
            "diagonal_to_next": list(map(list, diagonal_cells(n, r))) if r < 2 * n - 1 else [],
        }
        band_records.append(record)
        digest_update(band_digest, record)

    root_order = canonical_root_order(n)
    ideal_chain = refined_ideal_chain(n)
    chain = refined_word_chain(n, lookup=lookup)
    require(tuple(root_order) == tuple(cell for r in range(2 * n - 1)
                                      for cell in diagonal_cells(n, r)), n)
    require([research.area(word) for word in chain] == list(range(n * n + 1)), n)
    require(all(upper in research.local_covers(lower)
                for lower, upper in zip(chain, chain[1:])), n)
    require(len(set(chain)) == n * n + 1, n)
    for r in range(2 * n):
        require(chain[band_area(n, r)] == principal_word(n, r), (n, r))
    folded_jumps = []
    for index, cell in enumerate(root_order):
        lower, upper = chain[index], chain[index + 1]
        require(research.path_cells(upper) - research.path_cells(lower) == {cell},
                (n, index, cell))
        is_axis = cell in axis
        jump = (2 * research.area(upper) - cd.shape_excess(upper)) - (
            2 * research.area(lower) - cd.shape_excess(lower))
        require(jump == (1 if is_axis else 2), (n, index, cell, jump))
        folded_jumps.append(jump)
    for r in range(2 * n - 1):
        diagonal = diagonal_cells(n, r)
        axis_members = [cell for cell in diagonal if cell in axis]
        require(len(axis_members) == (1 if r % 2 == 0 else 0), (n, r))
        if axis_members:
            require(diagonal[-1] == axis_members[0], (n, r, "axis is not last"))

    chain_digest = hashlib.sha256()
    exhaustive_count = 0
    exhaustive_folded_jump_sequences = set()
    if exhaustive:
        require(n <= 4, n)
        seen = set()
        for choice in all_refinement_choices(n):
            words = tuple(refined_word_chain(n, choice, lookup))
            require(words not in seen, (n, "merged refinement"))
            seen.add(words)
            require([research.area(word) for word in words] == list(range(n * n + 1)), n)
            require(all(upper in research.local_covers(lower)
                        for lower, upper in zip(words, words[1:])), n)
            jumps = tuple((2 * research.area(upper) - cd.shape_excess(upper)) - (
                2 * research.area(lower) - cd.shape_excess(lower))
                for lower, upper in zip(words, words[1:]))
            require(set(jumps) <= {1, 2}, (n, jumps))
            exhaustive_folded_jump_sequences.add(jumps)
            digest_update(chain_digest, words)
            exhaustive_count += 1
        require(exhaustive_count == refinement_multiplicity(n), (n, exhaustive_count))
        require(exhaustive_count == len(seen), n)
        require(len(exhaustive_folded_jump_sequences) == folded_jump_sequence_multiplicity(n),
                (n, len(exhaustive_folded_jump_sequences)))

    return {
        "n": n,
        "paths_in_ambient_set": len(paths),
        "principal_orbit_length": 2 * n,
        "principal_orbit": [record["word"] for record in band_records],
        "principal_areas": [record["area"] for record in band_records],
        "principal_axis_counts": [record["k"] for record in band_records],
        "principal_folded_areas": [record["folded_area"] for record in band_records],
        "band_rows_sha256": band_digest.hexdigest(),
        "band_rowmotion_cycles_checked": 2 * n,
        "minimal_complement_diagonal_checks": 2 * n - 1,
        "diagonal_sizes": [diagonal_size(n, r) for r in range(2 * n - 1)],
        "canonical_axis_last_chain": chain,
        "canonical_chain_saturated": True,
        "canonical_chain_areas": list(range(n * n + 1)),
        "canonical_string_parameters": {"m": 0, "L": n * n + 1, "r": 0},
        "canonical_folded_rank_jumps": folded_jumps,
        "refinement_multiplicity_formula": refinement_multiplicity(n),
        "folded_jump_sequence_multiplicity_formula": folded_jump_sequence_multiplicity(n),
        "exhaustive_refinement_orders_checked": exhaustive_count,
        "exhaustive_refinements_are_distinct": exhaustive_count == refinement_multiplicity(n)
                                               if exhaustive else None,
        "exhaustive_chains_sha256": chain_digest.hexdigest() if exhaustive else None,
        "exhaustive_folded_jump_sequence_count": len(exhaustive_folded_jump_sequences)
                                                  if exhaustive else None,
        "band_records": band_records,
    }


def representative_examples() -> dict:
    return {
        "order_two_all_refinements": [refined_word_chain(2, choice)
                                      for choice in all_refinement_choices(2)],
        "order_three_axis_last_chain": refined_word_chain(3),
        "order_three_principal_orbit": principal_orbit(3),
        "first_three_existing_principal_root_cells": [[2, 3], [1, 2], [1, 3]],
        "first_three_band_diagonal_cells_are_not_forced_into_that_order": True,
        "meaning_of_multiplicity": "alternative longest-chain realizations, not disjoint target strings",
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    verify_closed_formulas(80)
    return {
        "metadata": {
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
        },
        "band_refinement_regression": [verify_order(n, exhaustive=n <= 4)
                                       for n in range(1, max_n + 1)],
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "band_refinement_regression", "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "principal-band-refinement-round42-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    rows = saved["band_refinement_regression"]
    return {
        "n_records": len(rows),
        "principal_orbits_checked": len(rows),
        "band_rowmotion_cycles_checked": sum(row["band_rowmotion_cycles_checked"] for row in rows),
        "saturated_refinement_orders_checked": sum(row["exhaustive_refinement_orders_checked"]
                                                    for row in rows),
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
