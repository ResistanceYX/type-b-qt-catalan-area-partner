#!/usr/bin/env python3
"""Round 43: Lehmer codes of band refinements and a fixed-family obstruction.

The unique axis position in each even diagonal block of a round-42 band
refinement is a Lehmer code.  This gives a bijection between folded rank-jump
sequences and permutations, with inversion generating function [n]_t!.
Internal off-axis orders form a constant-size fibre over every code.

For n>=9, the current K_(n-3) companion-chain top is the principal-orbit word
N^(2n-4)ENEN = W_(n,2n-5), of area n^2-6.  Thus no band refinement can replace
the principal chain while every other current chain is retained.

No target coefficients or solvers are used.  Code polynomials count repeated
chain choices, not a path partition, and no area partner is claimed.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import math
from pathlib import Path

from typeb.rowmotion import band_refinement as br
from typeb.rowmotion import central_dynamics as cd
from typeb.chains import companion_sequence as companion
from typeb.core import research


Cell = tuple[int, int]


class VerificationError(ValueError):
    """An axis-code, permutation, obstruction, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def diagonal_cells(n: int, r: int) -> tuple[Cell, ...]:
    """Direct coordinates (i,i+r+1), cross-checked with round 42 in verify_order."""
    validate_order(n)
    require(type(r) is int and 0 <= r <= 2 * n - 2, (n, r))
    difference = r + 1
    count = (2 * n - 1 - difference) // 2 + 1
    cells = tuple((i, i + difference) for i in range(count))
    require(len(cells) == br.diagonal_size(n, r), (n, r, len(cells)))
    return cells


def validate_code(n: int, code) -> tuple[int, ...]:
    validate_order(n)
    code = tuple(code)
    require(len(code) == n, (n, "code length", len(code)))
    for s, value in enumerate(code):
        require(type(value) is int and 0 <= value < n - s, (n, s, value))
    return code


def choice_from_code(n: int, code) -> tuple[tuple[Cell, ...], ...]:
    """One canonical refinement for each code; the axis is inserted at code[s]."""
    code = validate_code(n, code)
    axis = cd.axis_cells(n)
    blocks = []
    for r in range(2 * n - 1):
        diagonal = diagonal_cells(n, r)
        if r % 2:
            blocks.append(diagonal)
            continue
        s = r // 2
        axis_members = [cell for cell in diagonal if cell in axis]
        require(len(axis_members) == 1, (n, r, axis_members))
        off_axis = tuple(cell for cell in diagonal if cell not in axis)
        position = code[s]
        block = off_axis[:position] + (axis_members[0],) + off_axis[position:]
        require(set(block) == set(diagonal) and len(block) == len(diagonal), (n, r))
        blocks.append(block)
    return tuple(blocks)


def axis_code_from_choice(n: int, choice) -> tuple[int, ...]:
    """Zero-based axis positions in blocks 0,2,...,2n-2."""
    validate_order(n)
    require(len(choice) == 2 * n - 1, (n, "choice length"))
    axis = cd.axis_cells(n)
    code = []
    for r, block in enumerate(choice):
        diagonal = diagonal_cells(n, r)
        require(len(block) == len(diagonal) and set(block) == set(diagonal), (n, r))
        positions = [index for index, cell in enumerate(block) if cell in axis]
        require(len(positions) == (0 if r % 2 else 1), (n, r, positions))
        if r % 2 == 0:
            code.append(positions[0])
    return validate_code(n, code)


def folded_jumps_from_choice(n: int, choice) -> tuple[int, ...]:
    """Read 1 for an axis addition and 2 for an off-axis addition."""
    validate_order(n)
    require(axis_code_from_choice(n, choice) is not None, n)
    axis = cd.axis_cells(n)
    jumps = tuple(1 if cell in axis else 2 for block in choice for cell in block)
    require(len(jumps) == n * n and jumps.count(1) == n, (n, jumps))
    return jumps


def code_from_folded_jumps(n: int, jumps) -> tuple[int, ...]:
    """Recover the axis code by parsing diagonal blocks of known sizes."""
    validate_order(n)
    jumps = tuple(jumps)
    require(len(jumps) == n * n and set(jumps) <= {1, 2}, (n, jumps))
    code = []
    offset = 0
    for r in range(2 * n - 1):
        size = br.diagonal_size(n, r)
        block = jumps[offset:offset + size]
        offset += size
        require(len(block) == size, (n, r, "short jump block"))
        if r % 2:
            require(set(block) == {2}, (n, r, block))
        else:
            require(block.count(1) == 1 and block.count(2) == size - 1, (n, r, block))
            code.append(block.index(1))
    require(offset == n * n, (n, offset))
    return validate_code(n, code)


def permutation_from_code(code) -> tuple[int, ...]:
    """Standard available-list decoding of a zero-based Lehmer code."""
    code = tuple(code)
    n = len(code)
    require(n >= 1, "empty code")
    validate_code(n, code)
    available = list(range(1, n + 1))
    permutation = []
    for value in code:
        require(value < len(available), (code, value, len(available)))
        permutation.append(available.pop(value))
    return tuple(permutation)


def code_from_permutation(permutation) -> tuple[int, ...]:
    permutation = tuple(permutation)
    n = len(permutation)
    require(n >= 1 and set(permutation) == set(range(1, n + 1)), permutation)
    code = tuple(sum(permutation[j] < permutation[i] for j in range(i + 1, n))
                 for i in range(n))
    return validate_code(n, code)


def inversion_count(permutation) -> int:
    permutation = tuple(permutation)
    n = len(permutation)
    require(n >= 1 and set(permutation) == set(range(1, n + 1)), permutation)
    return sum(permutation[i] > permutation[j]
               for i in range(n) for j in range(i + 1, n))


def code_fibre_multiplicity(n: int) -> int:
    """Off-axis orders over a fixed code: prod_{h=1}^{n-1}(h!)^2."""
    validate_order(n)
    return math.prod(math.factorial(h) ** 2 for h in range(1, n))


def q_factorial_coefficients(n: int) -> list[int]:
    """Coefficients of prod_{m=1}^n (1+t+...+t^(m-1))."""
    validate_order(n)
    coefficients = [1]
    for m in range(1, n + 1):
        updated = [0] * (len(coefficients) + m - 1)
        for exponent, coefficient in enumerate(coefficients):
            for j in range(m):
                updated[exponent + j] += coefficient
        coefficients = updated
    require(sum(coefficients) == math.factorial(n), n)
    return coefficients


def companion_obstruction(n: int, actual_chain: bool = False) -> dict:
    """The forced K_(n-3) top shared by every band refinement, for n>=9."""
    validate_order(n)
    require(n >= 9, n)
    q = n - 3
    word = "N" * (2 * n - 4) + "ENEN"
    require(companion.companion_top(q, n) == word, (n, "companion top formula"))
    require(br.principal_word(n, 2 * n - 5) == word, (n, "principal orbit formula"))
    require(research.area(word) == n * n - 6, (n, research.area(word)))
    require(cd.shape_excess(word) == n - 2, (n, "axis count"))
    m, length, center = companion.companion_parameters(q, n)
    require((m, length, center) == (2, n * n - 7, 2), (n, m, length, center))
    require(m + length - 1 == n * n - 6, (n, "top area"))
    if actual_chain:
        chain = companion.canonical_companion_chain(q, n)
        require(chain[-1] == word and word in chain, (n, "actual companion chain top"))
    return {
        "n": n,
        "q": q,
        "current_chain_name": f"K{q}",
        "word": word,
        "principal_band_index": 2 * n - 5,
        "area": n * n - 6,
        "axis_count": n - 2,
        "companion_parameters": {"m": m, "L": length, "r": center},
        "every_band_refinement_contains_word": True,
        "fixed_other_current_chains_obstructed": True,
        "reallocation_or_other_chain_families_excluded": False,
    }


def verify_closed_formulas(max_n: int = 80) -> None:
    require(type(max_n) is int and 1 <= max_n <= 80, max_n)
    previous_fibre = None
    for n in range(1, max_n + 1):
        fibre = code_fibre_multiplicity(n)
        require(math.factorial(n) * fibre == br.refinement_multiplicity(n), n)
        require(br.folded_jump_sequence_multiplicity(n) == math.factorial(n), n)
        if previous_fibre is not None:
            require(fibre == previous_fibre * math.factorial(n - 1) ** 2, n)
        previous_fibre = fibre
        coefficients = q_factorial_coefficients(n)
        require(len(coefficients) == n * (n - 1) // 2 + 1, n)
        require(coefficients == coefficients[::-1], n)
        require(coefficients[0] == coefficients[-1] == 1, n)
        first = choice_from_code(n, (0,) * n)
        last = choice_from_code(n, tuple(n - s - 1 for s in range(n)))
        require(axis_code_from_choice(n, first) == (0,) * n, n)
        require(axis_code_from_choice(n, last) == tuple(n - s - 1 for s in range(n)), n)
        require(permutation_from_code(axis_code_from_choice(n, first)) == tuple(range(1, n + 1)), n)
        require(permutation_from_code(axis_code_from_choice(n, last)) == tuple(range(n, 0, -1)), n)
        require(inversion_count(permutation_from_code(axis_code_from_choice(n, last)))
                == n * (n - 1) // 2, n)
        require(code_from_folded_jumps(n, folded_jumps_from_choice(n, first)) == (0,) * n, n)
    for n in range(9, max_n + 1):
        record = companion_obstruction(n)
        require(record["area"] == n * n - 6 and record["axis_count"] == n - 2, n)


def permutation_histogram(n: int) -> tuple[collections.Counter, int]:
    counter = collections.Counter()
    checked = 0
    for permutation in itertools.permutations(range(1, n + 1)):
        code = code_from_permutation(permutation)
        require(permutation_from_code(code) == permutation, (n, permutation))
        inversions = inversion_count(permutation)
        require(inversions == sum(code), (n, permutation, code))
        counter[inversions] += 1
        checked += 1
    require(checked == math.factorial(n), n)
    expected = q_factorial_coefficients(n)
    require([counter[i] for i in range(len(expected))] == expected, n)
    return counter, checked


def exhaustive_code_regression(n: int) -> dict:
    """Exhaust all diagonal orders only for n<=4."""
    validate_order(n)
    require(n <= 4, n)
    record_digest = hashlib.sha256()
    root_orders = set()
    jump_sequences = set()
    fibres = collections.defaultdict(int)
    chain_inversions = collections.Counter()
    checked = 0
    for choice in br.all_refinement_choices(n):
        code = axis_code_from_choice(n, choice)
        permutation = permutation_from_code(code)
        require(code_from_permutation(permutation) == code, (n, code))
        inversions = inversion_count(permutation)
        require(inversions == sum(code), (n, code))
        jumps = folded_jumps_from_choice(n, choice)
        require(code_from_folded_jumps(n, jumps) == code, (n, code))
        chain = br.refined_ideal_chain(n, choice)
        require([len(ideal) for ideal in chain] == list(range(n * n + 1)), n)
        actual_jumps = tuple(1 if cell in cd.axis_cells(n) else 2
                             for block in choice for cell in block)
        require(actual_jumps == jumps, n)
        root_order = tuple(cell for block in choice for cell in block)
        require(root_order not in root_orders, (n, "merged root order"))
        root_orders.add(root_order)
        jump_sequences.add(jumps)
        fibres[code] += 1
        chain_inversions[inversions] += 1
        record = {
            "code": list(code),
            "permutation": list(permutation),
            "inversions": inversions,
            "jumps": list(jumps),
        }
        digest_update(record_digest, record)
        checked += 1
    expected_fibre = code_fibre_multiplicity(n)
    require(set(fibres.values()) == {expected_fibre}, (n, fibres))
    require(len(fibres) == math.factorial(n), n)
    require(checked == len(root_orders) == br.refinement_multiplicity(n), n)
    require(len(jump_sequences) == math.factorial(n), n)
    expected = q_factorial_coefficients(n)
    require([chain_inversions[i] for i in range(len(expected))]
            == [expected_fibre * value for value in expected], n)
    return {
        "refinements_checked": checked,
        "distinct_root_orders": len(root_orders),
        "distinct_folded_jump_sequences": len(jump_sequences),
        "code_fibres": [
            {"code": list(code), "count": fibres[code]}
            for code in sorted(fibres)
        ],
        "refinement_inversion_histogram": [chain_inversions[i] for i in range(len(expected))],
        "records_sha256": record_digest.hexdigest(),
        "all_chains_saturated": True,
        "all_code_fibres_have_expected_size": True,
    }


def verify_order(n: int, exhaustive: bool = False) -> dict:
    validate_order(n)
    for r in range(2 * n - 1):
        require(diagonal_cells(n, r) == br.diagonal_cells(n, r), (n, r, "diagonal coordinates"))
    histogram, permutations_checked = permutation_histogram(n)
    coefficients = q_factorial_coefficients(n)
    require([histogram[i] for i in range(len(coefficients))] == coefficients, n)
    first_code = (0,) * n
    last_code = tuple(n - s - 1 for s in range(n))
    return {
        "n": n,
        "diagonal_sizes": [br.diagonal_size(n, r) for r in range(2 * n - 1)],
        "axis_code_count": math.factorial(n),
        "code_fibre_multiplicity": code_fibre_multiplicity(n),
        "q_factorial_coefficients": coefficients,
        "permutation_inversion_histogram": [histogram[i] for i in range(len(coefficients))],
        "permutations_checked": permutations_checked,
        "axis_first": {
            "code": list(first_code),
            "permutation": list(permutation_from_code(first_code)),
            "inversions": 0,
        },
        "axis_last": {
            "code": list(last_code),
            "permutation": list(permutation_from_code(last_code)),
            "inversions": n * (n - 1) // 2,
        },
        "exhaustive_refinement_regression": exhaustive_code_regression(n) if exhaustive else None,
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    verify_closed_formulas(80)
    return {
        "metadata": {
            "witness_kind": "axis-lehmer-round43-v1",
            "round": 43,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §48",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependencies": [
                "research.py", "central_dynamics.py", "band_refinement.py",
                "companion_sequence.py",
            ],
            "closed_formulas_checked_through_order": 80,
            "exhaustive_refinement_orders": list(range(1, 5)),
            "permutation_orders": list(range(1, max_n + 1)),
            "companion_top_formula_orders": list(range(9, 81)),
            "actual_companion_chain_tops_are_checked_in_unit_tests": True,
            "lehmer_code_and_permutation_inversion_formula_are_standard": True,
            "new_transport_is_axis_position_to_code": True,
            "code_polynomial_is_path_partition": False,
            "repeated_path_vertices_counted_with_chain_multiplicity": True,
            "fixed_current_family_obstruction_only": True,
            "reallocation_or_other_families_excluded": False,
            "new_chains_added_to_official_family": 0,
            "current_chain_family_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
        },
        "axis_code_regression": [verify_order(n, exhaustive=n <= 4)
                                 for n in range(1, max_n + 1)],
        "companion_obstruction_examples": [companion_obstruction(n, actual_chain=n <= 16)
                                           for n in range(9, 17)],
    }


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "axis_code_regression", "companion_obstruction_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "axis-lehmer-round43-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    rows = saved["axis_code_regression"]
    return {
        "n_records": len(rows),
        "permutations_checked": sum(row["permutations_checked"] for row in rows),
        "refinements_checked": sum(
            row["exhaustive_refinement_regression"]["refinements_checked"]
            for row in rows if row["exhaustive_refinement_regression"] is not None
        ),
        "companion_obstruction_examples": len(saved["companion_obstruction_examples"]),
        "companion_closed_formulas_checked_through_order": 80,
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
