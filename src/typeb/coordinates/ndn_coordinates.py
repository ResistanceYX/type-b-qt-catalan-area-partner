#!/usr/bin/env python3
"""Arbitrary-E N-block areas, NDN root coordinates and parameter steps.

The general results are proved in 成果.md §32.  This module supplies explicit
formulas and finite regressions, not a new chain family, a complete decomposition
or a natural area partner.  It reads no target coefficients and calls no solver.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path
from typing import Iterable, Iterator, Sequence

from typeb.chains import five_chains
from typeb.core import research


class VerificationError(ValueError):
    """An explicit coordinate or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def _blocks(a: Sequence[int]) -> tuple[int, ...]:
    require(isinstance(a, (tuple, list)) and a, f"N-block signature must be nonempty: {a!r}")
    require(all(type(value) is int and value >= 0 for value in a),
            f"N-block entries must be nonnegative integers: {a!r}")
    return tuple(a)


def signature_order(a: Sequence[int]) -> int:
    a = _blocks(a)
    e = len(a) - 1
    twice_n = sum(a) + e
    require(twice_n % 2 == 0 and twice_n > 0, f"Signature has no positive order: {a!r}")
    n = twice_n // 2
    require(e <= n, f"Too many E steps for order {n}: {a!r}")
    return n


def signature(word: str) -> tuple[int, ...]:
    """Return [a_0,...,a_e]_e for a legal Type B path."""
    require(isinstance(word, str) and word and set(word) <= {"N", "E"},
            f"Not an N/E word: {word!r}")
    blocks = tuple(len(part) for part in word.split("E"))
    require(word_from_signature(blocks) == word, f"Illegal Type B path: {word!r}")
    return blocks


def word_from_signature(a: Sequence[int]) -> str:
    a = _blocks(a)
    n = signature_order(a)
    e = len(a) - 1
    require(sum(a) == 2 * n - e, f"Wrong total N count at order {n}: {a!r}")
    for j in range(1, e + 1):
        require(sum(a[:j]) >= j, f"The E step {j} crosses y=x: {a!r}")
    return "E".join("N" * value for value in a)


def area_from_signature(n: int, a: Sequence[int]) -> int:
    """n^2-binomial(e+1,2)-sum_i i*a_i, for every legal signature."""
    a = _blocks(a)
    require(type(n) is int and n == signature_order(a), (n, a))
    word_from_signature(a)
    e = len(a) - 1
    return n * n - math.comb(e + 1, 2) - sum(i * a[i] for i in range(1, e + 1))


def stable_endpoint_weight(e: int, m: int, r: int) -> int:
    require(type(e) is int and e >= 0 and type(m) is int and type(r) is int,
            (e, m, r))
    return 2 * r + m - math.comb(e + 1, 2)


def stable_endpoint_equation(a: Sequence[int], m: int, r: int) -> bool:
    """Algebraic top-area test only; this never asserts chain existence."""
    a = _blocks(a)
    word_from_signature(a)
    e = len(a) - 1
    return sum(i * a[i] for i in range(1, e + 1)) == stable_endpoint_weight(e, m, r)


def area_lattice_rank(e: int) -> int:
    require(type(e) is int and e >= 0, e)
    return max(e - 1, 0)


def area_preserving_difference(left: Sequence[int], right: Sequence[int]) -> tuple[int, ...]:
    """Return left-right and check the two area-preserving lattice equations."""
    left, right = _blocks(left), _blocks(right)
    require(len(left) == len(right) and signature_order(left) == signature_order(right),
            (left, right))
    delta = tuple(x - y for x, y in zip(left, right))
    require(sum(delta) == 0 and sum(i * delta[i] for i in range(1, len(left))) == 0,
            f"Not an area-preserving difference: {left!r}, {right!r}")
    require(area_from_signature(signature_order(left), left)
            == area_from_signature(signature_order(right), right), (left, right))
    return delta


def validate_ndn_signature(n: int, a: Sequence[int]) -> tuple[int, ...]:
    """Validate upper=N*T*N where T is a legal order-(n-1) path with e>=1 E's."""
    a = _blocks(a)
    require(type(n) is int and n >= 2 and len(a) >= 2, (n, a))
    e = len(a) - 1
    require(signature_order(a) == n and sum(a) == 2 * n - e, (n, a))
    require(a[0] >= 2 and a[-1] >= 1, (n, a))
    for j in range(1, e + 1):
        require(sum(a[:j]) >= j + 1, f"Old path fails before E {j}: {(n, a)!r}")
    old = (a[0] - 1,) + a[1:-1] + (a[-1] - 1,)
    require(signature_order(old) == n - 1, (n, a, old))
    word_from_signature(old)
    return a


def ndn_endpoints(n: int, a: Sequence[int]) -> tuple[str, str]:
    a = validate_ndn_signature(n, a)
    old = (a[0] - 1,) + a[1:-1] + (a[-1] - 1,)
    old_word = word_from_signature(old)
    lower, upper = "NE" + old_word, "N" + old_word + "N"
    require(signature(upper) == tuple(a), (n, a, upper))
    return lower, upper


def root_rows(n: int, a: Sequence[int]) -> tuple[list[tuple[int, int]], ...]:
    """The e+1 chains in the root difference upper minus lower."""
    a = validate_ndn_signature(n, a)
    e = len(a) - 1
    prefix = list(itertools.accumulate(a))
    rows = [[(0, j) for j in range(1, a[0])]]
    for row in range(1, e + 1):
        rows.append([(row, j) for j in range(prefix[row - 1], prefix[row])])
    require(sum(map(len, rows)) == 2 * n - e - 1, (n, a, rows))
    return tuple(rows)


def roots(n: int, a: Sequence[int]) -> list[tuple[int, int]]:
    return [cell for row in root_rows(n, a) for cell in row]


def _rows_from_signature(a: Sequence[int]) -> tuple[list[tuple[int, int]], ...]:
    return root_rows(signature_order(a), a)


def root_count_word(a: Sequence[int], counts: Sequence[int]) -> str:
    """Unique word after x_r roots have been taken from each root row.

    While the last row is incomplete there are e+1 E's and e+2 N blocks.  Its
    final root is the terminal E->N move, so the last two blocks then merge.
    """
    a = _blocks(a)
    validate_ndn_signature(signature_order(a), a)
    e = len(a) - 1
    require(isinstance(counts, (tuple, list)) and len(counts) == e + 1,
            (a, counts))
    x = tuple(counts)
    require(all(type(value) is int for value in x), (a, counts))
    require(0 <= x[0] < a[0] and all(0 <= x[i] <= a[i] for i in range(1, e + 1)),
            (a, counts))
    oldblocks = (a[0] - 1,) + a[1:-1]
    if x[e] < a[e]:
        blocks = [1 + x[0]]
        blocks += [oldblocks[i - 1] - x[i - 1] + x[i] for i in range(1, e + 1)]
        blocks += [a[e] - 1 - x[e]]
    else:
        blocks = [1 + x[0]]
        blocks += [oldblocks[i - 1] - x[i - 1] + x[i] for i in range(1, e)]
        blocks += [oldblocks[e - 1] - x[e - 1] + a[e]]
    require(min(blocks) >= 0, (a, counts, blocks))
    return "E".join("N" * value for value in blocks)


def row_block_order(
    a: Sequence[int], row_permutation: Sequence[int], force_first: bool = True
) -> list[tuple[int, int]]:
    """Concatenate root rows, optionally pulling (0,1) to the front."""
    rows = _rows_from_signature(a)
    permutation = tuple(row_permutation)
    require(sorted(permutation) == list(range(len(rows))), (a, row_permutation))
    first = (0, 1)
    require(not force_first or first in rows[0], (a, row_permutation))
    order = [cell for row in permutation for cell in rows[row]
             if not (force_first and cell == first)]
    return ([first] if force_first else []) + order


def round_robin_order(a: Sequence[int], reverse: bool = False) -> list[tuple[int, int]]:
    """A deterministic non-block shuffle used only for finite regression."""
    rows = _rows_from_signature(a)
    row_order = list(range(len(rows)))
    if reverse:
        row_order.reverse()
    indices = [0] * len(rows)
    order = []
    while len(order) < sum(map(len, rows)):
        for row in row_order:
            if indices[row] < len(rows[row]):
                order.append(rows[row][indices[row]])
                indices[row] += 1
    return order


def deterministic_shuffles(a: Sequence[int]) -> tuple[list[tuple[int, int]], ...]:
    """Four fixed checks; duplicates for small signatures are not claimed distinct."""
    rows = range(len(a))
    return (
        row_block_order(a, tuple(rows), force_first=False),
        row_block_order(a, tuple(reversed(rows)), force_first=False),
        round_robin_order(a, reverse=False),
        round_robin_order(a, reverse=True),
    )


def all_row_shuffles(a: Sequence[int]) -> Iterator[list[tuple[int, int]]]:
    """Generate every linear extension, with rows and intra-row order fixed."""
    rows = _rows_from_signature(a)
    lengths = tuple(map(len, rows))
    counts = [0] * len(rows)
    order: list[tuple[int, int]] = []

    def visit() -> Iterator[list[tuple[int, int]]]:
        if len(order) == sum(lengths):
            yield list(order)
            return
        for row, size in enumerate(lengths):
            if counts[row] == size:
                continue
            order.append(rows[row][counts[row]])
            counts[row] += 1
            yield from visit()
            counts[row] -= 1
            order.pop()

    yield from visit()


def linear_extension_count(a: Sequence[int], first_nn: bool = False) -> int:
    rows = _rows_from_signature(a)
    sizes = [len(row) for row in rows]
    total = sum(sizes)
    if first_nn:
        require(sizes[0] >= 1, (a, sizes))
        sizes[0] -= 1
        total -= 1
    return math.factorial(total) // math.prod(math.factorial(size) for size in sizes)


def admissible_signatures(max_n: int = 9) -> list[tuple[int, tuple[int, ...]]]:
    """Enumerate NDN tops from old legal paths; used only in finite regressions."""
    require(type(max_n) is int and max_n >= 2, max_n)
    result = []
    for n in range(2, max_n + 1):
        for old in research.enumerate_paths(n - 1):
            old_blocks = signature(old)
            if len(old_blocks) == 1:
                continue
            a = (old_blocks[0] + 1,) + old_blocks[1:-1] + (old_blocks[-1] + 1,)
            validate_ndn_signature(n, a)
            result.append((n, a))
    return result


def ndn_parameter_step(n: int, e: int, m: int, length: int, r: int) -> dict:
    """Parameters after an NDN interval at new order n, with fixed old E count e."""
    require(all(type(value) is int for value in (n, e, m, length, r)), (n, e, m, length, r))
    require(n >= 2 and 1 <= e <= n - 1 and m >= 0 and length >= 1 and r >= 0,
            (n, e, m, length, r))
    old_length = (n - 1) ** 2 + 1 - 2 * r - 2 * m
    require(old_length == length, (n, e, m, length, r, old_length))
    span = 2 * n - e - 1
    new_r = Fraction(2 * r + e, 2)
    new_length = length + span
    require(new_length == n * n + 1 - 2 * new_r - 2 * m,
            (n, e, m, length, r, new_length, new_r))
    return {
        "m_new": m,
        "L_new": new_length,
        "r_new": new_r,
        "k_new": Fraction(m + r) + Fraction(e, 2),
        "area_span": span,
        "integer_r": new_r.denominator == 1,
        "odd_e_half_integer_obstruction": bool(e % 2),
    }


def _hash_words(digest: "hashlib._Hash", word: str) -> None:
    digest.update(word.encode("ascii"))
    digest.update(b"\0")


def _verify_extension(
    n: int,
    a: Sequence[int],
    order: Sequence[tuple[int, int]],
    digest: "hashlib._Hash | None" = None,
) -> int:
    """Replay local covers and compare every state with root_count_word."""
    lower, upper = ndn_endpoints(n, a)
    rows = root_rows(n, a)
    expected = [cell for row in rows for cell in row]
    require(len(order) == len(expected) and set(order) == set(expected), (n, a, order))
    counts = [0] * len(rows)
    current = lower
    current_cells = research.path_cells(current)
    require(root_count_word(a, counts) == current, (n, a, counts, current))
    areas = [research.area(current)]
    if digest is not None:
        _hash_words(digest, current)
    for root in order:
        row = root[0]
        require(0 <= row < len(rows) and counts[row] < len(rows[row])
                and root == rows[row][counts[row]], (n, a, counts, root))
        candidates = []
        for cover in research.local_covers(current):
            if research.path_cells(cover) - current_cells == {root}:
                candidates.append(cover)
        require(len(candidates) == 1, (n, a, current, root, candidates))
        current = candidates[0]
        current_cells = research.path_cells(current)
        counts[row] += 1
        predicted = root_count_word(a, counts)
        require(current == predicted, (n, a, counts, current, predicted))
        areas.append(research.area(current))
        if digest is not None:
            _hash_words(digest, current)
    require(current == upper, (n, a, current, upper))
    require(areas == list(range(areas[0], areas[0] + len(areas))), (n, a, areas))
    require(areas[-1] - areas[0] == 2 * n - (len(a) - 1) - 1, (n, a, areas))
    return len(areas)


def verify_area(max_n: int = 9) -> list[dict]:
    require(type(max_n) is int and max_n >= 1, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = research.enumerate_paths(n)
        two_e = 0
        for word in paths:
            a = signature(word)
            actual = research.area(word)
            require(actual == area_from_signature(n, a), (n, word, a, actual))
            if len(a) == 3:
                two_e += 1
                require(actual == n * n - 3 - a[1] - 2 * a[2], (n, word, a, actual))
        require(len(paths) == math.comb(2 * n, n), (n, len(paths)))
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "two_E_specializations_checked": two_e,
            "area_formula_matches": True,
            "finite_regression_not_general_proof": True,
        })
    return reports


def verify_ndn(max_n: int = 9) -> list[dict]:
    """Check every top through max_n with four deterministic interleavings."""
    require(type(max_n) is int and max_n >= 3, max_n)
    by_order = {n: [] for n in range(3, max_n + 1)}
    for n, a in admissible_signatures(max_n):
        if n >= 3:
            by_order[n].append(a)
    reports = []
    for n, signatures in by_order.items():
        top_digest = hashlib.sha256()
        row_digest = hashlib.sha256()
        word_digest = hashlib.sha256()
        states = 0
        shuffles = 0
        roots_checked = 0
        for a in signatures:
            lower, upper = ndn_endpoints(n, a)
            rows = root_rows(n, a)
            difference = research.path_cells(upper) - research.path_cells(lower)
            require(difference == set(roots(n, a)), (n, a, difference, rows))
            require([len(row) for row in rows] == [a[0] - 1] + list(a[1:]),
                    (n, a, rows))
            top_digest.update(json.dumps(list(a), separators=(",", ":")).encode("ascii"))
            top_digest.update(b"\0")
            row_digest.update(json.dumps(rows, separators=(",", ":")).encode("ascii"))
            row_digest.update(b"\0")
            roots_checked += len(difference)
            for order in deterministic_shuffles(a):
                states += _verify_extension(n, a, order, word_digest)
                shuffles += 1
            forced = row_block_order(a, tuple(range(len(a))), force_first=True)
            require(forced[0] == (0, 1) and len(forced) == len(difference), (n, a))
        reports.append({
            "n": n,
            "tops_checked": len(signatures),
            "roots_checked": roots_checked,
            "deterministic_shuffles_checked": shuffles,
            "root_count_states_checked": states,
            "top_signatures_sha256": top_digest.hexdigest(),
            "root_rows_sha256": row_digest.hexdigest(),
            "coordinate_words_sha256": word_digest.hexdigest(),
            "root_difference_and_local_covers_match": True,
            "root_count_formula_matches": True,
            "finite_regression_not_general_proof": True,
        })
    if max_n >= 9:
        require(sum(row["tops_checked"] for row in reports) == 17567, reports)
    return reports


def verify_exhaustive(max_n: int = 6) -> list[dict]:
    """Exhaust all row shuffles through max_n; the theorem itself is general."""
    require(type(max_n) is int and 3 <= max_n <= 6, max_n)
    by_order = {n: [] for n in range(3, max_n + 1)}
    for n, a in admissible_signatures(max_n):
        if n >= 3:
            by_order[n].append(a)
    reports = []
    for n, signatures in by_order.items():
        digest = hashlib.sha256()
        extensions = 0
        first_nn = 0
        states = 0
        for a in signatures:
            per_top = 0
            per_top_first = 0
            for order in all_row_shuffles(a):
                per_top += 1
                if order[0] == (0, 1):
                    per_top_first += 1
                states += _verify_extension(n, a, order, digest)
            require(per_top == linear_extension_count(a), (n, a, per_top))
            require(per_top_first == linear_extension_count(a, first_nn=True),
                    (n, a, per_top_first))
            extensions += per_top
            first_nn += per_top_first
        reports.append({
            "n": n,
            "tops_checked": len(signatures),
            "linear_extensions_exhausted": extensions,
            "first_NN_linear_extensions_exhausted": first_nn,
            "root_count_states_checked": states,
            "coordinate_words_sha256": digest.hexdigest(),
            "multinomial_counts_match": True,
            "all_interleavings_saturated": True,
            "finite_regression_not_general_proof": True,
        })
    if max_n == 6:
        expected = {
            3: (5, 23, 106),
            4: (19, 301, 1804),
            5: (69, 5275, 38733),
            6: (251, 119395, 1039322),
        }
        for row in reports:
            require((row["tops_checked"], row["linear_extensions_exhausted"],
                     row["root_count_states_checked"]) == expected[row["n"]], row)
        require(sum(row["linear_extensions_exhausted"] for row in reports) == 124994,
                reports)
        require(sum(row["root_count_states_checked"] for row in reports) == 1079965,
                reports)
    return reports


def verify_parameter_steps(max_n: int = 30) -> list[dict]:
    require(type(max_n) is int and max_n >= 3, max_n)
    reports = []
    for n in range(3, max_n + 1):
        even = odd = 0
        for e in range(1, n):
            for m in range(5):
                for r in range(9):
                    length = (n - 1) ** 2 + 1 - 2 * r - 2 * m
                    if length < 1:
                        continue
                    step = ndn_parameter_step(n, e, m, length, r)
                    require(step["m_new"] == m and step["L_new"] == length + 2 * n - e - 1,
                            (n, e, m, length, r, step))
                    require(step["r_new"] == Fraction(r) + Fraction(e, 2),
                            (n, e, m, length, r, step))
                    require(step["integer_r"] == (e % 2 == 0), (n, e, step))
                    if e % 2:
                        odd += 1
                        require(step["r_new"].denominator == 2
                                and step["k_new"].denominator == 2, (n, e, step))
                    else:
                        even += 1
        reports.append({
            "n": n,
            "even_E_steps_checked": even,
            "odd_E_steps_checked": odd,
            "integer_r_exactly_for_even_E": True,
            "scope": "successive fixed-E NDN lifting with unchanged m",
        })
    return reports


def representative_coordinates() -> list[dict]:
    """Small explicit records, including the corrected omitted-block example."""
    samples = [
        (2, (2, 1), [(0, 0), (0, 1), (1, 1)]),
        (3, (2, 1, 1), [(0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 1)]),
        (4, (2, 1, 1, 1), [(0, 0, 0, 0), (1, 0, 0, 0), (1, 1, 1, 0), (1, 1, 1, 1)]),
    ]
    result = []
    for n, a, states in samples:
        lower, upper = ndn_endpoints(n, a)
        records = []
        for counts in states:
            word = root_count_word(a, counts)
            require(signature_order(signature(word)) == n
                    and area_from_signature(n, signature(word)) == research.area(word),
                    (n, a, counts, word))
            records.append({"counts": list(counts), "word": word,
                            "area": research.area(word)})
        result.append({
            "n": n,
            "signature": list(a),
            "lower": lower,
            "upper": upper,
            "root_rows": [[list(cell) for cell in row] for row in root_rows(n, a)],
            "linear_extensions": linear_extension_count(a),
            "first_NN_linear_extensions": linear_extension_count(a, first_nn=True),
            "states": records,
        })
    require(result[1]["states"][1]["word"] == "NNEENE", result[1])
    return result


def build_analysis(
    max_n: int = 9, exhaustive_max_n: int = 6, parameter_max_n: int = 30
) -> dict:
    require(max_n >= 3 and 3 <= exhaustive_max_n <= 6 and parameter_max_n >= 3,
            (max_n, exhaustive_max_n, parameter_max_n))
    return {
        "metadata": {
            "witness_kind": "arbitrary_E_NDN_coordinates",
            "round": 28,
            "updated_on": "2026-11-29",
            "construction_reads_target_coefficients": False,
            "solver_used": False,
            "general_results": [
                "For every legal N-block signature, area=n^2-binomial(e+1,2)-sum_i i*a_i.",
                "Stable endpoint screening is sum_i i*a_i=2r+m-binomial(e+1,2).",
                "Area-preserving signature differences form a rank-(e-1) lattice for e>=1.",
                "Every NDN root difference is e+1 explicit chains, pairwise incomparable across rows.",
                "Every row shuffle is saturated and has the exact multinomial linear-extension count.",
                "Root counts determine one explicit word, including the terminal block-merge branch.",
                "Successive fixed-E NDN lifting with integral r requires even e.",
            ],
            "ranges": {
                "area_max_n": max_n,
                "NDN_max_n": max_n,
                "exhaustive_max_n": exhaustive_max_n,
                "parameter_max_n": parameter_max_n,
            },
            "finite_regressions_are_not_general_proofs": True,
            "new_chains_added": 0,
            "chain_count_or_coverage_changed": False,
            "stable_endpoint_test_proves_chain_existence": False,
            "odd_E_obstruction_excludes_other_recurrences": False,
            "complete_stable_zone": False,
            "complete_path_decomposition": False,
            "natural_area_partner_found": False,
            "evidence_boundary": (
                "General formulas and root-poset statements are proved in the documentation. "
                "Path enumeration and exhaustive shuffles are finite regressions only. The stable "
                "endpoint equation is a parameter screen, not an existence theorem. The parity "
                "obstruction concerns only successive fixed-E NDN lifting with unchanged m and "
                "integral old/new r; it does not exclude isolated odd-E chains or other recurrences."
            ),
        },
        "area_regression": verify_area(max_n),
        "NDN_regression": verify_ndn(max_n),
        "exhaustive_shuffle_regression": verify_exhaustive(exhaustive_max_n),
        "parameter_regression": verify_parameter_steps(parameter_max_n),
        "representative_coordinates": representative_coordinates(),
    }


def verify_witness(path: str | Path) -> dict:
    """Project-side deterministic rebuild; the separate read-only checker is independent."""
    path = Path(path)
    raw = json.loads(path.read_text(encoding="utf-8"))
    require(isinstance(raw, dict) and isinstance(raw.get("metadata"), dict), path)
    metadata = raw["metadata"]
    require(metadata.get("witness_kind") == "arbitrary_E_NDN_coordinates", path)
    ranges = metadata.get("ranges", {})
    rebuilt = build_analysis(
        ranges.get("area_max_n"), ranges.get("exhaustive_max_n"),
        ranges.get("parameter_max_n"),
    )
    require(raw == rebuilt, f"Witness differs from deterministic rebuild: {path}")
    return {
        "area_paths_checked": sum(row["paths_checked"] for row in raw["area_regression"]),
        "NDN_tops_checked": sum(row["tops_checked"] for row in raw["NDN_regression"]),
        "deterministic_shuffles_checked": sum(
            row["deterministic_shuffles_checked"] for row in raw["NDN_regression"]),
        "exhaustive_linear_extensions_checked": sum(
            row["linear_extensions_exhausted"] for row in raw["exhaustive_shuffle_regression"]),
        "exhaustive_states_checked": sum(
            row["root_count_states_checked"] for row in raw["exhaustive_shuffle_regression"]),
        "new_chains_added": 0,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main() -> None:
    if not __debug__:
        raise RuntimeError("Do not use python -O: construction checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        help="new JSON output; existing files require explicit --force")
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--max-n", type=int, default=9)
    parser.add_argument("--exhaustive-max-n", type=int, default=6)
    parser.add_argument("--parameter-max-n", type=int, default=30)
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    if args.output is None:
        parser.error("regeneration requires --output; read-only use: --verify WITNESS")
    output = args.output.expanduser().resolve()
    if output.exists() and not args.force:
        parser.error(f"refusing to overwrite existing file without --force: {output}")
    result = build_analysis(args.max_n, args.exhaustive_max_n, args.parameter_max_n)
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "output": str(output),
        "area_paths_checked": sum(row["paths_checked"] for row in result["area_regression"]),
        "NDN_tops_checked": sum(row["tops_checked"] for row in result["NDN_regression"]),
        "deterministic_shuffles_checked": sum(
            row["deterministic_shuffles_checked"] for row in result["NDN_regression"]),
        "exhaustive_linear_extensions_checked": sum(
            row["linear_extensions_exhausted"] for row in result["exhaustive_shuffle_regression"]),
        "exhaustive_states_checked": sum(
            row["root_count_states_checked"] for row in result["exhaustive_shuffle_regression"]),
        "new_chains_added": 0,
        "coverage_changed": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()