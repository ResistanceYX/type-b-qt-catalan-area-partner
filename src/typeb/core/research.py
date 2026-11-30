#!/usr/bin/env python3
"""Reproducible experiments for the Type B q,t-Catalan area partner problem.

A successful exact cover is only a target-guided witness. It is not, by itself,
a natural statistic or a proof for general n.
"""

from __future__ import annotations

import argparse
import collections
import json
import math
import time
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


class VerificationError(ValueError):
    """A saved witness failed an explicit public verification check."""


def require(condition: bool, message: object) -> None:
    """Raise even under ``python -O``; reserved for public witness checks."""
    if not condition:
        raise VerificationError(message)


def enumerate_paths(n: int) -> list[str]:
    out: list[str] = []

    def visit(x: int, y: int, prefix: str) -> None:
        if len(prefix) == 2 * n:
            out.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")

    visit(0, 0, "")
    return out


def area_word(word: str) -> tuple[int, ...]:
    n = len(word) // 2
    x = y = 0
    values = []
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            values.append(capacity - x)
            y += 1
        else:
            x += 1
    return tuple(values)


def area(word: str) -> int:
    return sum(area_word(word))


def path_cells(word: str) -> frozenset[tuple[int, int]]:
    """Return the area cells as a root-ideal encoding of the path."""
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            for i in range(x, capacity):
                cells.add((i, y))
            y += 1
        else:
            x += 1
    return frozenset(cells)


def root_poset_cells(n: int) -> frozenset[tuple[int, int]]:
    return frozenset(
        (i, j)
        for i in range(2 * n)
        for j in range(2 * n)
        if i < j and i + j <= 2 * n - 1
    )


def load_targets(path: str | Path) -> dict[int, collections.Counter]:
    raw = json.loads(Path(path).read_text())
    return {
        int(case["n"]): collections.Counter(
            {(int(a), int(s)): int(coefficient) for a, s, coefficient in case["terms"]}
        )
        for case in raw["cases"]
    }


def sl2_decompose(target: collections.Counter) -> list[tuple[int, int]]:
    """Return (m,L) for the unique decomposition into (qt)^m [L]_{q,t}."""
    remaining = collections.Counter(target)
    strings = []
    while +remaining:
        remaining += collections.Counter()  # discard zero and negative entries
        amax = max(a for (a, _), coefficient in remaining.items() if coefficient > 0)
        bmin = min(
            s for (a, s), coefficient in remaining.items()
            if a == amax and coefficient > 0
        )
        length = amax - bmin + 1
        m = bmin
        for i in range(length):
            key = (amax - i, bmin + i)
            if remaining[key] <= 0:
                raise ValueError(f"Invalid sl2 string {(amax, bmin)} at {key}")
            remaining[key] -= 1
        strings.append((m, length))
    return strings


def polynomial_from_strings(strings: list[tuple[int, int]]) -> collections.Counter:
    polynomial = collections.Counter()
    for m, length in strings:
        assert m >= 0 and length >= 1
        for i in range(length):
            polynomial[m + length - 1 - i, m + i] += 1
    return +polynomial


@lru_cache(maxsize=None)
def central_gaussian_coefficients(n: int) -> tuple[int, ...]:
    """Coefficients of the ordinary Gaussian binomial [2n choose n]_q."""
    @lru_cache(maxsize=None)
    def qbinomial(total: int, choose: int) -> tuple[int, ...]:
        if choose < 0 or choose > total:
            return (0,)
        if choose == 0 or choose == total:
            return (1,)
        left = qbinomial(total - 1, choose - 1)
        right = qbinomial(total - 1, choose)
        size = max(len(left), len(right) + choose)
        out = [0] * size
        for i, value in enumerate(left):
            out[i] += value
        for i, value in enumerate(right):
            out[i + choose] += value
        return tuple(out)

    coefficients = qbinomial(2 * n, n)
    return coefficients + (0,) * (n * n + 1 - len(coefficients))


def diagonal_length_multiplicities(n: int) -> collections.Counter:
    """Lengths forced by q^(n^2) Cat(B_n;q,q^-1)=[2n choose n]_(q^2)."""
    coefficients = central_gaussian_coefficients(n)
    out = collections.Counter()
    for M in range(n * n // 2 + 1):
        length = n * n + 1 - 2 * M
        if length < 1:
            continue
        previous = coefficients[M - 1] if M else 0
        multiplicity = coefficients[M] - previous
        assert multiplicity >= 0
        if multiplicity:
            out[length] = multiplicity
    return out


def partitions(size: int):
    if size == 0:
        yield ()
        return

    def visit(remaining: int, largest: int, prefix: tuple[int, ...]):
        if remaining == 0:
            yield prefix
            return
        for part in range(min(remaining, largest), 0, -1):
            yield from visit(remaining - part, part, prefix + (part,))

    yield from visit(size, size, ())


def stable_zone_strings(n: int, r: int) -> collections.Counter:
    """Conjectural stable strings, verified against every available target.

    For r <= n-2, each partition lambda of r contributes one string with
    m=lambda_1 and L=n^2+1-2r-2lambda_1. This is a finite structural pattern,
    not by itself a general-n theorem or a general-n path-level construction.
    """
    assert 0 <= r <= n - 2
    out = collections.Counter()
    for lam in partitions(r):
        m = lam[0] if lam else 0
        out[m, n * n + 1 - 2 * r - 2 * m] += 1
    return out


def verify_string_structure(targets: dict[int, collections.Counter]) -> list[dict]:
    results = []
    for n, target in sorted(targets.items()):
        strings = sl2_decompose(target)
        assert polynomial_from_strings(strings) == target
        lengths = collections.Counter(length for _, length in strings)
        lengths_match = lengths == diagonal_length_multiplicities(n)

        by_r = collections.defaultdict(collections.Counter)
        for m, length in strings:
            numerator = n * n - (2 * m + length - 1)
            assert numerator >= 0 and numerator % 2 == 0
            by_r[numerator // 2][m, length] += 1
        stable_count = 0
        stable_match = True
        for r in range(max(0, n - 1)):
            expected = stable_zone_strings(n, r)
            stable_match &= by_r[r] == expected
            stable_count += sum(expected.values())
        results.append({
            "n": n,
            "chains": len(strings),
            "diagonal_lengths_match": lengths_match,
            "stable_zone_r_at_most": n - 2,
            "stable_zone_match": stable_match,
            "stable_terms": stable_count,
            "boundary_terms": len(strings) - stable_count,
            "conditional_target": n >= 7,
        })
        assert lengths_match and stable_match
    return results


def verify_interval_witness(
    n: int,
    strings: list[tuple[int, int]],
    target: collections.Counter,
) -> dict:
    """Check the two one-variable specializations without checking all terms."""
    polynomial = polynomial_from_strings(strings)
    area_marginal = collections.Counter()
    target_area_marginal = collections.Counter()
    for (a, b), coefficient in polynomial.items():
        area_marginal[a] += coefficient
    for (a, b), coefficient in target.items():
        target_area_marginal[a] += coefficient
    lengths = collections.Counter(length for _, length in strings)
    symmetric = all(polynomial[b, a] == coefficient for (a, b), coefficient in polynomial.items())
    return {
        "n": n,
        "chains": len(strings),
        "area_marginal_match": area_marginal == target_area_marginal,
        "diagonal_lengths_match": lengths == diagonal_length_multiplicities(n),
        "qt_symmetric": symmetric,
        "full_polynomial_match": polynomial == target,
    }


def local_covers(word: str, legal: set[str] | None = None) -> list[str]:
    """Return every area-one cover, using the general local-move theorem.

    The covers are precisely EN -> NE at an adjacent valley and, when present,
    replacement of the final E by N. Each operation raises area by exactly one.
    The optional ``legal`` argument is retained for backward compatibility.
    """
    out = []
    for i in range(len(word) - 1):
        if word[i:i + 2] == "EN":
            candidate = word[:i] + "NE" + word[i + 2:]
            if legal is None or candidate in legal:
                out.append(candidate)
    if word.endswith("E"):
        candidate = word[:-1] + "N"
        if legal is None or candidate in legal:
            out.append(candidate)
    return out


def cell_covers(
    word: str,
    ideals: dict[frozenset[tuple[int, int]], str],
    cells: frozenset[tuple[int, int]],
) -> list[str]:
    """Add one root-poset cell, retaining only valid area-cell ideals."""
    current = path_cells(word)
    out = []
    for cell in cells - current:
        enlarged = current | {cell}
        if enlarged in ideals:
            out.append(ideals[enlarged])
    return out


def verify_cell_covers(max_n: int = 6) -> list[dict]:
    """Compare local word moves with Hasse edges of the root-ideal poset."""
    results = []
    for n in range(1, max_n + 1):
        paths = enumerate_paths(n)
        legal = set(paths)
        ideals = {path_cells(word): word for word in paths}
        assert len(ideals) == len(paths)
        cells = root_poset_cells(n)
        assert all(area(word) == len(path_cells(word)) for word in paths)
        assert all(cells_for_path <= cells for cells_for_path in map(path_cells, paths))

        word_edges = 0
        cell_edges = 0
        for word in paths:
            local = set(local_covers(word, legal))
            added = set(cell_covers(word, ideals, cells))
            assert local == added, (n, word, local - added, added - local)
            word_edges += len(local)
            cell_edges += len(added)
        terminal_edges = sum(word.endswith("E") for word in paths)
        valley_edges = sum(word.count("EN") for word in paths)
        expected_terminal = math.comb(2 * n - 1, n)
        expected_valleys = (n - 1) * math.comb(2 * n - 1, n - 1)
        expected_edges = n * math.comb(2 * n - 1, n - 1)
        assert terminal_edges == expected_terminal
        assert valley_edges == expected_valleys
        assert terminal_edges + valley_edges == word_edges == expected_edges
        results.append({
            "n": n,
            "paths": len(paths),
            "terminal_E_to_N_edges": terminal_edges,
            "EN_to_NE_edges": valley_edges,
            "edges": word_edges,
            "expected_edges": expected_edges,
            "local_moves_equal_cell_addition": True,
        })
    return results


def expand_string_multiplicities(raw_strings) -> list[tuple[int, int]]:
    """Expand [m, L, multiplicity] records into individual string copies."""
    return [
        (int(m), int(length))
        for m, length, multiplicity in raw_strings
        for _ in range(int(multiplicity))
    ]


def verify_nonuniqueness_witness(
    path: str | Path,
    targets: dict[int, collections.Counter],
) -> list[dict]:
    """Independently check the direct and alternative n=6 string witnesses."""
    raw = json.loads(Path(path).read_text())
    results = []
    for label, key in (("direct", "target_strings"), ("alternative", "alternative_strings")):
        strings = expand_string_multiplicities(raw[key])
        result = verify_interval_witness(6, strings, targets[6])
        result["witness"] = label
        results.append(result)
    direct, alternative = results
    assert direct["full_polynomial_match"]
    assert not alternative["full_polynomial_match"]
    for result in results:
        assert result["area_marginal_match"]
        assert result["diagonal_lengths_match"]
        assert result["qt_symmetric"]
        assert result["chains"] == 58
    return results


def statistic_on_chain(m: int, length: int, word: str) -> int:
    return length + 2 * m - 1 - area(word)


def verify_decomposition(n: int, chains: list[dict], target: collections.Counter) -> dict:
    """Verify a complete decomposition against an already loaded target.

    ``matches_committed_target`` deliberately does not claim an independent
    diagonal-coinvariant computation.  All checks here remain active under
    Python's optimized ``-O`` mode.
    """
    paths = enumerate_paths(n)
    legal = set(paths)
    require(len(paths) == math.comb(2 * n, n), (n, "path count"))
    seen = []
    reconstructed = collections.Counter()

    for chain in chains:
        m, length = int(chain["m"]), int(chain["L"])
        words = chain["paths"]
        require(len(words) == length, (n, m, length, len(words)))
        require(len(set(words)) == length, (n, m, length, "duplicate path in chain"))
        require(set(words) <= legal, (n, m, length, "illegal path"))
        areas = [area(word) for word in words]
        require(areas == list(range(m, m + length)), (n, m, length, areas))
        for lower, upper in zip(words, words[1:]):
            require(upper in local_covers(lower, legal), (n, lower, upper))
        for word in words:
            a = area(word)
            reconstructed[a, statistic_on_chain(m, length, word)] += 1
        seen.extend(words)

    require(
        len(seen) == len(set(seen)) == len(paths),
        (n, len(seen), len(set(seen)), len(paths)),
    )
    require(
        reconstructed == target,
        (n, reconstructed - target, target - reconstructed),
    )
    return {
        "n": n,
        "paths": len(paths),
        "chains": len(chains),
        "matches_committed_target": True,
    }


def solve_milp(n: int, target: collections.Counter, time_limit: float = 300.0):
    """Find a chain decomposition without enumerating chains in advance.

    x[v,k]=1 means path v belongs to chain copy k. For every non-minimal
    selected vertex, a selected predecessor at the preceding area rank is
    required. Since each chain has exactly one vertex per rank, these local
    constraints force a single saturated chain.
    """
    started = time.time()
    paths = enumerate_paths(n)
    legal = set(paths)
    index = {word: i for i, word in enumerate(paths)}
    areas = [area(word) for word in paths]
    predecessors = [[] for _ in paths]
    for u, word in enumerate(paths):
        for upper in local_covers(word, legal):
            predecessors[index[upper]].append(u)

    strings = sl2_decompose(target)
    variables: dict[tuple[int, int], int] = {}
    variable_data = []
    for k, (m, length) in enumerate(strings):
        constant = 2 * m + length - 1
        for v, word in enumerate(paths):
            a = areas[v]
            if m <= a < m + length and target.get((a, constant - a), 0) > 0:
                variables[v, k] = len(variable_data)
                variable_data.append((v, k))

    rows = []
    lower_bounds = []
    upper_bounds = []

    def add_constraint(entries, lower, upper):
        rows.append(entries)
        lower_bounds.append(lower)
        upper_bounds.append(upper)

    for v in range(len(paths)):
        entries = {variables[v, k]: 1.0 for k in range(len(strings)) if (v, k) in variables}
        if not entries:
            raise ValueError(f"No chain can cover {paths[v]}")
        add_constraint(entries, 1.0, 1.0)

    by_area = collections.defaultdict(list)
    for v, a in enumerate(areas):
        by_area[a].append(v)

    for k, (m, length) in enumerate(strings):
        for a in range(m, m + length):
            entries = {
                variables[v, k]: 1.0 for v in by_area[a] if (v, k) in variables
            }
            if not entries:
                raise ValueError(f"Chain {(m, length)} has no candidate at area {a}")
            add_constraint(entries, 1.0, 1.0)

    for (v, k), column in variables.items():
        m, length = strings[k]
        a = areas[v]
        if a == m:
            continue
        entries = {column: 1.0}
        for u in predecessors[v]:
            if areas[u] == a - 1 and (u, k) in variables:
                entries[variables[u, k]] = entries.get(variables[u, k], 0.0) - 1.0
        add_constraint(entries, -np.inf, 0.0)

    # Break permutations of chain copies having identical parameters.
    for k in range(len(strings) - 1):
        if strings[k] != strings[k + 1]:
            continue
        m = strings[k][0]
        left = {variables[v, k]: float(v) for v in by_area[m] if (v, k) in variables}
        right = {variables[v, k + 1]: float(-v) for v in by_area[m] if (v, k + 1) in variables}
        entries = left.copy()
        for column, value in right.items():
            entries[column] = entries.get(column, 0.0) + value
        add_constraint(entries, -np.inf, -1.0)

    row_indices = []
    column_indices = []
    values = []
    for r, entries in enumerate(rows):
        for c, value in entries.items():
            if value:
                row_indices.append(r)
                column_indices.append(c)
                values.append(value)
    matrix = coo_matrix(
        (values, (row_indices, column_indices)),
        shape=(len(rows), len(variable_data)),
    ).tocsr()

    print(
        f"n={n}: {len(paths)} paths, {len(strings)} chain copies, "
        f"{len(variable_data)} binary variables, {len(rows)} constraints",
        flush=True,
    )
    result = milp(
        c=np.zeros(len(variable_data)),
        integrality=np.ones(len(variable_data)),
        bounds=Bounds(0.0, 1.0),
        constraints=LinearConstraint(matrix, lower_bounds, upper_bounds),
        options={"disp": True, "presolve": True, "time_limit": float(time_limit)},
    )
    print(
        f"status={result.status} message={result.message!r} "
        f"elapsed={time.time() - started:.3f}s",
        flush=True,
    )
    if result.x is None:
        return None, result

    selected = collections.defaultdict(list)
    for column, value in enumerate(result.x):
        if value > 0.5:
            v, k = variable_data[column]
            selected[k].append(v)
    chains = []
    for k, (m, length) in enumerate(strings):
        words = [paths[v] for v in sorted(selected[k], key=lambda v: areas[v])]
        chains.append({"m": m, "L": length, "paths": words})
    verification = verify_decomposition(n, chains, target)
    print(verification, flush=True)
    return chains, result


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("verify", "solve", "covers", "strings", "nonuniqueness"))
    parser.add_argument("--polynomials", required=True)
    parser.add_argument("--decompositions", default=str(Path(__file__).resolve().parents[3] / "见证/分解/decompositions.json"))
    parser.add_argument(
        "--witness",
        default=str(Path(__file__).resolve().parents[3] / "见证/反例/n6-specialization-nonuniqueness.json"),
    )
    parser.add_argument("--n", type=int)
    parser.add_argument("--time-limit", type=float, default=300.0)
    parser.add_argument("--save")
    args = parser.parse_args()
    targets = load_targets(args.polynomials)

    if args.command == "covers":
        for result in verify_cell_covers(args.n or 6):
            print(result)
        return

    if args.command == "strings":
        for result in verify_string_structure(targets):
            print(result)
        return

    if args.command == "nonuniqueness":
        for result in verify_nonuniqueness_witness(args.witness, targets):
            print(result)
        return

    if args.command == "verify":
        data = json.loads(Path(args.decompositions).read_text())
        if "cases" in data:
            cases = data["cases"].items()
        elif "n" in data and "chains" in data:
            cases = [(str(data["n"]), data["chains"])]
        else:
            raise ValueError("Expected either a cases mapping or an n/chains witness file")
        for n_text, chains in sorted(cases, key=lambda item: int(item[0])):
            n = int(n_text)
            print(verify_decomposition(n, chains, targets[n]))
        return

    if args.n is None:
        parser.error("solve requires --n")
    chains, result = solve_milp(args.n, targets[args.n], args.time_limit)
    if chains is not None and args.save:
        Path(args.save).write_text(json.dumps({"n": args.n, "chains": chains}, indent=2) + "\n")


if __name__ == "__main__":
    main()
