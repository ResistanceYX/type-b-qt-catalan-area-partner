#!/usr/bin/env python3
"""Target-independent compatible extensions of anchored NE/NN prefix chains.

Construction reads only previous chains and the path poset.  It never reads a
new-order target polynomial.  The binary flow model produces finite witnesses,
not a general-n proof or a complete decomposition: remaining new chains are not
constructed here.  Optional target checks are performed only after construction.
"""

from __future__ import annotations

import argparse
import collections
import json
import time
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

from typeb.core import recursive
from typeb.core import research


def anchored_old_chains(n: int, previous: list[dict]) -> list[tuple[int, dict, int]]:
    """Select old chains with r<=n-2, recomputing r from their endpoints."""
    anchored = []
    for old_index, old in enumerate(previous):
        m, length = int(old["m"]), int(old["L"])
        r = recursive.r_parameter(n - 1, m, length)
        assert r == int(old["r"])
        if r <= n - 2:
            anchored.append((old_index, old, r))
    return anchored


def build_problem(n: int, previous: list[dict]) -> dict:
    """Build fixed-endpoint unit flows with shared vertex capacities.

    For old top T, chain i has source NE*T and sink NN*T.  Vertices belonging
    to another old chain's fixed NE prefix are removed from chain i's interval.
    Each edge variable is binary.  Flow conservation gives one source-sink path;
    shared vertex capacity at most one makes different extensions disjoint.
    """
    paths = research.enumerate_paths(n)
    cells = {word: research.path_cells(word) for word in paths}
    anchored = anchored_old_chains(n, previous)
    prefix_owner = {}
    for old_index, old, _ in anchored:
        for word in old["paths"]:
            prefix_owner["NE" + word] = old_index

    by_chain = []
    variables = []
    for old_index, old, r in anchored:
        top = old["paths"][-1]
        lower, upper = "NE" + top, "NN" + top
        low_cells, high_cells = cells[lower], cells[upper]
        vertices = {
            word for word in paths
            if low_cells <= cells[word] <= high_cells
            and prefix_owner.get(word, old_index) == old_index
        }
        assert lower in vertices and upper in vertices
        edges = []
        for lower_word in vertices:
            for upper_word in research.local_covers(lower_word):
                if upper_word in vertices:
                    edges.append((lower_word, upper_word))
        chain_data = {
            "old_index": old_index,
            "old": old,
            "r": r,
            "source": lower,
            "sink": upper,
            "vertices": vertices,
            "edges": edges,
        }
        by_chain.append(chain_data)
        variables.extend((old_index, u, v) for u, v in edges)

    variable = {edge: index for index, edge in enumerate(variables)}
    rows, cols, data = [], [], []
    lower_bounds, upper_bounds = [], []

    def add_row(entries, lower: float, upper: float) -> None:
        row = len(lower_bounds)
        for column, value in entries:
            rows.append(row)
            cols.append(column)
            data.append(value)
        lower_bounds.append(lower)
        upper_bounds.append(upper)

    for chain in by_chain:
        i = chain["old_index"]
        incoming = collections.defaultdict(list)
        outgoing = collections.defaultdict(list)
        for u, v in chain["edges"]:
            index = variable[i, u, v]
            outgoing[u].append(index)
            incoming[v].append(index)
        for word in chain["vertices"]:
            entries = (
                [(index, 1) for index in incoming[word]]
                + [(index, -1) for index in outgoing[word]]
            )
            balance = (
                1 if word == chain["sink"]
                else -1 if word == chain["source"]
                else 0
            )
            add_row(entries, balance, balance)

    terminal_use = collections.Counter()
    for chain in by_chain:
        terminal_use[chain["source"]] += 1
        terminal_use[chain["sink"]] += 1

    vertex_use = collections.defaultdict(list)
    for chain in by_chain:
        i = chain["old_index"]
        incoming = collections.defaultdict(list)
        for u, v in chain["edges"]:
            incoming[v].append(variable[i, u, v])
        for word in chain["vertices"]:
            if word in (chain["source"], chain["sink"]):
                continue
            for index in incoming[word]:
                vertex_use[word].append((index, 1))

    for word, entries in vertex_use.items():
        if len(entries) > 1 or terminal_use[word]:
            add_row(entries, -np.inf, 1 - terminal_use[word])

    matrix = coo_matrix(
        (data, (rows, cols)),
        shape=(len(lower_bounds), len(variables)),
    ).tocsr()
    return {
        "n": n,
        "by_chain": by_chain,
        "variable": variable,
        "variables": variables,
        "matrix": matrix,
        "lower_bounds": np.array(lower_bounds),
        "upper_bounds": np.array(upper_bounds),
    }


def solve_order(n: int, previous: list[dict], time_limit: float = 120.0) -> dict:
    """Solve one fixed-endpoint compatibility model without target data."""
    problem = build_problem(n, previous)
    count = len(problem["variables"])
    started = time.time()
    result = milp(
        c=np.zeros(count),
        integrality=np.ones(count),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(
            problem["matrix"],
            problem["lower_bounds"],
            problem["upper_bounds"],
        ),
        options={"time_limit": float(time_limit), "presolve": True},
    )
    report = {
        "n": n,
        "binary_edge_variables": count,
        "constraints": len(problem["lower_bounds"]),
        "solver_status": int(result.status),
        "solver_message": result.message,
        "elapsed_seconds": time.time() - started,
        "target_coefficients_used": False,
    }
    if result.x is None:
        # A limit or an unavailable solution is computational status only.
        return {**report, "chains": None}

    chains = []
    used = set()
    for chain_data in problem["by_chain"]:
        i = chain_data["old_index"]
        old = chain_data["old"]
        source, sink = chain_data["source"], chain_data["sink"]
        outgoing = collections.defaultdict(list)
        for u, v in chain_data["edges"]:
            if result.x[problem["variable"][i, u, v]] > 0.5:
                outgoing[u].append(v)
        word = source
        extension = [word]
        while word != sink:
            assert len(outgoing[word]) == 1, (n, i, word, outgoing[word])
            word = outgoing[word][0]
            extension.append(word)
            assert len(extension) <= 2 * n
        assert len(extension) == 2 * n
        assert not used.intersection(extension)
        used.update(extension)

        old_prefix = ["NE" + old_word for old_word in old["paths"]]
        paths = old_prefix[:-1] + extension
        m = int(old["m"])
        length = int(old["L"]) + 2 * n - 1
        r = recursive.r_parameter(n, m, length)
        assert r == chain_data["r"]
        chains.append({
            "source_old_index": i,
            "m": m,
            "L": length,
            "r": r,
            "paths": paths,
        })
    report["chains"] = chains
    return report


def solve_all(cases: dict[int, list[dict]], max_n: int, time_limit: float) -> dict:
    results = {}
    for n in range(3, max_n + 1):
        if n - 1 not in cases:
            raise ValueError(f"Missing previous chains for order {n}")
        result = solve_order(n, cases[n - 1], time_limit)
        if result["chains"] is None:
            raise RuntimeError(f"No witness returned at n={n}: {result['solver_message']}")
        results[n] = result
    return {
        "status": "Anchored prefix-compatible chains only; not a complete path decomposition.",
        "construction_reads_target_coefficients": False,
        "previous_chain_boundary": "Previous chains come from the supplied file; the current stored cases through n=6 are target-guided.",
        "method": "Fixed NE/NN endpoints, other NE prefixes blocked, binary unit flows, shared vertex capacity one.",
        "cases": {str(n): result for n, result in results.items()},
    }


def verify_order(
    n: int,
    result: dict,
    previous: list[dict],
    target=None,
) -> dict:
    """Independently verify paths and endpoints; target use is optional."""
    chains = result["chains"]
    assert chains is not None
    anchored = anchored_old_chains(n, previous)
    expected = {old_index: (old, r) for old_index, old, r in anchored}
    assert len(chains) == len(expected)
    seen_sources = set()
    used = set()
    produced_strings = collections.Counter()
    legal = set(research.enumerate_paths(n))

    for chain in chains:
        source = int(chain["source_old_index"])
        assert source in expected and source not in seen_sources
        seen_sources.add(source)
        old, old_r = expected[source]
        old_m, old_length = int(old["m"]), int(old["L"])
        m, length, r = int(chain["m"]), int(chain["L"]), int(chain["r"])
        assert m == old_m and r == old_r
        assert length == old_length + 2 * n - 1
        assert recursive.r_parameter(n, m, length) == r
        assert 2 * m + length - 1 == n * n - 2 * r

        paths = chain["paths"]
        assert len(paths) == length
        assert paths[:old_length] == ["NE" + word for word in old["paths"]]
        assert paths[-1] == "NN" + old["paths"][-1]
        assert set(paths) <= legal
        assert not used.intersection(paths)
        used.update(paths)
        areas = [research.area(word) for word in paths]
        assert areas == list(range(m, m + length))
        for lower, upper in zip(paths, paths[1:]):
            assert upper in research.local_covers(lower)
        produced_strings[m, length] += 1

    assert seen_sources == set(expected)
    report = {
        "n": n,
        "anchored_chains": len(chains),
        "distinct_paths": len(used),
        "endpoints_and_NE_prefixes": True,
        "saturated_area_chains": True,
        "pairwise_disjoint": True,
        "parameters_preserve_old_m_and_r": True,
    }
    if target is not None:
        target_strings = collections.Counter(research.sl2_decompose(target))
        assert produced_strings <= target_strings
        report["post_construction_target_parameter_subset"] = True
        report["target_provenance_boundary"] = (
            "conditional SL2-string completion" if n >= 7
            else "recorded target; see data/README.md"
        )
    return report


def verify_witness(
    witness: dict,
    cases: dict[int, list[dict]],
    targets=None,
) -> list[dict]:
    reports = []
    for n_text, result in witness["cases"].items():
        n = int(n_text)
        target = targets[n] if targets is not None else None
        reports.append(verify_order(n, result, cases[n - 1], target))
    return reports


def main() -> None:
    base = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("solve", "verify"))
    parser.add_argument(
        "--decompositions",
        type=Path,
        default=base / "见证/分解/recursive-decompositions.json",
    )
    parser.add_argument("--witness", type=Path)
    parser.add_argument("--save", type=Path)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--time-limit", type=float, default=120.0)
    parser.add_argument(
        "--polynomials",
        type=Path,
        help="Optional post-construction target subset check; never used by solve.",
    )
    args = parser.parse_args()
    cases = recursive.load_cases(args.decompositions)

    if args.command == "solve":
        witness = solve_all(cases, args.max_n, args.time_limit)
        for n_text, result in witness["cases"].items():
            print({
                "n": int(n_text),
                "chains": len(result["chains"]),
                "binary_edge_variables": result["binary_edge_variables"],
                "constraints": result["constraints"],
                "elapsed_seconds": result["elapsed_seconds"],
                "target_coefficients_used": result["target_coefficients_used"],
            })
        if args.save:
            args.save.write_text(json.dumps(witness, ensure_ascii=False, indent=2) + "\n")
        return

    if args.witness is None:
        parser.error("verify requires --witness")
    witness = json.loads(args.witness.read_text())
    targets = research.load_targets(args.polynomials) if args.polynomials else None
    for report in verify_witness(witness, cases, targets):
        print(report)


if __name__ == "__main__":
    main()
