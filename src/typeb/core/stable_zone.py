#!/usr/bin/env python3
"""Joint stable/boundary flows and two explicit NDN chain recursions.

The solver reads previous chains and the path poset, never new-order target
coefficients.  It constructs finite stable-zone witnesses, not a general-n
proof or a complete decomposition of every Type B path.  Previous stored
chains remain target-guided.  Optional target checks run only after solving.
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

from typeb.core import prefix_flow
from typeb.core import recursive
from typeb.core import research


BASE_CHAIN = [
    "NNEENENN",
    "NNENEENN",
    "NNENENEN",
    "NNNEENEN",
    "NNNENEEN",
    "NNNENENE",
    "NNNNEENE",
    "NNNNENEE",
    "NNNNENEN",
]

BOUNDARY_BASE_CHAIN = [
    "NNEENE",
    "NNEENN",
    "NNENEN",
    "NNENNE",
]


def missing_top(n: int) -> str:
    """The explicit top N^n E N E N^(n-3), with area (n-1)^2+1."""
    assert n >= 4
    return "N" * n + "E" + "N" + "E" + "N" * (n - 3)


def boundary_top(n: int) -> str:
    """The explicit boundary top N^(n-1) E N^2 E N^(n-3)."""
    assert n >= 3
    return "N" * (n - 1) + "E" + "NN" + "E" + "N" * (n - 3)


def missing_chain_step(old_chain: list[str], n: int, order: str = "diagonal") -> list[str]:
    """Lift an order n-1 two-E missing chain to order n by NE D <= N D N."""
    old_top = old_chain[-1]
    assert len(old_top) == 2 * (n - 1) and old_top.count("E") == 2
    lower = "NE" + old_top
    upper = "N" + old_top + "N"
    assert research.path_cells(lower) <= research.path_cells(upper)
    assert research.area(upper) - research.area(lower) == 2 * n - 3
    extension = recursive.cell_interval_chain(lower, upper, order)
    assert len(extension) == 2 * n - 2
    return ["NE" + word for word in old_chain[:-1]] + extension


def recursive_missing_chain(n: int) -> list[str]:
    """Explicit single chain with (m,L,r)=(2,(n-1)^2,n-2)."""
    assert n >= 4
    chain = BASE_CHAIN
    for order in range(5, n + 1):
        chain = missing_chain_step(chain, order)
    return chain


def recursive_boundary_chain(n: int) -> list[str]:
    """Explicit single chain with (m,L,r)=(1,(n-1)^2,n-1)."""
    assert n >= 3
    chain = BOUNDARY_BASE_CHAIN
    for order in range(4, n + 1):
        chain = missing_chain_step(chain, order)
    return chain


def verify_missing_recursion(max_n: int = 8) -> list[dict]:
    """Finite regression for both general NDN single-chain constructions."""
    reports = []
    for n in range(3, max_n + 1):
        legal = set(research.enumerate_paths(n))
        length = (n - 1) ** 2
        if n >= 4:
            chain = recursive_missing_chain(n)
            assert len(chain) == length
            assert chain[-1] == missing_top(n)
            assert set(chain) <= legal
            assert [research.area(word) for word in chain] == list(range(2, 2 + length))
            for lower, upper in zip(chain, chain[1:]):
                assert upper in research.local_covers(lower, legal)
            assert recursive.r_parameter(n, 2, length) == n - 2
            reports.append({
                "n": n, "family": "stable_missing", "m": 2, "L": length,
                "r": n - 2, "top": chain[-1], "saturated_chain": True,
            })
        boundary = recursive_boundary_chain(n)
        assert len(boundary) == length
        assert boundary[-1] == boundary_top(n)
        assert set(boundary) <= legal
        assert [research.area(word) for word in boundary] == list(range(1, 1 + length))
        for lower, upper in zip(boundary, boundary[1:]):
            assert upper in research.local_covers(lower, legal)
        assert recursive.r_parameter(n, 1, length) == n - 1
        reports.append({
            "n": n, "family": "first_boundary", "m": 1, "L": length,
            "r": n - 1, "top": boundary[-1], "saturated_chain": True,
        })
    return reports


def build_joint_problem(
    n: int,
    previous: list[dict],
    missing_endpoints: tuple[str, str] | None = None,
    include_boundary: bool = False,
) -> dict:
    """Build anchored flows plus one missing flow with selectable free ends."""
    paths = research.enumerate_paths(n)
    cells = {word: research.path_cells(word) for word in paths}
    anchored = prefix_flow.anchored_old_chains(n, previous)
    prefix_owner = {}
    for old_index, old, _ in anchored:
        for word in old["paths"]:
            prefixed = "NE" + word
            assert prefixed not in prefix_owner
            prefix_owner[prefixed] = old_index

    by_chain = []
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
        by_chain.append({
            "id": f"old:{old_index}",
            "kind": "anchored",
            "old_index": old_index,
            "old": old,
            "r": r,
            "source": lower,
            "sink": upper,
            "vertices": vertices,
        })

    old_terminals = {
        word for chain in by_chain for word in (chain["source"], chain["sink"])
    }
    missing = None
    candidates = []
    top_candidates = []
    top_selection = None
    if n >= 4:
        # Prefer the explicit NDN top.  If an old NN top already occupies it,
        # release only the joint model's top to another path at the same area.
        top_candidates = [
            word for word in paths
            if research.area(word) == (n - 1) ** 2 + 1
            and word not in prefix_owner
            and word not in old_terminals
            and any(
                research.area(bottom) == 2
                and bottom not in prefix_owner
                and bottom not in old_terminals
                and cells[bottom] <= cells[word]
                for bottom in paths
            )
        ]
        assert top_candidates, f"No free missing-chain top-bottom pair at n={n}"
        explicit_top = missing_top(n)
        requested_top = missing_endpoints[1] if missing_endpoints else None
        if requested_top is not None:
            assert requested_top in top_candidates
            top = requested_top
            top_selection = "searched_free_pair"
        else:
            top = explicit_top if explicit_top in top_candidates else top_candidates[0]
            top_selection = "explicit" if top == explicit_top else "released_same_area"
        candidates = [
            word for word in paths
            if research.area(word) == 2
            and word not in prefix_owner
            and word not in old_terminals
            and cells[word] <= cells[top]
        ]
        assert candidates, f"No free missing-chain bottom at n={n}"
        if missing_endpoints is not None:
            assert missing_endpoints[0] in candidates
            bottom = missing_endpoints[0]
            candidates = [bottom]
        else:
            bottom = candidates[0]
        vertices = {
            word for word in paths
            if cells[bottom] <= cells[word] <= cells[top]
            and word not in prefix_owner
        }
        assert bottom in vertices and top in vertices
        missing = {
            "id": "missing",
            "kind": "missing",
            "old_index": None,
            "old": None,
            "r": n - 2,
            "source": bottom,
            "sink": top,
            "vertices": vertices,
        }
        by_chain.append(missing)

    boundary_candidates = []
    boundary_top_candidates = []
    boundary_top_selection = None
    selected_boundary_top = None
    if include_boundary:
        occupied_terminals = {
            word for chain in by_chain for word in (chain["source"], chain["sink"])
        }
        boundary_top_candidates = [
            word for word in paths
            if research.area(word) == (n - 1) ** 2
            and word not in prefix_owner and word not in occupied_terminals
            and any(
                research.area(bottom) == 1
                and bottom not in prefix_owner and bottom not in occupied_terminals
                and cells[bottom] <= cells[word]
                for bottom in paths
            )
        ]
        assert boundary_top_candidates, f"No free boundary top-bottom pair at n={n}"
        explicit_top = boundary_top(n)
        selected_boundary_top = (
            explicit_top if explicit_top in boundary_top_candidates
            else boundary_top_candidates[0]
        )
        boundary_top_selection = (
            "explicit" if selected_boundary_top == explicit_top else "released_same_area"
        )
        boundary_candidates = [
            word for word in paths
            if research.area(word) == 1
            and word not in prefix_owner and word not in occupied_terminals
            and cells[word] <= cells[selected_boundary_top]
        ]
        assert boundary_candidates, f"No free boundary bottom at n={n}"
        bottom = boundary_candidates[0]
        vertices = {
            word for word in paths
            if cells[bottom] <= cells[word] <= cells[selected_boundary_top]
            and word not in prefix_owner
        }
        by_chain.append({
            "id": "boundary",
            "kind": "boundary",
            "old_index": None,
            "old": None,
            "r": n - 1,
            "source": bottom,
            "sink": selected_boundary_top,
            "vertices": vertices,
        })

    variables = []
    for chain in by_chain:
        edges = []
        for lower in sorted(chain["vertices"], key=lambda w: (research.area(w), w)):
            for upper in research.local_covers(lower):
                if upper in chain["vertices"]:
                    edges.append((lower, upper))
        chain["edges"] = edges
        variables.extend((chain["id"], u, v) for u, v in edges)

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

    incoming_by_chain = {}
    for chain in by_chain:
        chain_id = chain["id"]
        incoming = collections.defaultdict(list)
        outgoing = collections.defaultdict(list)
        for u, v in chain["edges"]:
            index = variable[chain_id, u, v]
            outgoing[u].append(index)
            incoming[v].append(index)
        incoming_by_chain[chain_id] = incoming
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
    assert max(terminal_use.values(), default=0) <= 1

    vertex_use = collections.defaultdict(list)
    for chain in by_chain:
        incoming = incoming_by_chain[chain["id"]]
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
        "paths": paths,
        "by_chain": by_chain,
        "variable": variable,
        "variables": variables,
        "matrix": matrix,
        "lower_bounds": np.array(lower_bounds),
        "upper_bounds": np.array(upper_bounds),
        "missing_bottom_candidates": candidates,
        "missing_top_candidates": top_candidates,
        "missing_top_selection": top_selection,
        "selected_missing_top": top if n >= 4 else None,
        "boundary_bottom_candidates": boundary_candidates,
        "boundary_top_candidates": boundary_top_candidates,
        "boundary_top_selection": boundary_top_selection,
        "selected_boundary_top": selected_boundary_top,
    }


def solve_stable_order(
    n: int,
    previous: list[dict],
    time_limit: float = 120.0,
    missing_endpoints: tuple[str, str] | None = None,
    include_boundary: bool = False,
) -> dict:
    """Solve one joint stable-zone model without reading target coefficients."""
    problem = build_joint_problem(n, previous, missing_endpoints, include_boundary)
    count = len(problem["variables"])
    started = time.time()
    result = milp(
        c=np.zeros(count),
        integrality=np.ones(count),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(
            problem["matrix"], problem["lower_bounds"], problem["upper_bounds"]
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
        "missing_chain_included": n >= 4,
        "missing_bottom_candidates": len(problem["missing_bottom_candidates"]),
        "missing_bottom": problem["missing_bottom_candidates"][0] if n >= 4 else None,
        "missing_top_candidates": len(problem["missing_top_candidates"]),
        "missing_top_selection": problem["missing_top_selection"],
        "missing_top": problem["selected_missing_top"],
        "boundary_chain_included": include_boundary,
        "boundary_bottom_candidates": len(problem["boundary_bottom_candidates"]),
        "boundary_bottom": problem["boundary_bottom_candidates"][0] if include_boundary else None,
        "boundary_top_candidates": len(problem["boundary_top_candidates"]),
        "boundary_top_selection": problem["boundary_top_selection"],
        "boundary_top": problem["selected_boundary_top"],
    }
    if result.x is None:
        return {**report, "chains": None}

    chains = []
    for chain in problem["by_chain"]:
        chain_id = chain["id"]
        source, sink = chain["source"], chain["sink"]
        outgoing = collections.defaultdict(list)
        for u, v in chain["edges"]:
            if result.x[problem["variable"][chain_id, u, v]] > 0.5:
                outgoing[u].append(v)
        word = source
        extension = [word]
        while word != sink:
            assert len(outgoing[word]) == 1, (n, chain_id, word, outgoing[word])
            word = outgoing[word][0]
            extension.append(word)
            assert len(extension) <= 2 * n * n
        if chain["kind"] == "anchored":
            assert len(extension) == 2 * n
            old = chain["old"]
            old_prefix = ["NE" + old_word for old_word in old["paths"]]
            paths = old_prefix[:-1] + extension
            m = int(old["m"])
            length = int(old["L"]) + 2 * n - 1
            r = recursive.r_parameter(n, m, length)
            assert r == chain["r"]
            chains.append({
                "kind": "anchored",
                "source_old_index": chain["old_index"],
                "m": m,
                "L": length,
                "r": r,
                "paths": paths,
            })
        else:
            length = (n - 1) ** 2
            assert len(extension) == length
            kind = chain["kind"]
            m = 2 if kind == "missing" else 1
            r = n - 2 if kind == "missing" else n - 1
            chains.append({
                "kind": kind,
                "source_old_index": None,
                "m": m,
                "L": length,
                "r": r,
                "paths": extension,
            })
    report["chains"] = chains
    return report


def solve_all(
    cases: dict[int, list[dict]],
    max_n: int,
    time_limit: float,
    endpoint_time_limit: float = 10.0,
    include_boundary: bool = False,
) -> dict:
    results = {}
    for n in range(3, max_n + 1):
        started = time.time()
        result = solve_stable_order(n, cases[n - 1], time_limit, include_boundary=include_boundary)
        attempts = 1
        status_counts = collections.Counter({result["solver_status"]: 1})
        attempted_pairs = set()
        if n >= 4:
            attempted_pairs.add((result["missing_bottom"], result["missing_top"]))

        if result["chains"] is None and n >= 4:
            # Static flexibility order: try tops with the largest free interval
            # first.  Every attempted model remains target-independent.
            base = build_joint_problem(n, cases[n - 1], include_boundary=include_boundary)
            paths = base["paths"]
            cells = {word: research.path_cells(word) for word in paths}
            fixed = {
                "NE" + word
                for chain in base["by_chain"] if chain["kind"] == "anchored"
                for word in chain["old"]["paths"]
            }
            terminals = {
                word for chain in base["by_chain"] if chain["kind"] == "anchored"
                for word in (chain["source"], chain["sink"])
            }
            bottoms_by_top = {}
            for top in base["missing_top_candidates"]:
                bottoms_by_top[top] = [
                    word for word in paths
                    if research.area(word) == 2
                    and word not in fixed and word not in terminals
                    and cells[word] <= cells[top]
                ]
            top_order = sorted(
                base["missing_top_candidates"],
                key=lambda top: -sum(
                    cells[bottoms_by_top[top][0]] <= cells[word] <= cells[top]
                    and word not in fixed
                    for word in paths
                ),
            )
            for top in top_order:
                for bottom in bottoms_by_top[top]:
                    if (bottom, top) in attempted_pairs:
                        continue
                    attempted_pairs.add((bottom, top))
                    attempts += 1
                    candidate = solve_stable_order(
                        n, cases[n - 1], endpoint_time_limit, (bottom, top), include_boundary
                    )
                    status_counts[candidate["solver_status"]] += 1
                    if candidate["chains"] is not None:
                        result = candidate
                        break
                if result["chains"] is not None:
                    break

        result["endpoint_search"] = {
            "attempts": attempts,
            "solver_status_counts": {str(k): v for k, v in sorted(status_counts.items())},
            "per_attempt_time_limit_seconds": endpoint_time_limit,
            "elapsed_seconds": time.time() - started,
            "ordering": "default endpoints, then decreasing static free-interval size and path-enumeration bottom order",
        }
        if result["chains"] is None:
            raise RuntimeError(
                f"No joint stable witness returned at n={n} after {attempts} endpoint attempts; "
                f"computational statuses: {dict(status_counts)}"
            )
        results[n] = result
    return {
        "status": (
            "Finite stable-zone plus first-boundary chain witnesses; only n=3 is a complete path decomposition."
            if include_boundary else
            "Complete finite stable-zone chain witnesses; not complete path decompositions or a general-n proof."
        ),
        "construction_reads_target_coefficients": False,
        "boundary_chain_included": include_boundary,
        "previous_chain_boundary": "Anchored previous chains are read from the supplied file; stored cases through n=6 are target-guided.",
        "method": "Joint binary unit flows: fixed NE/NN anchors, one free-bottom missing chain for n>=4, explicit NDN tops preferred and released to free same-area tops if occupied, all fixed NE prefixes blocked, shared vertex capacity one; optional first-boundary flow has area-one bottom.",
        "missing_chain_boundary": "The added chains fill the observed (2,(n-1)^2,n-2) stable parameter and optionally the (1,(n-1)^2,n-1) first-boundary parameter; endpoints are reselected independently at each order, so these are not necessarily the recursive NDN chains themselves.",
        "cases": {str(n): result for n, result in results.items()},
    }


def expected_stable_strings(n: int) -> collections.Counter:
    expected = collections.Counter()
    for r in range(n - 1):
        expected.update(research.stable_zone_strings(n, r))
    return expected


def verify_stable_order(n: int, result: dict, previous: list[dict], target=None) -> dict:
    """Independently verify all chains and the full stable parameter multiset."""
    chains = result["chains"]
    assert chains is not None
    anchored = prefix_flow.anchored_old_chains(n, previous)
    expected_old = {old_index: (old, r) for old_index, old, r in anchored}
    old_chains = [chain for chain in chains if chain.get("kind") == "anchored"]
    missing_chains = [chain for chain in chains if chain.get("kind") == "missing"]
    boundary_chains = [chain for chain in chains if chain.get("kind") == "boundary"]
    include_boundary = bool(result.get("boundary_chain_included", False))
    assert len(old_chains) == len(expected_old)
    assert len(missing_chains) == (1 if n >= 4 else 0)
    assert len(boundary_chains) == (1 if include_boundary else 0)
    assert len(chains) == len(old_chains) + len(missing_chains) + len(boundary_chains)

    legal = set(research.enumerate_paths(n))
    fixed_prefixes = {
        "NE" + word for old, _ in expected_old.values() for word in old["paths"]
    }
    used = set()
    produced_strings = collections.Counter()
    seen_sources = set()

    for chain in chains:
        m, length, r = int(chain["m"]), int(chain["L"]), int(chain["r"])
        paths = chain["paths"]
        assert len(paths) == length and len(set(paths)) == length
        assert set(paths) <= legal
        assert not used.intersection(paths)
        used.update(paths)
        assert [research.area(word) for word in paths] == list(range(m, m + length))
        for lower, upper in zip(paths, paths[1:]):
            assert upper in research.local_covers(lower, legal)
        assert recursive.r_parameter(n, m, length) == r
        assert 2 * m + length - 1 == n * n - 2 * r
        assert r <= n - (1 if chain["kind"] == "boundary" else 2)
        produced_strings[m, length] += 1

        if chain["kind"] == "anchored":
            source = int(chain["source_old_index"])
            assert source in expected_old and source not in seen_sources
            seen_sources.add(source)
            old, old_r = expected_old[source]
            old_m, old_length = int(old["m"]), int(old["L"])
            assert m == old_m and r == old_r
            assert length == old_length + 2 * n - 1
            assert paths[:old_length] == ["NE" + word for word in old["paths"]]
            assert paths[-1] == "NN" + old["paths"][-1]
        else:
            kind = chain["kind"]
            expected_parameters = (
                (2, (n - 1) ** 2, n - 2) if kind == "missing"
                else (1, (n - 1) ** 2, n - 1)
            )
            assert (m, length, r) == expected_parameters
            assert kind != "missing" or n >= 4
            old_terminals = {
                word for old, _ in expected_old.values()
                for word in ("NE" + old["paths"][-1], "NN" + old["paths"][-1])
            }
            prefix = "missing" if kind == "missing" else "boundary"
            assert paths[0] == result[prefix + "_bottom"]
            assert paths[-1] == result[prefix + "_top"]
            assert research.area(paths[0]) == (2 if kind == "missing" else 1)
            assert research.area(paths[-1]) == (n - 1) ** 2 + (1 if kind == "missing" else 0)
            assert paths[0] not in fixed_prefixes | old_terminals
            assert paths[-1] not in fixed_prefixes | old_terminals
            assert not set(paths).intersection(fixed_prefixes)

    assert seen_sources == set(expected_old)
    expected_strings = expected_stable_strings(n)
    if include_boundary:
        expected_strings[1, (n - 1) ** 2] += 1
    assert produced_strings == expected_strings, (
        n, produced_strings - expected_strings, expected_strings - produced_strings,
    )
    expected_count = sum(len(list(research.partitions(r))) for r in range(n - 1))
    stable_count = len(old_chains) + len(missing_chains)
    assert stable_count == expected_count
    complete = len(used) == len(legal)
    assert not complete or (include_boundary and n == 3)
    report = {
        "n": n,
        "total_chains": len(chains),
        "stable_chains": stable_count,
        "anchored_chains": len(old_chains),
        "added_missing_chains": len(missing_chains),
        "added_first_boundary_chains": len(boundary_chains),
        "distinct_paths": len(used),
        "saturated_area_chains": True,
        "pairwise_disjoint": True,
        "full_conjectural_stable_string_multiset": True,
        "first_boundary_string_included": include_boundary,
        "complete_path_decomposition": complete,
    }
    if target is not None:
        assert produced_strings <= collections.Counter(research.sl2_decompose(target))
        report["post_construction_target_parameter_subset"] = True
        report["target_provenance_boundary"] = (
            "conditional SL2-string completion" if n >= 7
            else "recorded target; see data/README.md"
        )
    return report


def verify_witness(witness: dict, cases: dict[int, list[dict]], targets=None) -> list[dict]:
    reports = []
    for n_text, result in witness["cases"].items():
        n = int(n_text)
        target = targets[n] if targets is not None else None
        reports.append(verify_stable_order(n, result, cases[n - 1], target))
    return reports


def extension_parameter_analysis(cases: dict[int, list[dict]], targets, max_n: int) -> dict:
    """Target-reading boundary analysis; this is not a construction routine."""
    reports = []
    for n in range(3, max_n + 1):
        target_strings = collections.Counter(research.sl2_decompose(targets[n]))
        old_extensions = collections.Counter()
        nonstable_extensions = collections.Counter()
        for old in cases[n - 1]:
            m, length = int(old["m"]), int(old["L"])
            old_r = recursive.r_parameter(n - 1, m, length)
            extended = (m, length + 2 * n - 1)
            old_extensions[extended] += 1
            if old_r > n - 2:
                nonstable_extensions[extended] += 1
        produced = expected_stable_strings(n)
        produced[1, (n - 1) ** 2] += 1
        residual = target_strings - produced
        absent_nonstable = nonstable_extensions - target_strings
        reports.append({
            "n": n,
            "target_provenance": "conditional SL2-string completion" if n >= 7 else "recorded target",
            "old_nonstable_extensions": sum(nonstable_extensions.values()),
            "old_nonstable_extensions_contained_in_target": sum((nonstable_extensions & target_strings).values()),
            "absent_old_nonstable_extensions": [
                {"m": m, "L": length, "r": recursive.r_parameter(n, m, length), "count": count}
                for (m, length), count in sorted(absent_nonstable.items())
            ],
            "all_old_extensions_absent_from_target": sum((old_extensions - target_strings).values()),
            "residual_strings_after_stable_and_first_boundary": sum(residual.values()),
            "residual_paths_after_stable_and_first_boundary": (
                len(research.enumerate_paths(n))
                - sum(length * count for (m, length), count in produced.items())
            ),
        })
    return {
        "status": "Target-reading parameter analysis only; not a target-independent construction.",
        "cases": reports,
    }


def main() -> None:
    base = Path(__file__).resolve().parents[3]
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("solve", "verify", "recursion", "analysis"))
    parser.add_argument("--decompositions", type=Path, default=base / "见证/分解/recursive-decompositions.json")
    parser.add_argument("--witness", type=Path)
    parser.add_argument("--save", type=Path)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--time-limit", type=float, default=120.0)
    parser.add_argument("--endpoint-time-limit", type=float, default=10.0)
    parser.add_argument("--include-boundary", action="store_true")
    parser.add_argument("--polynomials", type=Path, help="Optional post-construction target subset check.")
    args = parser.parse_args()

    if args.command == "recursion":
        for report in verify_missing_recursion(args.max_n):
            print(report)
        return

    cases = recursive.load_cases(args.decompositions)
    if args.command == "analysis":
        if args.polynomials is None:
            parser.error("analysis requires --polynomials; it explicitly reads target parameters")
        report = extension_parameter_analysis(
            cases, research.load_targets(args.polynomials), args.max_n
        )
        for case in report["cases"]:
            print(case)
        if args.save:
            args.save.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
            assert args.save.is_file()
        return
    if args.command == "solve":
        witness = solve_all(
            cases, args.max_n, args.time_limit, args.endpoint_time_limit, args.include_boundary
        )
        for n_text, result in witness["cases"].items():
            print({
                "n": int(n_text),
                "chains": len(result["chains"]),
                "binary_edge_variables": result["binary_edge_variables"],
                "constraints": result["constraints"],
                "missing_bottom": result["missing_bottom"],
                "elapsed_seconds": result["elapsed_seconds"],
                "target_coefficients_used": result["target_coefficients_used"],
            })
        if args.save:
            args.save.write_text(json.dumps(witness, ensure_ascii=False, indent=2) + "\n")
            assert args.save.is_file()
        return

    if args.witness is None:
        parser.error("verify requires --witness")
    witness = json.loads(args.witness.read_text())
    targets = research.load_targets(args.polynomials) if args.polynomials else None
    for report in verify_witness(witness, cases, targets):
        print(report)


if __name__ == "__main__":
    main()
