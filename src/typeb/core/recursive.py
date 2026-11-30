#!/usr/bin/env python3
"""Prefix embeddings, explicit saturated intervals, and recursive chain witnesses.

The general constructions in this file do not read target coefficients.  The
optional grouped-flow solver does use a target and therefore produces only a
target-guided witness, never a natural partner statistic.
"""

from __future__ import annotations

import argparse
import collections
import json
import time
from functools import lru_cache
from pathlib import Path

from typeb.core import research


def r_parameter(n: int, m: int, length: int) -> int:
    return (n * n - (2 * m + length - 1)) // 2


@lru_cache(maxsize=None)
def ideal_map(n: int):
    paths = research.enumerate_paths(n)
    return {research.path_cells(word): word for word in paths}


def cell_interval_chain(lower: str, upper: str, order: str = "diagonal") -> list[str]:
    """Linearize the root-poset difference of two nested area-cell ideals.

    ``diagonal`` sorts by j-i.  Comparable distinct roots have strictly
    increasing j-i, so this is always a linear extension.  ``row`` and
    ``column`` are also valid root-poset linear extensions.
    """
    n = len(lower) // 2
    assert len(upper) == 2 * n
    low = research.path_cells(lower)
    high = research.path_cells(upper)
    assert low <= high, (lower, upper)
    cells = list(high - low)
    if order == "diagonal":
        cells.sort(key=lambda c: (c[1] - c[0], c[0], c[1]))
    elif order == "row":
        cells.sort(key=lambda c: (-c[0], c[1]))
    elif order == "column":
        cells.sort(key=lambda c: (c[1], -c[0]))
    else:
        raise ValueError(order)
    ideals = ideal_map(n)
    current = low
    out = [lower]
    for cell in cells:
        current = current | {cell}
        assert current in ideals, (lower, upper, cell)
        out.append(ideals[current])
    assert out[-1] == upper
    areas = [research.area(word) for word in out]
    assert areas == list(range(areas[0], areas[0] + len(out)))
    return out


def prefix_interval_chain(word: str, order: str = "diagonal") -> list[str]:
    """The explicit saturated interval from NE word to NN word."""
    return cell_interval_chain("NE" + word, "NN" + word, order)


def verify_prefix_embeddings(max_n: int = 8) -> dict:
    """Exhaustively check the general prefix theorem through ``max_n``."""
    words_checked = 0
    covers_checked = 0
    for old_n in range(0, max_n):
        new_n = old_n + 1
        old_paths = research.enumerate_paths(old_n)
        new_legal = set(research.enumerate_paths(new_n))
        for word in old_paths:
            low, high = "NE" + word, "NN" + word
            assert low in new_legal and high in new_legal
            assert research.area(low) == research.area(word)
            assert research.area(high) == research.area(word) + 2 * new_n - 1
            chain = prefix_interval_chain(word)
            assert len(chain) == 2 * new_n
            assert chain[0] == low and chain[-1] == high
            for upper in research.local_covers(word):
                covers_checked += 1
                assert "NE" + upper in research.local_covers(low, new_legal)
                assert "NN" + upper in research.local_covers(high, new_legal)
            words_checked += 1
    return {
        "old_orders": [0, max_n - 1],
        "words_checked": words_checked,
        "old_covers_checked": covers_checked,
        "NE_area_shift": 0,
        "NN_area_shift": "2*n-1",
        "explicit_saturated_intervals": True,
    }


def verify_two_step_lemma(max_n: int = 8) -> dict:
    """Check cells(PEU) subset cells(PNU) and the exact area difference."""
    pairs = 0
    for n in range(1, max_n + 1):
        legal = set(research.enumerate_paths(n))
        for lower in legal:
            x = y = 0
            for position, step in enumerate(lower):
                if step == "E" and y - x == 2:
                    upper = lower[:position] + "N" + lower[position + 1:]
                    if upper in legal:
                        assert research.path_cells(lower) <= research.path_cells(upper)
                        assert research.area(upper) - research.area(lower) == 2 * (n - x - 1)
                        cell_interval_chain(lower, upper)
                        pairs += 1
                if step == "N":
                    y += 1
                else:
                    x += 1
    return {"max_n": max_n, "PEU_PNU_pairs": pairs, "all_checks_passed": True}


def load_cases(path: str | Path) -> dict[int, list[dict]]:
    raw = json.loads(Path(path).read_text())
    assert "cases" in raw
    return {int(n): chains for n, chains in raw["cases"].items()}


def verify_recursive_cases(cases: dict[int, list[dict]], targets) -> list[dict]:
    results = []
    for n, chains in sorted(cases.items()):
        base = research.verify_decomposition(n, chains, targets[n])
        if n - 1 not in cases:
            results.append({**base, "recursive_anchors": None})
            continue
        old_chains = cases[n - 1]
        anchored = []
        for old in old_chains:
            r = r_parameter(n - 1, int(old["m"]), int(old["L"]))
            if r > n - 2:
                continue
            old_length = int(old["L"])
            low = ["NE" + word for word in old["paths"]]
            matches = [
                chain for chain in chains
                if int(chain["m"]) == int(old["m"])
                and int(chain["L"]) == old_length + 2 * n - 1
                and chain["paths"][:old_length] == low
            ]
            assert len(matches) == 1, (n, old["m"], old_length, len(matches))
            assert matches[0]["paths"][-1] == "NN" + old["paths"][-1]
            anchored.append((r, int(old["m"])))
        results.append({**base, "recursive_anchors": len(anchored), "anchor_details": anchored})
    return results


def solve_grouped_flow(n: int, target, previous_chains: list[dict] | None = None,
                       time_limit: float = 300.0, workers: int = 8):
    """Solve a target-guided chain flow, eliminating chain-copy symmetry.

    Each distinct (m,L) is one integral flow with multiplicity equal to its
    number of copies.  If ``previous_chains`` is supplied, every old chain with
    r <= n-2 contributes only two natural anchors: its complete NE prefix and
    its NN top.  No extension path is fixed in advance.
    """
    try:
        from ortools.sat.python import cp_model
    except ImportError as exc:
        raise RuntimeError("Re-solving requires the optional ortools dependency") from exc

    params = collections.Counter(research.sl2_decompose(target))
    keys = list(params)
    key_index = {key: k for k, key in enumerate(keys)}
    paths = research.enumerate_paths(n)
    areas = {word: research.area(word) for word in paths}
    by_area = collections.defaultdict(list)
    for word in paths:
        by_area[areas[word]].append(word)
    predecessors = {word: [] for word in paths}
    successors = {word: [] for word in paths}
    for lower in paths:
        for upper in research.local_covers(lower):
            successors[lower].append(upper)
            predecessors[upper].append(lower)

    model = cp_model.CpModel()
    x = {}
    y = {}
    for k, (m, length) in enumerate(keys):
        constant = 2 * m + length - 1
        for a in range(m, m + length):
            for word in by_area[a]:
                if target.get((a, constant - a), 0) > 0:
                    x[word, k] = model.NewBoolVar(f"x_{k}_{word}")
    for word in paths:
        model.AddExactlyOne(x[word, k] for k in range(len(keys)) if (word, k) in x)

    for k, (m, length) in enumerate(keys):
        multiplicity = params[m, length]
        for a in range(m, m + length):
            model.Add(sum(x[word, k] for word in by_area[a] if (word, k) in x) == multiplicity)
        for a in range(m, m + length - 1):
            for lower in by_area[a]:
                if (lower, k) not in x:
                    continue
                for upper in successors[lower]:
                    if (upper, k) in x:
                        y[lower, upper, k] = model.NewBoolVar(f"y_{k}_{lower}_{upper}")
        for word in paths:
            if (word, k) not in x:
                continue
            a = areas[word]
            if a > m:
                model.Add(sum(y[lower, word, k] for lower in predecessors[word]
                              if (lower, word, k) in y) == x[word, k])
            if a < m + length - 1:
                model.Add(sum(y[word, upper, k] for upper in successors[word]
                              if (word, upper, k) in y) == x[word, k])

    anchored = []
    if previous_chains is not None:
        for old in previous_chains:
            old_m, old_length = int(old["m"]), int(old["L"])
            if r_parameter(n - 1, old_m, old_length) > n - 2:
                continue
            key = (old_m, old_length + 2 * n - 1)
            assert key in key_index, (n, key)
            k = key_index[key]
            for old_word in old["paths"]:
                model.Add(x["NE" + old_word, k] == 1)
            model.Add(x["NN" + old["paths"][-1], k] == 1)
            anchored.append(old)

    print(
        f"grouped flow n={n}: groups={len(keys)} copies={sum(params.values())} "
        f"x={len(x)} y={len(y)} constraints={len(model.Proto().constraints)} "
        f"anchored_old_chains={len(anchored)}",
        flush=True,
    )
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = float(time_limit)
    solver.parameters.num_search_workers = int(workers)
    solver.parameters.log_search_progress = False
    started = time.time()
    status = solver.Solve(model)
    print(
        f"status={solver.StatusName(status)} elapsed={time.time() - started:.3f}s "
        f"branches={solver.NumBranches()} conflicts={solver.NumConflicts()}",
        flush=True,
    )
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None

    chains = []
    for k, (m, length) in enumerate(keys):
        made = []
        starts = [word for word in by_area[m]
                  if (word, k) in x and solver.Value(x[word, k])]
        for start in starts:
            path = [start]
            while areas[path[-1]] < m + length - 1:
                lower = path[-1]
                outgoing = [upper for upper in successors[lower]
                            if (lower, upper, k) in y and solver.Value(y[lower, upper, k])]
                assert len(outgoing) == 1, (m, length, lower, outgoing)
                path.append(outgoing[0])
            made.append({
                "m": m,
                "L": length,
                "r": r_parameter(n, m, length),
                "paths": path,
            })
        assert len(made) == params[m, length]
        chains.extend(made)

    for old in anchored:
        old_length = int(old["L"])
        low_start = "NE" + old["paths"][0]
        matches = [chain for chain in chains if chain["paths"][0] == low_start]
        assert len(matches) == 1
        assert matches[0]["paths"][:old_length] == ["NE" + word for word in old["paths"]]
        assert matches[0]["paths"][-1] == "NN" + old["paths"][-1]
    verification = research.verify_decomposition(n, chains, target)
    print(f"VERIFIED {verification}", flush=True)
    return {"n": n, "chains": chains, "method": "NE prefixes and NN tops; grouped integral flow",
            "verified_against_supplied_target": verification}


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("prefixes", "lemma", "verify", "solve"))
    parser.add_argument("--polynomials", default=str(Path(__file__).resolve().parents[3] / "data" / "polynomials.json"))
    parser.add_argument("--decompositions", default=str(Path(__file__).resolve().parents[3] / "见证/分解/recursive-decompositions.json"))
    parser.add_argument("--n", type=int)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--time-limit", type=float, default=300.0)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--save")
    args = parser.parse_args()

    if args.command == "prefixes":
        print(verify_prefix_embeddings(args.max_n))
        return
    if args.command == "lemma":
        print(verify_two_step_lemma(args.max_n))
        return

    targets = research.load_targets(args.polynomials)
    if args.command == "verify":
        for result in verify_recursive_cases(load_cases(args.decompositions), targets):
            print(result)
        return

    if args.n is None:
        parser.error("solve requires --n")
    previous = None
    decomposition_path = Path(args.decompositions)
    if decomposition_path.exists():
        cases = load_cases(decomposition_path)
        previous = cases.get(args.n - 1)
    result = solve_grouped_flow(args.n, targets[args.n], previous, args.time_limit, args.workers)
    if result is not None and args.save:
        Path(args.save).write_text(json.dumps(result, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
