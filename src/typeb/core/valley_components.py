#!/usr/bin/env python3
"""Valley components, q-ballot polynomials, and defect-edge obstructions.

General results implemented here
--------------------------------
For a type B ballot path D, let I(D) count pairs N before E and let e(D) be
its number of E steps.  Every valley cover EN->NE preserves e and increases
both I and area by one.  Thus each fixed-e valley component has constant
r_e=I-area.  The component has unique area extrema

    U_e=(NE)^e N^(2n-2e),       V_e=N^(2n-e) E^e,

with area bounds (n-e)^2 and n^2-binomial(e+1,2), and

    r_e=2*n*e-binomial(e,2)-n^2.

The q-inversion polynomial B_{a,b} of ballot words with a N's and b E's obeys

    B_{a,b}=B_{a-1,b}+q^a B_{a,b-1}  (a>=b),

so component area polynomials are q^(-r_e) B_{2n-e,e}.

Evidence boundary
-----------------
The Gaussian-shift infeasibility results saved by this module are historical
finite exact-cover computations.  src/typeb/core/shift_obstruction.py now supplies a general
low-coefficient proof for every n>=4, independently of these solver statuses.
Likewise, classical-statistic edge counts use the published low-order targets
only as necessary-condition tests.  Neither part is presented as a partner
construction.  A statistic making every cover good would have to be area plus
a constant; useful chain rules must select a proper subset of final E->N flips.
"""

from __future__ import annotations

import argparse
import collections
import json
import math
from functools import lru_cache
from pathlib import Path
from typing import Callable

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

from typeb.core import defect
from typeb.core import research
from typeb.core import zeta_maps


def inversion(path: str) -> int:
    return defect.inversion_ne(path)


def component_r(n: int, e: int) -> int:
    assert 0 <= e <= n
    return 2 * n * e - math.comb(e, 2) - n * n


def component_area_bounds(n: int, e: int) -> tuple[int, int]:
    assert 0 <= e <= n
    return (n - e) ** 2, n * n - math.comb(e + 1, 2)


def component_span(n: int, e: int) -> int:
    lower, upper = component_area_bounds(n, e)
    return upper - lower + 1


def lower_word(n: int, e: int) -> str:
    return "NE" * e + "N" * (2 * n - 2 * e)


def upper_word(n: int, e: int) -> str:
    return "N" * (2 * n - e) + "E" * e


def valley_neighbors(path: str) -> list[str]:
    """All legal valley moves in both directions."""
    result = []
    for i in range(len(path) - 1):
        if path[i : i + 2] == "EN":
            result.append(path[:i] + "NE" + path[i + 2 :])
        elif path[i : i + 2] == "NE":
            candidate = path[:i] + "EN" + path[i + 2 :]
            # A reverse adjacent swap is not automatically ballot-legal.
            x = y = 0
            legal = True
            for step in candidate:
                x += step == "E"
                y += step == "N"
                if x > y:
                    legal = False
                    break
            if legal:
                result.append(candidate)
    return result


def valley_component(path: str) -> set[str]:
    """Return the undirected fixed-e valley component by exhaustive search."""
    n = len(path) // 2
    legal_paths = set(research.enumerate_paths(n))
    seen = {path}
    stack = [path]
    while stack:
        current = stack.pop()
        for neighbor in valley_neighbors(current):
            assert neighbor in legal_paths
            if neighbor not in seen:
                seen.add(neighbor)
                stack.append(neighbor)
    return seen


def _trim(coefficients: list[int] | tuple[int, ...]) -> tuple[int, ...]:
    result = list(coefficients)
    while result and result[-1] == 0:
        result.pop()
    return tuple(result)


def _add(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    result = [0] * max(len(left), len(right))
    for i, coefficient in enumerate(left):
        result[i] += coefficient
    for i, coefficient in enumerate(right):
        result[i] += coefficient
    return _trim(result)


def _shift(coefficients: tuple[int, ...], amount: int) -> tuple[int, ...]:
    if not coefficients:
        return ()
    return (0,) * amount + coefficients


@lru_cache(maxsize=None)
def ballot_inv_coefficients(a: int, b: int) -> tuple[int, ...]:
    """Coefficients of B_{a,b}, the ballot-word q-inversion polynomial."""
    if a < 0 or b < 0 or a < b:
        return ()
    if b == 0:
        return (1,)
    return _add(
        ballot_inv_coefficients(a - 1, b),
        _shift(ballot_inv_coefficients(a, b - 1), a),
    )


def distribution_from_coefficients(
    coefficients: tuple[int, ...]
) -> collections.Counter[int]:
    return collections.Counter({
        exponent: coefficient
        for exponent, coefficient in enumerate(coefficients)
        if coefficient
    })


def component_inv_distribution(n: int, e: int) -> collections.Counter[int]:
    return distribution_from_coefficients(ballot_inv_coefficients(2 * n - e, e))


def component_area_distribution(n: int, e: int) -> collections.Counter[int]:
    shift = component_r(n, e)
    return collections.Counter({
        inversion - shift: coefficient
        for inversion, coefficient in component_inv_distribution(n, e).items()
    })


def verify_component_theorem(max_n: int = 8) -> list[dict]:
    """Finite regression for the general component formulas proved in docs."""
    reports = []
    for n in range(1, max_n + 1):
        paths = research.enumerate_paths(n)
        total_area = collections.Counter()
        for e in range(n + 1):
            component = [path for path in paths if path.count("E") == e]
            assert component
            r_values = {inversion(path) - research.area(path) for path in component}
            assert r_values == {component_r(n, e)}

            connected = valley_component(component[0])
            assert connected == set(component)
            assert lower_word(n, e) in component
            assert upper_word(n, e) in component

            lower, upper = component_area_bounds(n, e)
            areas = [research.area(path) for path in component]
            assert min(areas) == lower and max(areas) == upper
            assert research.area(lower_word(n, e)) == lower
            assert research.area(upper_word(n, e)) == upper
            assert sum(research.area(path) == lower for path in component) == 1
            assert sum(research.area(path) == upper for path in component) == 1

            direct_inv = collections.Counter(inversion(path) for path in component)
            recurrence_inv = component_inv_distribution(n, e)
            assert direct_inv == recurrence_inv
            direct_area = collections.Counter(areas)
            assert direct_area == component_area_distribution(n, e)
            total_area.update(direct_area)

            expected_size = math.comb(2 * n, e) - (
                math.comb(2 * n, e - 1) if e else 0
            )
            assert len(component) == expected_size
            reports.append({
                "n": n,
                "e": e,
                "size": len(component),
                "r": component_r(n, e),
                "area_min": lower,
                "area_max": upper,
                "area_span": component_span(n, e),
                "connected": True,
                "q_recurrence_matches": True,
            })
        assert total_area == collections.Counter(research.area(path) for path in paths)
    return reports


def verify_final_flip_formula(max_n: int = 8) -> int:
    """Check Delta I=-(2n-e) and the component-offset stitch formula."""
    checked = 0
    for n in range(1, max_n + 1):
        shifts = tuple(3 * e * e - e for e in range(n + 1))
        for path in research.enumerate_paths(n):
            if not path.endswith("E"):
                continue
            cover = path[:-1] + "N"
            assert cover in research.local_covers(path)
            e = path.count("E")
            assert inversion(cover) - inversion(path) == -(2 * n - e)
            assert research.area(cover) == research.area(path) + 1
            actual = shifted_inversion(cover, shifts) - shifted_inversion(path, shifts)
            assert actual == final_flip_stitch_delta(n, e, shifts)
            checked += 1
    return checked


def shifted_inversion(path: str, shifts: tuple[int, ...]) -> int:
    return inversion(path) + shifts[path.count("E")]


def shifted_candidate(
    n: int, shifts: tuple[int, ...]
) -> collections.Counter[tuple[int, int]]:
    polynomial = collections.Counter()
    for path in research.enumerate_paths(n):
        value = shifted_inversion(path, shifts)
        statistic = n * n + research.area(path) - 2 * value
        polynomial[research.area(path), statistic] += 1
    return +polynomial


def shifted_good_edges(n: int, shifts: tuple[int, ...]) -> list[tuple[str, str]]:
    result = []
    for path in research.enumerate_paths(n):
        value = shifted_inversion(path, shifts)
        for cover in research.local_covers(path):
            if shifted_inversion(cover, shifts) - value == 1:
                result.append((path, cover))
    return result


def final_flip_stitch_delta(n: int, e: int, shifts: tuple[int, ...]) -> int:
    """Delta F across a final E->N flip from component e to e-1."""
    assert 1 <= e <= n and len(shifts) == n + 1
    return -(2 * n - e) + shifts[e - 1] - shifts[e]


def enumerate_gaussian_shifts(n: int) -> list[tuple[int, ...]]:
    """Enumerate all component shifts giving the Gaussian marginal (small n)."""
    components = [component_inv_distribution(n, e) for e in range(n + 1)]
    target = zeta_maps.gaussian_distribution(n)
    possible = []
    for dist in components:
        lower, upper = min(dist), max(dist)
        possible.append(range(-lower, n * n - upper + 1))
    solutions = []

    def visit(e: int, remaining: collections.Counter, shifts: list[int]) -> None:
        if e == n + 1:
            if not +remaining:
                solutions.append(tuple(shifts))
            return
        for shift in possible[e]:
            moved = collections.Counter({
                value + shift: coefficient
                for value, coefficient in components[e].items()
            })
            if all(remaining[value] >= coefficient for value, coefficient in moved.items()):
                visit(e + 1, remaining - moved, shifts + [shift])

    visit(0, target, [])
    return solutions


def gaussian_shift_exact_cover(
    n: int, time_limit: float = 60.0
) -> dict:
    """Independent binary exact-cover model for the Gaussian-shift identity."""
    components = [component_inv_distribution(n, e) for e in range(n + 1)]
    columns = []
    for e, dist in enumerate(components):
        lower, upper = min(dist), max(dist)
        for shift in range(-lower, n * n - upper + 1):
            columns.append((e, shift))

    matrix = lil_matrix((n * n + 1 + n + 1, len(columns)), dtype=float)
    for column, (e, shift) in enumerate(columns):
        matrix[n * n + 1 + e, column] = 1
        for value, coefficient in components[e].items():
            matrix[value + shift, column] = coefficient
    target = research.central_gaussian_coefficients(n)
    rhs = np.array(list(target) + [1] * (n + 1), dtype=float)
    result = milp(
        np.zeros(len(columns)),
        integrality=np.ones(len(columns)),
        bounds=Bounds(0, 1),
        constraints=LinearConstraint(matrix.tocsr(), rhs, rhs),
        options={"time_limit": time_limit},
    )
    solution = None
    if result.x is not None:
        chosen = [columns[j] for j, value in enumerate(result.x) if value > 0.5]
        solution = [shift for e, shift in sorted(chosen)]
        reconstructed = [0] * (n * n + 1)
        for e, shift in chosen:
            for value, coefficient in components[e].items():
                reconstructed[value + shift] += coefficient
        assert reconstructed == list(target)
    return {
        "n": n,
        "status": int(result.status),
        "solver_message": result.message,
        "variables": len(columns),
        "solution": solution,
        "infeasible": result.status == 2,
        "time_limit_seconds": time_limit,
    }


def classical_statistics(n: int) -> dict[str, Callable[[str], int]]:
    """Mahonian word statistics and complements used in edge-count tests."""
    statistics: dict[str, Callable[[str], int]] = {
        "inv": defect.inversion_ne,
        "n2_minus_inv": lambda word: n * n - defect.inversion_ne(word),
        "maj": zeta_maps.major_ne,
        "n2_minus_maj": lambda word: n * n - zeta_maps.major_ne(word),
    }
    for letters in (("E", "N"), ("N", "E")):
        order = "E<N" if letters == ("E", "N") else "N<E"
        for name in ("mak", "mad"):
            statistics[f"{name}_{order}"] = (
                lambda word, letters=letters, name=name:
                zeta_maps.word_mak_mad(word, letters)[name]
            )
            statistics[f"n2_minus_{name}_{order}"] = (
                lambda word, n=n, letters=letters, name=name:
                n * n - zeta_maps.word_mak_mad(word, letters)[name]
            )
    return statistics


def good_edge_count(
    n: int,
    zeta: Callable[[str], str],
    statistic: Callable[[str], int],
) -> int:
    inverse = zeta_maps.inverse_zeta(n, zeta)
    count = 0
    for path in research.enumerate_paths(n):
        word = inverse[path]
        value = statistic(word)
        for cover in research.local_covers(path):
            if statistic(inverse[cover]) - value == 1:
                count += 1
    return count


def classical_good_edge_report(
    polynomials: Path, max_n: int = 4
) -> list[dict]:
    """Count Delta F=1 edges; a full chain family needs |E_n|-#strings."""
    targets = research.load_targets(polynomials)
    reports = []
    for kind, zeta in (("C", zeta_maps.zeta_c), ("B", zeta_maps.zeta_b)):
        for name in classical_statistics(1):
            orders = []
            for n in range(1, max_n + 1):
                statistic = classical_statistics(n)[name]
                good = good_edge_count(n, zeta, statistic)
                required = math.comb(2 * n, n) - len(
                    research.sl2_decompose(targets[n])
                )
                orders.append({
                    "n": n,
                    "good_edges": good,
                    "required_internal_edges": required,
                    "passes_global_count": good >= required,
                })
            # Every named classical candidate fails this necessary count by n=3.
            assert any(not row["passes_global_count"] for row in orders[:3])
            reports.append({
                "zeta": kind,
                "statistic": name,
                "orders": orders,
                "fails_by_n3": any(
                    not row["passes_global_count"] for row in orders[:3]
                ),
            })
    return reports


def shifted_solution_report(polynomials: Path) -> list[dict]:
    targets = research.load_targets(polynomials)
    expected_counts = {1: 2, 2: 4, 3: 2}
    reports = []
    for n in range(1, 4):
        solutions = enumerate_gaussian_shifts(n)
        assert len(solutions) == expected_counts[n]
        for shifts in solutions:
            candidate = shifted_candidate(n, shifts)
            good = shifted_good_edges(n, shifts)
            indegree = collections.Counter(upper for lower, upper in good)
            outdegree = collections.Counter(lower for lower, upper in good)
            exact = candidate == targets[n]
            if n == 1:
                assert exact == (shifts == (1, -1))
            else:
                assert not exact
            reports.append({
                "n": n,
                "shifts": list(shifts),
                "gaussian_marginal": True,
                "exact_joint_target": exact,
                "good_edges": len(good),
                "required_internal_edges": math.comb(2 * n, n)
                - len(research.sl2_decompose(targets[n])),
                "vertices_with_indegree_above_one": sum(
                    value > 1 for value in indegree.values()
                ),
                "vertices_with_outdegree_above_one": sum(
                    value > 1 for value in outdegree.values()
                ),
                "candidate": zeta_maps.counter_items(candidate),
            })
    return reports


def build_analysis(
    polynomials: Path, max_shift_n: int = 20, max_good_edge_n: int = 4
) -> dict:
    assert max_shift_n <= 20, "Higher orders require a new evidence review."
    # Independent non-MILP confirmation of the smallest infeasible order.
    assert enumerate_gaussian_shifts(4) == []
    shift_obstructions = []
    for n in range(4, max_shift_n + 1):
        result = gaussian_shift_exact_cover(n)
        assert result["status"] == 2, result
        shift_obstructions.append(result)
    return {
        "metadata": {
            "round": 12,
            "archive_date": "2026-11-28",
            "general_theorems": (
                "Fixed-e valley connectivity, r_e and area extrema, the q-ballot "
                "recurrence, and the component area-polynomial decomposition."
            ),
            "shift_boundary": (
                "Infeasibility for n=4..20 is a finite exact-cover computation, "
                "not a general-n impossibility theorem."
            ),
            "edge_count_boundary": (
                "Classical edge counts are necessary-condition tests using the "
                "published n<=4 targets, not target-independent constructions."
            ),
        },
        "component_regression": verify_component_theorem(5),
        "final_flip_edges_checked": verify_final_flip_formula(5),
        "independent_n4_shift_backtracking_solutions": 0,
        "gaussian_shift_solutions_n1_to_n3": shifted_solution_report(polynomials),
        "gaussian_shift_infeasibility": shift_obstructions,
        "classical_good_edge_counts": classical_good_edge_report(
            polynomials, max_good_edge_n
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    verify_parser = subparsers.add_parser("verify")
    verify_parser.add_argument("--max-n", type=int, default=8)

    analyze_parser = subparsers.add_parser("analyze")
    analyze_parser.add_argument(
        "--polynomials", type=Path, default=Path("data/polynomials.json")
    )
    analyze_parser.add_argument("--max-shift-n", type=int, default=20)
    analyze_parser.add_argument("--max-good-edge-n", type=int, default=4)
    analyze_parser.add_argument("--save", type=Path)

    args = parser.parse_args()
    if args.command == "verify":
        report = verify_component_theorem(args.max_n)
        print(json.dumps({
            "orders_checked": args.max_n,
            "component_rows": len(report),
            "final_flip_edges_checked": verify_final_flip_formula(args.max_n),
            "all_checks_passed": True,
            "components": report,
        }, ensure_ascii=False, indent=2))
        return

    report = build_analysis(
        args.polynomials, args.max_shift_n, args.max_good_edge_n
    )
    text = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.save:
        args.save.write_text(text)
        print(json.dumps({
            "saved": str(args.save),
            "shift_infeasible_orders": [
                row["n"] for row in report["gaussian_shift_infeasibility"]
            ],
            "small_shift_solutions": len(
                report["gaussian_shift_solutions_n1_to_n3"]
            ),
            "classical_statistic_zeta_pairs": len(
                report["classical_good_edge_counts"]
            ),
            "general_theorem_claimed_for_shift_obstruction": False,
        }, ensure_ascii=False, indent=2))
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
