#!/usr/bin/env python3
"""Explicit rowmotion orbit through the singleton root {(n-1,n)}.

Round 46 gives closed N-block words, complement generators, root ideals,
areas and E-counts for this orbit.  The general assertions are proved in
文档/定理/单格根行运动轨道.md.  Finite executions are regressions only.

No target coefficient, solver, old chain family, or credential is read.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.rowmotion import central_dynamics as cd
from typeb.core import research


Cell = tuple[int, int]


class VerificationError(ValueError):
    """An explicit-word, transition, formula, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_digest(records: object) -> str:
    text = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(text.encode()).hexdigest()


def validate_index(n: int, t: int) -> None:
    require(type(n) is int and n >= 1, n)
    require(type(t) is int and 0 <= t < 2 * n, (n, t))


def word_from_blocks(blocks: tuple[int, ...] | list[int]) -> str:
    require(len(blocks) >= 1 and all(type(a) is int and a >= 0 for a in blocks), blocks)
    return "E".join("N" * a for a in blocks)


def singleton_blocks(n: int, t: int) -> tuple[int, ...]:
    """N-block signature [a_0,...,a_e] of the candidate orbit word V_(n,t)."""
    validate_index(n, t)
    if t == 0:
        return (1,) * (n - 1) + (2,)
    if t <= n - 1:
        # ceil(t/2)-1 = (t+1)//2-1; epsilon_t = 1 exactly for even t.
        return tuple(
            [t + 1]
            + [1] * (n - t - 1)
            + [0]
            + [1] * ((t + 1) // 2 - 1)
            + [int(t % 2 == 0)]
        )
    if t <= 2 * n - 2:
        s = t - n
        m = n - s
        h = (m - 2) // 2
        eta = int(m % 2 == 1)
        return tuple([s + 1, n] + [1] * h + ([0] if eta else []))
    return tuple([n] + [0] * n)


def singleton_word(n: int, t: int) -> str:
    validate_index(n, t)
    return word_from_blocks(singleton_blocks(n, t))


def singleton_orbit(n: int) -> list[str]:
    require(type(n) is int and n >= 1, n)
    return [singleton_word(n, t) for t in range(2 * n)]


def singleton_e_count(n: int, t: int) -> int:
    validate_index(n, t)
    if t == 0:
        return n - 1
    if t == 2 * n - 1:
        return n
    return n - t // 2


def singleton_area(n: int, t: int) -> int:
    validate_index(n, t)
    if t == 0:
        return 1
    if t <= n - 1:
        return t * (n - 1) - (t - 1) * (t - 1) // 4
    if t <= 2 * n - 2:
        m = 2 * n - t
        e = (m + 1) // 2
        return n * n - n + 1 - e * e - (e if m % 2 == 0 else 0)
    return n * (n - 1) // 2


def singleton_period(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return 2 if n == 2 else 2 * n


def validate_path_word(n: int, word: str) -> None:
    require(type(word) is str and len(word) == 2 * n and set(word) <= {"N", "E"}, (n, word))
    x = y = 0
    for step in word:
        require(y >= x, (n, word, x, y))
        if step == "N":
            y += 1
        else:
            require(y > x, (n, word, x, y))
            x += 1
    require(x + y == 2 * n and y >= x, (n, word, x, y))


def closed_ideal(n: int, t: int) -> frozenset[Cell]:
    """The proved row-interval form of I(V_(n,t)); no path enumeration."""
    validate_index(n, t)
    cells: set[Cell] = set()

    def row(j: int, lo: int, hi: int) -> None:
        cells.update((i, j) for i in range(lo, hi + 1))

    if t == 0:
        return frozenset({(n - 1, n)})
    if t <= n - 1:
        for j in range(1, n):
            row(j, max(0, j - t), j - 1)
        for u in range(t // 2):
            row(n + u, n - t + u + 1, n - u - 1)
        return frozenset(cells)
    if t <= 2 * n - 2:
        s = t - n
        m = n - s
        h = (m - 2) // 2
        for j in range(1, s + 1):
            row(j, 0, j - 1)
        for j in range(s + 1, n):
            row(j, 1, j - 1)
        for j in range(n, n + s + 1):
            row(j, 1, 2 * n - j - 1)
        for u in range(1, h + 1):
            row(n + s + u, u + 1, m - u - 1)
        return frozenset(cells)
    for j in range(1, n):
        row(j, 0, j - 1)
    return frozenset(cells)


def expected_generators(n: int, t: int) -> frozenset[Cell]:
    """Closed form of the minimal roots in the complement of I(V_(n,t))."""
    validate_index(n, t)
    if t <= n - 1:
        first = {(i, i + t + 1) for i in range(n - t - 1)}
        second = {(n - t + u, n + u) for u in range((t + 1) // 2)}
        return frozenset(first | second)
    if t <= 2 * n - 2:
        s = t - n
        e = (n - s + 1) // 2
        return frozenset({(0, s + 1)} | {(i, n + s + i) for i in range(1, e)})
    return frozenset({(n - 1, n)})


def generated_ideal(n: int, generators: frozenset[Cell]) -> frozenset[Cell]:
    """Downward ideal generated by roots, using a prefix-maximum sweep.

    (i,j) is below (a,b) exactly when i>=a and j<=b.  Thus for fixed i only
    the largest b among generators with a<=i is needed.
    """
    require(type(n) is int and n >= 1, n)
    poset = research.root_poset_cells(n)
    require(generators <= poset, (n, generators - poset))
    reach = [-1] * (2 * n)
    for a, b in generators:
        reach[a] = max(reach[a], b)
    for i in range(1, 2 * n):
        reach[i] = max(reach[i], reach[i - 1])
    return frozenset((i, j) for i, j in poset if j <= reach[i])


def verify_closed_formulas(max_n: int = 60) -> dict:
    """Check explicit words and formulas; this is not the arbitrary-n proof."""
    require(type(max_n) is int and 2 <= max_n <= 100, max_n)
    words_checked = 0
    distinct_words_checked = 0
    for n in range(1, max_n + 1):
        words = singleton_orbit(n)
        require(len(set(words)) == singleton_period(n), (n, "period"))
        distinct_words_checked += len(set(words))
        if n == 2:
            require(words[0] == words[2] == "NENN", words)
            require(words[1] == words[3] == "NNEE", words)
        for t, word in enumerate(words):
            blocks = singleton_blocks(n, t)
            e = len(blocks) - 1
            validate_path_word(n, word)
            require(word == word_from_blocks(blocks), (n, t, "blocks"))
            require(word.count("E") == e == singleton_e_count(n, t), (n, t, "E"))
            block_area = n * n - e * (e + 1) // 2 - sum(i * a for i, a in enumerate(blocks))
            require(block_area == research.area(word) == singleton_area(n, t), (n, t, "area"))
            words_checked += 1
    return {
        "orders_checked": [1, max_n],
        "orders_count": max_n,
        "words_checked": words_checked,
        "distinct_words_checked": distinct_words_checked,
        "interior_E_formula": "e(V_n,t)=n-floor(t/2) for 1<=t<=2n-2",
        "first_segment_area": "t*(n-1)-floor((t-1)^2/4)",
        "second_segment_area": "n^2-n+1-e^2-(e if 2n-t is even else 0)",
        "order_two_exception": "V_2,0=V_2,2=NENN and V_2,1=V_2,3=NNEE; period 2",
        "finite_checks_are_not_general_proof": True,
    }


def verify_transition_order(n: int) -> dict:
    """Cross-check every proved transition against the independent rowmotion code."""
    require(type(n) is int and 1 <= n <= 16, n)
    words = singleton_orbit(n)
    ideals = [research.path_cells(word) for word in words]
    poset = research.root_poset_cells(n)
    below, _ = cd.relation_data(poset)
    records = []
    for t, word in enumerate(words):
        ideal = ideals[t]
        following = ideals[(t + 1) % (2 * n)]
        require(ideal == closed_ideal(n, t), (n, t, "closed ideal"))
        outside = poset - ideal
        actual_generators = frozenset(p for p in outside if not (below[p] & outside))
        generators = expected_generators(n, t)
        require(generators == actual_generators, (n, t, "complement generators"))
        require(generated_ideal(n, generators) == following, (n, t, "generated ideal"))
        require(cd.rowmotion(ideal, poset, below) == following, (n, t, "rowmotion"))
        records.append({
            "t": t,
            "word": word,
            "area": singleton_area(n, t),
            "E_count": singleton_e_count(n, t),
            "generators": sorted(generators),
            "next_word": words[(t + 1) % (2 * n)],
        })
    return {
        "n": n,
        "transitions": 2 * n,
        "closed_ideal_checks": 2 * n,
        "minimal_complement_checks": 2 * n,
        "generated_ideal_checks": 2 * n,
        "independent_rowmotion_checks": 2 * n,
        "distinct_words": len(set(words)),
        "period": singleton_period(n),
        "transition_records_sha256": canonical_digest(records),
    }


def build_analysis(case_max_n: int = 10, formula_max_n: int = 60) -> dict:
    require(type(case_max_n) is int and 2 <= case_max_n <= 16, case_max_n)
    require(type(formula_max_n) is int and 2 <= formula_max_n <= 100, formula_max_n)
    return {
        "metadata": {
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "old_official_family_modified": False,
            "general_proof": "文档/定理/单格根行运动轨道.md",
            "arbitrary_order_explicit_orbit_for_n_at_least_3": True,
            "order_two_period": 2,
            "finite_regressions_are_not_general_proofs": True,
            "new_chains_added": 0,
            "coverage_or_string_parameters_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
        },
        "generation": {"case_max_n": case_max_n, "formula_max_n": formula_max_n},
        "closed_formula_regression": verify_closed_formulas(formula_max_n),
        "transition_regression": [verify_transition_order(n) for n in range(1, case_max_n + 1)],
    }


def verify_witness(path: str | Path) -> dict:
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    generation = raw.get("generation", {})
    rebuilt = build_analysis(generation.get("case_max_n"), generation.get("formula_max_n"))
    require(raw == rebuilt, "saved witness differs from deterministic reconstruction")
    return rebuilt["closed_formula_regression"]


def main() -> None:
    if not __debug__:
        raise VerificationError("optimized mode is refused; explicit checks must remain active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case-max-n", type=int, default=10)
    parser.add_argument("--formula-max-n", type=int, default=60)
    parser.add_argument("--output")
    parser.add_argument("--verify")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args()
    if args.verify:
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    output = Path(args.output) if args.output else None
    if output is not None and output.exists() and not args.force:
        raise VerificationError("refusing to overwrite an existing output without --force")
    result = build_analysis(args.case_max_n, args.formula_max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if output is None:
        print(text)
    else:
        output.write_text(text, encoding="utf-8")
        print(json.dumps({"output": str(output), "sha256": hashlib.sha256(text.encode()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
