#!/usr/bin/env python3
"""Inversion-defect reformulation and explicit candidate tests.

No bijection or local defect in this file is claimed to solve the area-partner
problem.  The chain-start identity is general; the candidate mappings are
included because their small-n successes or failures are reproducible evidence.
"""

from __future__ import annotations

import argparse
import collections
import itertools
import json
from pathlib import Path

from typeb.core import research


CounterAB = collections.Counter[tuple[int, int]]


def binary_words(n: int) -> list[str]:
    """All words with n N's and n E's, in N-first lexicographic order."""
    words = []
    for north_positions in itertools.combinations(range(2 * n), n):
        word = ["E"] * (2 * n)
        for position in north_positions:
            word[position] = "N"
        words.append("".join(word))
    return sorted(words, key=n_first_key)


def n_first_key(word: str) -> tuple[int, ...]:
    return tuple(0 if step == "N" else 1 for step in word)


def inversion_ne(word: str) -> int:
    """Number of pairs (i,j), i<j, with w_i=N and w_j=E."""
    north_before = 0
    inversions = 0
    for step in word:
        if step == "N":
            north_before += 1
        else:
            inversions += north_before
    return inversions


def defect(path: str, bridge: str) -> int:
    return inversion_ne(bridge) - research.area(path)


def statistic_from_inversion(path: str, bridge: str) -> int:
    """s=n^2+area-2I=n^2-area-2r, where r=I-area."""
    n = len(path) // 2
    return n * n + research.area(path) - 2 * inversion_ne(bridge)


def polynomial_from_mapping(n: int, mapping: dict[str, str]) -> CounterAB:
    polynomial: CounterAB = collections.Counter()
    for path, bridge in mapping.items():
        polynomial[research.area(path), statistic_from_inversion(path, bridge)] += 1
    return polynomial


def lexicographic_mapping(n: int) -> dict[str, str]:
    """Pair N-first lexicographic lists of meanders and bridges by rank."""
    paths = sorted(research.enumerate_paths(n), key=n_first_key)
    bridges = binary_words(n)
    assert len(paths) == len(bridges)
    return dict(zip(paths, bridges))


def primitive_arch_image(bridge: str) -> str:
    """Standard negative-arch flip from a bridge to a nonnegative meander.

    Split at every return to height zero.  Reflect each negative primitive arch
    and replace its final down step by an up step.  N is up and E is down.
    """
    arches = []
    start = 0
    height = 0
    for index, step in enumerate(bridge):
        height += 1 if step == "N" else -1
        if height == 0:
            arches.append(bridge[start:index + 1])
            start = index + 1
    assert start == len(bridge)

    image = []
    for arch in arches:
        if arch[0] == "N":
            image.append(arch)
        else:
            flipped = "".join("N" if step == "E" else "E" for step in arch)
            image.append(flipped[:-1] + "N")
    return "".join(image)


def primitive_arch_mapping(n: int) -> dict[str, str]:
    """Inverse of primitive_arch_image, as a meander-to-bridge dictionary."""
    mapping = {}
    for bridge in binary_words(n):
        path = primitive_arch_image(bridge)
        assert path not in mapping
        mapping[path] = bridge
    assert set(mapping) == set(research.enumerate_paths(n))
    return mapping


def row_block_defect(path: str) -> int:
    """Rejected local candidate: sum n-1-b over row-support blocks [a,b]."""
    n = len(path) // 2
    support = sorted({i for i, _ in research.path_cells(path)})
    if not support:
        return 0
    blocks = []
    a = b = support[0]
    for i in support[1:]:
        if i == b + 1:
            b = i
        else:
            blocks.append((a, b))
            a = b = i
    blocks.append((a, b))
    return sum(max(0, n - 1 - b) for a, b in blocks)


def polynomial_from_row_blocks(n: int) -> CounterAB:
    polynomial: CounterAB = collections.Counter()
    for path in research.enumerate_paths(n):
        area = research.area(path)
        r = row_block_defect(path)
        polynomial[area, n * n - area - 2 * r] += 1
    return polynomial


def counter_differences(
    candidate: CounterAB, target: CounterAB, limit: int = 12
) -> dict:
    extra = candidate - target
    missing = target - candidate
    return {
        "match": candidate == target,
        "extra_count": sum(extra.values()),
        "missing_count": sum(missing.values()),
        "extra_examples": [[a, s, c] for (a, s), c in sorted(extra.items())[:limit]],
        "missing_examples": [[a, s, c] for (a, s), c in sorted(missing.items())[:limit]],
    }


def compare_mapping(n: int, mapping: dict[str, str], targets) -> dict:
    polynomial = polynomial_from_mapping(n, mapping)
    defects = [defect(path, bridge) for path, bridge in mapping.items()]
    statistics = [statistic_from_inversion(path, bridge)
                  for path, bridge in mapping.items()]
    report = {
        "n": n,
        "minimum_defect": min(defects),
        "maximum_defect": max(defects),
        "negative_defect_paths": sum(r < 0 for r in defects),
        "negative_statistic_paths": sum(s < 0 for s in statistics),
    }
    report.update(counter_differences(polynomial, targets[n]))
    return report


def expected_start_multiplicities(n: int) -> collections.Counter[int]:
    """g_M-g_{M-1} for M<=n^2/2, from the ordinary Gaussian binomial."""
    coefficients = research.central_gaussian_coefficients(n)
    expected: collections.Counter[int] = collections.Counter()
    for M in range(n * n // 2 + 1):
        previous = coefficients[M - 1] if M else 0
        multiplicity = coefficients[M] - previous
        if multiplicity:
            expected[M] = multiplicity
    return expected


def verify_chain_start_ranks(n: int, chains: list[dict]) -> dict:
    observed: collections.Counter[int] = collections.Counter()
    for chain in chains:
        m = chain["m"]
        length = chain["L"]
        r = chain["r"]
        start = m + r
        assert 2 * start + length == n * n + 1
        assert len(chain["paths"]) == length
        for index, path in enumerate(chain["paths"]):
            assert research.area(path) == m + index
        observed[start] += 1
    expected = expected_start_multiplicities(n)
    assert observed == expected, (n, observed, expected)
    return {
        "n": n,
        "chains": len(chains),
        "starts_match_gaussian_differences": True,
        "start_multiplicities": dict(sorted(observed.items())),
    }


def verify_single_cell_defects(n: int, chains: list[dict]) -> dict:
    labels = {}
    for chain in chains:
        for path in chain["paths"]:
            labels[path] = chain["r"]
    checked = 0
    for path in research.enumerate_paths(n):
        if research.area(path) != 1:
            continue
        cells = research.path_cells(path)
        assert len(cells) == 1
        (i, j), = cells
        assert j == i + 1
        assert labels[path] == n - 1 - i, (n, path, labels[path], i)
        checked += 1
    return {"n": n, "single_cell_paths": checked, "formula_r_equals_n_minus_1_minus_i": True}


def partition_start_count(k: int, stable_n: int | None = None) -> int:
    """Count pairs (r,lambda) with |lambda|=r and r+lambda_1=k."""
    count = 0
    for r in range(k + 1):
        if stable_n is not None and r > stable_n - 2:
            continue
        for partition in research.partitions(r):
            largest = partition[0] if partition else 0
            if r + largest == k:
                count += 1
    return count


def verify_stable_start_identity(n: int) -> dict:
    """Check the proved low-start identity and its first boundary defect."""
    coefficients = research.central_gaussian_coefficients(n)
    for k in range(n):
        expected = coefficients[k] - (coefficients[k - 1] if k else 0)
        assert partition_start_count(k) == expected
        assert partition_start_count(k, n) == expected
    all_at_boundary = partition_start_count(n)
    stable_at_boundary = partition_start_count(n, n)
    boundary_expected = coefficients[n] - coefficients[n - 1]
    assert all_at_boundary == boundary_expected
    assert stable_at_boundary == boundary_expected - 1
    return {
        "n": n,
        "stable_range": f"0<=k<={n - 1}",
        "boundary_k": n,
        "all_partition_starts": all_at_boundary,
        "gaussian_difference_at_boundary": boundary_expected,
        "stable_starts": stable_at_boundary,
        "stable_boundary_defect": 1,
    }


def target_string_counts(n: int, targets) -> collections.Counter[tuple[int, int]]:
    """Return multiplicities of (k,m)=(m+r,m) in the actual target strings."""
    result: collections.Counter[tuple[int, int]] = collections.Counter()
    for m, length in research.sl2_decompose(targets[n]):
        center = 2 * m + length - 1
        r = (n * n - center) // 2
        assert n * n - 2 * r == center
        result[(m + r, m)] += 1
    return result


def verify_string_specializations(
    n: int, strings_km: collections.Counter[tuple[int, int]], targets
) -> dict:
    """Verify both area marginals and the q^(2I) Gaussian specialization."""
    strings = []
    gaussian: collections.Counter[int] = collections.Counter()
    for (k, m), multiplicity in strings_km.items():
        assert 0 <= m <= k <= n * n // 2
        length = n * n + 1 - 2 * k
        assert length >= 1
        strings.extend([(m, length)] * multiplicity)
        for rank in range(k, n * n - k + 1):
            gaussian[rank] += multiplicity
    polynomial = research.polynomial_from_strings(strings)
    area_marginal: collections.Counter[int] = collections.Counter()
    s_marginal: collections.Counter[int] = collections.Counter()
    for (area, s), coefficient in polynomial.items():
        area_marginal[area] += coefficient
        s_marginal[s] += coefficient
    target_area: collections.Counter[int] = collections.Counter()
    for (area, _), coefficient in targets[n].items():
        target_area[area] += coefficient
    expected_gaussian = {
        rank: coefficient
        for rank, coefficient in enumerate(research.central_gaussian_coefficients(n))
        if coefficient
    }
    assert area_marginal == target_area
    assert s_marginal == target_area
    assert dict(gaussian) == expected_gaussian
    return {
        "n": n,
        "strings": len(strings),
        "parameter_types": len(strings_km),
        "area_marginal": True,
        "s_marginal": True,
        "gaussian_specialization": True,
        "qt_symmetric": all(
            coefficient == polynomial.get((s, area), 0)
            for (area, s), coefficient in polynomial.items()
        ),
        "full_polynomial_matches_target": polynomial == targets[n],
    }


def verify_specialization_nonuniqueness(path: str | Path, targets) -> dict:
    raw = json.loads(Path(path).read_text())
    n = raw["n"]
    known = target_string_counts(n, targets)

    def read_changes(key: str) -> collections.Counter[tuple[int, int]]:
        return collections.Counter({
            (int(k), int(m)): int(multiplicity)
            for k, m, multiplicity in raw[key]
        })

    removed = read_changes("removed_km")
    added = read_changes("added_km")
    assert all(multiplicity > 0 for multiplicity in removed.values())
    assert all(multiplicity > 0 for multiplicity in added.values())
    assert all(known[key] >= multiplicity for key, multiplicity in removed.items())
    assert sum(removed.values()) == sum(added.values())

    baseline = verify_string_specializations(n, known, targets)
    assert baseline["full_polynomial_matches_target"]
    alternative = known - removed + added
    assert all(multiplicity >= 0 for multiplicity in alternative.values())
    assert alternative != known
    report = verify_string_specializations(n, alternative, targets)
    assert report["qt_symmetric"]
    assert not report["full_polynomial_matches_target"]
    report.update({
        "differs_from_target_strings": True,
        "full_polynomial_differs_from_target": True,
        "removed_strings": sum(removed.values()),
        "added_strings": sum(added.values()),
        "shared_strings": sum((known & alternative).values()),
    })
    return report


def load_cases(path: str | Path) -> dict[int, list[dict]]:
    raw = json.loads(Path(path).read_text())
    return {int(n): chains for n, chains in raw["cases"].items()}


def run(max_n: int, selected: set[str] | None = None) -> dict:
    base = Path(__file__).resolve().parents[3]
    cases = load_cases(base / "见证/分解/recursive-decompositions.json")
    targets = research.load_targets(base / "data" / "polynomials.json")
    selected = selected or {
        "starts", "single-cell", "stable", "nonunique", "lex", "arch", "row-blocks"
    }
    report = {}

    if "starts" in selected or "single-cell" in selected:
        structural = []
        for n in range(2, max_n + 1):
            item = {"n": n}
            if "starts" in selected:
                item["starts"] = verify_chain_start_ranks(n, cases[n])
            if "single-cell" in selected:
                item["single_cell"] = verify_single_cell_defects(n, cases[n])
            structural.append(item)
        report["structural"] = structural

    if "stable" in selected:
        report["stable_start_identity"] = [
            verify_stable_start_identity(n)
            for n in range(2, max_n + 1)
        ]
    if "nonunique" in selected:
        report["specialization_nonuniqueness"] = (
            verify_specialization_nonuniqueness(
                base / "见证/反例/specialization-nonuniqueness.json",
                targets,
            )
        )

    if "lex" in selected:
        report["lexicographic"] = [
            compare_mapping(n, lexicographic_mapping(n), targets)
            for n in range(2, max_n + 1)
        ]
    if "arch" in selected:
        report["primitive_arch"] = [
            compare_mapping(n, primitive_arch_mapping(n), targets)
            for n in range(2, max_n + 1)
        ]
    if "row-blocks" in selected:
        report["row_blocks"] = []
        for n in range(2, max_n + 1):
            item = {"n": n}
            item.update(counter_differences(polynomial_from_row_blocks(n), targets[n]))
            report["row_blocks"].append(item)
    return report


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "command",
        choices=[
            "all", "starts", "single-cell", "stable", "nonunique",
            "lex", "arch", "row-blocks",
        ],
        nargs="?",
        default="all",
    )
    parser.add_argument("--max-n", type=int, default=6)
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    selected = None if args.command == "all" else {args.command}
    report = run(args.max_n, selected)
    text = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.save:
        args.save.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
