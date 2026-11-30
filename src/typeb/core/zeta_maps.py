#!/usr/bin/env python3
"""Published type B/C zeta maps and reproducible rejected-candidate tests.

Evidence boundary
-----------------
The type C zeta and sweep maps, and the type B zeta map, are published
constructions.  This module only reproduces them and checks finite cases.
The type C dinv/area identity and the sweep/zeta equivalence are published
theorems, not new results of this project.  The explicit type B dinv formula
used here is a literature-proposed candidate; our checks through n=4 are not a
proof for general n.

None of the candidate partner statistics below solves the area-partner problem.
The file deliberately keeps exact counterexamples so that future rounds do not
mistake a Gaussian marginal, a small-n coincidence, or a solver-built chain for
a general construction.  No Denert statistic is implemented or claimed here:
the earlier scratch DEN code failed its mandatory Mahonian marginal and was
therefore invalid evidence.
"""

from __future__ import annotations

import argparse
import collections
import json
import math
from pathlib import Path
from typing import Callable, Iterable

from typeb.core import defect
from typeb.core import research


CounterAB = collections.Counter[tuple[int, int]]
Statistic = Callable[[str, str], int]


def balanced_words(n: int) -> list[str]:
    """All words with n N's and n E's (the set L_{n,n})."""
    return defect.binary_words(n)


def e_before(word: str) -> list[int]:
    """Return e_i, the number of E steps before the i-th N step."""
    result = []
    east = 0
    for step in word:
        if step == "E":
            east += 1
        else:
            result.append(east)
    return result


def area_vector_c(word: str) -> list[int]:
    """Scratch type C area vector a_i=i-e_i, with i starting at 1.

    The full paper's mu convention reverses this scratch vector.  All type C
    formulas in this module use the forward a convention consistently.
    """
    return [i - east for i, east in enumerate(e_before(word), start=1)]


def zeta_c_from_area(area_vector: list[int]) -> str:
    """Published type C zeta spelling rule on the scratch area vector."""
    n = len(area_vector)
    output: list[str] = []
    for i in range(n, -1, -1):
        for value in area_vector:
            if value == -i - 1:
                output.append("E")
            elif value == -i:
                output.append("N")
        for value in reversed(area_vector):
            if value == i + 1:
                output.append("E")
            elif value == i:
                output.append("N")
    word = "".join(output)
    assert len(word) == 2 * n
    return word


def zeta_c(word: str) -> str:
    return zeta_c_from_area(area_vector_c(word))


def dinv_c(area_vector: list[int]) -> int:
    """Type C dinv in the forward scratch a convention."""
    value = 0
    for i, left in enumerate(area_vector):
        for right in area_vector[i + 1 :]:
            value += left == right
            value += left == right + 1
            value += left == -right
            value += left == -right + 1
        value += left == 0
    return value


def sweep_data(word: str) -> list[tuple[int, str, int, str]]:
    """Return sorted (label, step, source index, kind) sweep records.

    Labels start at zero.  N adds 2n+1 and E subtracts 2n.  Positive labels
    use the preceding step with wrapped sign; the unique zero label contributes
    the special last-step record.  Source indices need not be distinct, so this
    is not a permutation of the ordinary step positions.
    """
    n = len(word) // 2
    labels = [0]
    for step in word[:-1]:
        labels.append(labels[-1] + (2 * n + 1 if step == "N" else -2 * n))
    records = []
    for i, label in enumerate(labels):
        if label < 0:
            records.append((label, word[i], i, "negative"))
        elif label > 0:
            records.append((-label, word[i - 1], i - 1, "positive-wrap"))
    records.append((-n, word[-1], len(word) - 1, "zero-special"))
    records.sort(key=lambda item: item[0])
    assert len(records) == 2 * n
    return records


def sweep_word(word: str) -> str:
    return "".join(item[1] for item in sweep_data(word))


def area_vector_b(word: str) -> list[int]:
    """Published type B area-vector convention mu_B."""
    lam = e_before(word)
    n = len(lam)
    if n % 4 in (0, 3):
        return [lam[i] - (i + 1) for i in range(n)]
    return (
        [lam[i] - (i + 1) for i in range(n - 1)]
        + [n + 1 - lam[-1]]
    )


def _s_plus(mu: list[int], j: int, reverse: bool = False) -> str:
    sequence = reversed(mu) if reverse else mu
    return "".join(
        "N" if value == j else "E" if value == j + 1 else ""
        for value in sequence
    )


def _s_minus(mu: list[int], j: int, reverse: bool = False) -> str:
    sequence = reversed(mu) if reverse else mu
    return "".join(
        "N" if value == -j else "E" if value == -j - 1 else ""
        for value in sequence
    )


def zeta_b(word: str) -> str:
    """Published type B zeta spelling rule."""
    mu = area_vector_b(word)
    n = len(mu)
    segments = []
    for j in range(2 * n, 0, -1):
        segments.extend([_s_minus(mu, j, True), _s_plus(mu, j)])
    final_positive = ("N" + _s_plus(mu, 0))[:-1]
    segments.extend([_s_minus(mu, 0, True), final_positive])
    image = "".join(segments)
    assert len(image) == 2 * n
    return image


def dinv_b(mu: list[int]) -> int:
    """Literature-proposed explicit type B dinv candidate formula."""
    value = 0
    for i, left in enumerate(mu):
        for right in mu[i + 1 :]:
            value += left == right
            value += left == right - 1
            value += -left == right
            value += -left == right - 1
        value += left in (0, 1)
    return value


def bounce_area_c(area_vector: list[int]) -> int:
    """Area below the published type C inverse-zeta bounce path.

    This is not the type A bounce statistic and is not a partner statistic.
    """
    alpha = [
        sum(abs(value) == k for value in area_vector)
        for k in range(len(area_vector) + 1)
    ]
    return alpha[0] ** 2 + sum(
        math.comb(count, 2) for count in alpha[1:]
    )


def major_ne(word: str) -> int:
    return sum(
        i + 1
        for i in range(len(word) - 1)
        if word[i] == "N" and word[i + 1] == "E"
    )


def inverse_zeta(n: int, zeta: Callable[[str], str]) -> dict[str, str]:
    """Invert a zeta map by exhaustive small-n enumeration."""
    result = {zeta(word): word for word in balanced_words(n)}
    assert len(result) == math.comb(2 * n, n)
    assert set(result) == set(research.enumerate_paths(n))
    return result


def zeta_table(n: int, kind: str) -> list[dict]:
    """Human-checkable exhaustive table, intended mainly for n=2."""
    if kind == "C":
        zeta, vector, dinv = zeta_c, area_vector_c, dinv_c
    elif kind == "B":
        zeta, vector, dinv = zeta_b, area_vector_b, dinv_b
    else:
        raise ValueError(kind)
    rows = []
    for word in balanced_words(n):
        image = zeta(word)
        rows.append({
            "word": word,
            "area_vector": vector(word),
            "inversion_ne": defect.inversion_ne(word),
            "image": image,
            "area": research.area(image),
            "dinv": dinv(vector(word)),
        })
    return rows


def verify_maps(max_n: int = 4) -> list[dict]:
    """Check bijectivity, ballot images, dinv/area, and sweep=zeta_C."""
    reports = []
    for kind in ("C", "B"):
        for n in range(1, max_n + 1):
            words = balanced_words(n)
            if kind == "C":
                zeta, vector, dinv = zeta_c, area_vector_c, dinv_c
            else:
                zeta, vector, dinv = zeta_b, area_vector_b, dinv_b
            images = [zeta(word) for word in words]
            bijective = set(images) == set(research.enumerate_paths(n))
            dinv_area = all(
                dinv(vector(word)) == research.area(zeta(word))
                for word in words
            )
            sweep_matches = (
                all(sweep_word(word) == zeta_c(word) for word in words)
                if kind == "C" else None
            )
            assert len(images) == math.comb(2 * n, n)
            assert len(set(images)) == len(images) and bijective
            assert dinv_area
            if sweep_matches is not None:
                assert sweep_matches
            reports.append({
                "kind": kind,
                "n": n,
                "words": len(words),
                "distinct_images": len(set(images)),
                "ballot_image_set_exact": bijective,
                "dinv_equals_area": dinv_area,
                "sweep_equals_zeta": sweep_matches,
            })
    return reports


def gaussian_distribution(n: int) -> collections.Counter[int]:
    return collections.Counter({
        exponent: coefficient
        for exponent, coefficient in enumerate(
            research.central_gaussian_coefficients(n)
        )
        if coefficient
    })


def joint_zeta(
    n: int, zeta: Callable[[str], str], statistic: Statistic
) -> CounterAB:
    polynomial: CounterAB = collections.Counter()
    for word in balanced_words(n):
        path = zeta(word)
        polynomial[research.area(path), statistic(word, path)] += 1
    return +polynomial


def joint_direct(n: int, statistic: Statistic) -> CounterAB:
    polynomial: CounterAB = collections.Counter()
    for path in research.enumerate_paths(n):
        polynomial[research.area(path), statistic(path, path)] += 1
    return +polynomial


def counter_items(counter: collections.Counter) -> list[dict]:
    return [
        {"area": key[0], "s": key[1], "coefficient": coefficient}
        for key, coefficient in sorted(counter.items())
    ]


def integer_counter_items(counter: collections.Counter[int]) -> list[dict]:
    return [
        {"value": value, "coefficient": counter[value]}
        for value in sorted(counter)
    ]


def candidate_record(candidate: CounterAB, target: CounterAB) -> dict:
    return {
        "exact_match": candidate == target,
        "candidate": counter_items(candidate),
        "missing_from_candidate": counter_items(target - candidate),
        "extra_in_candidate": counter_items(candidate - target),
    }


def word_mak_mad(word: str, letters: tuple[str, str]) -> dict[str, int]:
    """MAK and MAD on a two-letter multiset word.

    Heights, descent bottoms/tops, proper descent blocks and embracing numbers
    follow the classical word definitions.  DEN is intentionally absent.
    """
    rank = {letter: i for i, letter in enumerate(letters)}
    numeric = [rank[letter] for letter in word]
    heights = {}
    height = 1
    for letter in letters:
        heights[letter] = height
        height += word.count(letter)

    values = []
    seen = {letter: 0 for letter in letters}
    for letter in word:
        values.append(heights[letter] + seen[letter])
        seen[letter] += 1

    descents = [
        i for i in range(len(word) - 1) if numeric[i] > numeric[i + 1]
    ]
    dbot = sum(values[i + 1] for i in descents)
    dtop = sum(heights[word[i]] for i in descents)

    blocks = []
    start = 0
    for i in range(len(word) - 1):
        if numeric[i] <= numeric[i + 1]:
            if i - start + 1 >= 2:
                blocks.append((start, i))
            start = i + 1
    if len(word) - start >= 2:
        blocks.append((start, len(word) - 1))

    embracing = 0
    for position, letter in enumerate(word):
        for start, end in blocks:
            if (
                start > position
                and rank[word[start]] >= rank[letter] > rank[word[end]]
            ):
                embracing += 1
    return {
        "mak": dbot + embracing,
        "mad": dtop - dbot + embracing,
    }


def signed_grassmannian_sigma(mu: list[int]) -> tuple[list[int], list[int]]:
    """Return (sigma, sigma^{-1} window) for the signed Grassmannian lift."""
    n = len(mu)
    modulus = 2 * n + 1
    order = sorted(
        range(1, n + 1), key=lambda i: abs(mu[i - 1] * modulus - i)
    )
    inverse_window: list[int | None] = [None] * n
    for rank, i in enumerate(order, start=1):
        inverse_window[rank - 1] = (1 if mu[i - 1] <= 0 else -1) * i
    sigma: list[int | None] = [None] * n
    for j, value in enumerate(inverse_window, start=1):
        assert value is not None
        sigma[abs(value) - 1] = (1 if value > 0 else -1) * j
    assert all(value is not None for value in sigma)
    assert all(value is not None for value in inverse_window)
    return sigma, inverse_window  # type: ignore[return-value]


def sequence_inversions(sequence: Iterable[int]) -> int:
    values = list(sequence)
    return sum(
        values[i] > values[j]
        for i in range(len(values))
        for j in range(i + 1, len(values))
    )


def length_b_signed(window: list[int]) -> int:
    """Finite type B length inv(w)+sum_{w_i<0}(-w_i)."""
    return sequence_inversions(window) + sum(-x for x in window if x < 0)


def ne_to_en_word_cover(lower: str, upper: str) -> bool:
    """Whether upper is obtained from lower by one adjacent NE->EN move.

    This is the directed ordinary-word relation used in the old-chain pullback
    diagnostic.  It lowers inv_NE by one while the corresponding ballot-chain
    area increases by one; it is not the type B cover relation itself.
    """
    if len(lower) != len(upper):
        return False
    differences = [
        i for i, (a, b) in enumerate(zip(lower, upper)) if a != b
    ]
    if len(differences) != 2 or differences[1] != differences[0] + 1:
        return False
    i = differences[0]
    return lower[i : i + 2] == "NE" and upper[i : i + 2] == "EN"


def old_chain_pullback_report(decompositions: Path) -> list[dict]:
    """Diagnose old target-guided chains after pulling back by each zeta.

    A low cover count does not prove that another compatible chain family is
    impossible: these particular old chains were selected arbitrarily by a
    target-guided solver.
    """
    raw = json.loads(decompositions.read_text())
    expected = {
        ("C", 2): (1, 4), ("C", 3): (3, 17),
        ("C", 4): (9, 62), ("C", 5): (26, 232),
        ("C", 6): (85, 866),
        ("B", 2): (0, 4), ("B", 3): (2, 17),
        ("B", 4): (6, 62), ("B", 5): (11, 232),
        ("B", 6): (21, 866),
    }
    report = []
    for kind, zeta in (("C", zeta_c), ("B", zeta_b)):
        for n in range(2, 7):
            inverse = inverse_zeta(n, zeta)
            covers = edges = 0
            for chain in raw["cases"][str(n)]:
                paths = sorted(chain["paths"], key=research.area)
                for lower, upper in zip(paths, paths[1:]):
                    assert research.area(upper) == research.area(lower) + 1
                    edges += 1
                    covers += ne_to_en_word_cover(
                        inverse[lower], inverse[upper]
                    )
            assert (covers, edges) == expected[kind, n]
            report.append({
                "kind": kind,
                "n": n,
                "ordinary_ne_to_en_covers": covers,
                "old_chain_edges": edges,
            })
    return report


def build_counterexamples(
    polynomials: Path, decompositions: Path
) -> dict:
    """Build and assert the round-eleven finite counterexample record."""
    targets = research.load_targets(polynomials)

    inversion_n1 = joint_zeta(
        1, zeta_c,
        lambda word, path: 1 + research.area(path)
        - 2 * defect.inversion_ne(word),
    )
    assert inversion_n1 == collections.Counter({(0, -1): 1, (1, 2): 1})
    assert inversion_n1 != targets[1]

    negative_records = []
    for n in range(1, 5):
        candidate = joint_zeta(
            n, zeta_c,
            lambda word, path: len(word) ** 2 // 4 - research.area(path)
            - 2 * sum(value < 0 for value in area_vector_c(word)),
        )
        record = {
            "n": n,
            **candidate_record(candidate, targets[n]),
        }
        if n == 3:
            candidate_r = collections.Counter(
                sum(value < 0 for value in area_vector_c(word))
                for word in balanced_words(n)
            )
            target_r = collections.Counter()
            for m, length in research.sl2_decompose(targets[n]):
                r = (n * n + 1 - length - 2 * m) // 2
                assert 2 * r == n * n + 1 - length - 2 * m
                # Weight each target string by its number of path vertices.
                target_r[r] += length
            assert candidate_r == collections.Counter({0: 14, 1: 4, 2: 2})
            assert target_r == collections.Counter({0: 10, 1: 6, 2: 4})
            assert targets[n] - candidate == collections.Counter({
                (1, 6): 1, (2, 5): 1, (3, 2): 1, (4, 1): 1, (6, 1): 1,
            })
            assert candidate - targets[n] == collections.Counter({
                (1, 8): 1, (2, 7): 1, (3, 6): 1, (4, 3): 1, (6, 3): 1,
            })
            record["candidate_r_counts"] = integer_counter_items(candidate_r)
            record["target_chain_vertex_r_counts"] = integer_counter_items(target_r)
        negative_records.append(record)
    assert negative_records[0]["exact_match"]
    assert negative_records[1]["exact_match"]
    assert not negative_records[2]["exact_match"]
    assert not negative_records[3]["exact_match"]

    major_bounce = []
    major_bounce_statistics: dict[str, Statistic] = {
        "major_defect": lambda word, path: 4 + research.area(path)
        - 2 * major_ne(word),
        "major": lambda word, path: major_ne(word),
        "major_complement": lambda word, path: 4 - major_ne(word),
        "bounce": lambda word, path: bounce_area_c(area_vector_c(word)),
        "bounce_complement": lambda word, path: 4
        - bounce_area_c(area_vector_c(word)),
    }
    for name, statistic in major_bounce_statistics.items():
        candidate = joint_zeta(2, zeta_c, statistic)
        assert candidate != targets[2]
        major_bounce.append({
            "candidate_name": name,
            **candidate_record(candidate, targets[2]),
        })

    mak_mad_marginals = []
    for letters in (("E", "N"), ("N", "E")):
        for statistic_name in ("mak", "mad"):
            checks = []
            for n in range(1, 6):
                distribution = collections.Counter(
                    word_mak_mad(word, letters)[statistic_name]
                    for word in balanced_words(n)
                )
                matches = distribution == gaussian_distribution(n)
                assert matches
                checks.append({"n": n, "matches_gaussian": matches})
            mak_mad_marginals.append({
                "letters_in_increasing_order": list(letters),
                "statistic": statistic_name,
                "checks": checks,
            })

    mak_mad_joint = []
    for letters in (("E", "N"), ("N", "E")):
        for statistic_name in ("mak", "mad"):
            for source, zeta in (
                ("zeta_c_preimage", zeta_c),
                ("zeta_b_preimage", zeta_b),
                ("direct_ballot", None),
            ):
                statistic: Statistic = lambda word, path, letters=letters, name=statistic_name: (
                    word_mak_mad(word, letters)[name]
                )
                if zeta is None:
                    candidate = joint_direct(2, statistic)
                else:
                    candidate = joint_zeta(2, zeta, statistic)
                assert candidate != targets[2]
                mak_mad_joint.append({
                    "letters_in_increasing_order": list(letters),
                    "statistic": statistic_name,
                    "source": source,
                    **candidate_record(candidate, targets[2]),
                })

    dual_zeta = []
    inverse_c = inverse_zeta(2, zeta_c)
    inverse_b = inverse_zeta(2, zeta_b)
    dual_functions: dict[str, Callable[[int, int, str], int]] = {
        "min_inversions": lambda a, b, path: min(a, b),
        "max_inversions": lambda a, b, path: max(a, b),
        "absolute_difference": lambda a, b, path: abs(a - b),
        "sum_inversions": lambda a, b, path: a + b,
        "complement_sum": lambda a, b, path: 4 - a - b,
        "complement_absolute_difference": lambda a, b, path: 4 - abs(a - b),
        "area_defect_absolute_difference": lambda a, b, path: 4
        - research.area(path) - 2 * abs(a - b),
        "area_defect_min": lambda a, b, path: 4
        - research.area(path) - 2 * min(a, b),
    }
    for name, function in dual_functions.items():
        candidate: CounterAB = collections.Counter()
        for path in research.enumerate_paths(2):
            inv_c = defect.inversion_ne(inverse_c[path])
            inv_b = defect.inversion_ne(inverse_b[path])
            candidate[research.area(path), function(inv_c, inv_b, path)] += 1
        candidate = +candidate
        assert candidate != targets[2]
        dual_zeta.append({
            "candidate_name": name,
            **candidate_record(candidate, targets[2]),
        })

    assert signed_grassmannian_sigma([2, 1, 0, -1, -2, 1])[1] == [
        3, -6, -2, 4, -1, 5,
    ]
    signed_lengths = []
    vector_functions = {
        "type_c_forward_a": area_vector_c,
        "type_c_reversed_mu": lambda word: area_vector_c(word)[::-1],
        "type_b_mu": area_vector_b,
    }
    for name, vector in vector_functions.items():
        distribution = collections.Counter(
            length_b_signed(signed_grassmannian_sigma(vector(word))[0])
            for word in balanced_words(2)
        )
        assert distribution != gaussian_distribution(2)
        signed_lengths.append({
            "area_vector_convention": name,
            "distribution": integer_counter_items(distribution),
            "gaussian_distribution": integer_counter_items(gaussian_distribution(2)),
            "matches_gaussian": False,
        })

    return {
        "metadata": {
            "round": 11,
            "archive_date": "2026-11-28",
            "scope": "Finite checks and rejected candidates; no general partner construction.",
            "published_results": (
                "Type B/C zeta maps and type C sweep are reproduced published "
                "constructions, not new theorems of this project."
            ),
            "type_b_dinv_boundary": (
                "The explicit dinv_B formula is a literature-proposed candidate; "
                "the exhaustive dinv/area checks here run only through n=4."
            ),
            "old_chain_boundary": (
                "Pullback diagnostics use arbitrary target-guided old chains and "
                "do not prove nonexistence of another compatible chain family."
            ),
            "denert_exclusion": (
                "No DEN result is included. The earlier scratch implementation "
                "failed the mandatory Mahonian marginal and was invalid."
            ),
        },
        "map_verification": verify_maps(4),
        "n2_zeta_tables": {
            "C": zeta_table(2, "C"),
            "B": zeta_table(2, "B"),
        },
        "inversion_defect_type_c_n1": candidate_record(
            inversion_n1, targets[1]
        ),
        "negative_entry_defect_type_c": negative_records,
        "major_and_bounce_type_c_n2": major_bounce,
        "mak_mad": {
            "balanced_word_gaussian_marginals": mak_mad_marginals,
            "joint_distributions_n2": mak_mad_joint,
        },
        "dual_zeta_inversion_candidates_n2": dual_zeta,
        "signed_grassmannian_length_n2": {
            "paper_example_inverse_window": [3, -6, -2, 4, -1, 5],
            "checks": signed_lengths,
        },
        "old_target_guided_chain_pullbacks": old_chain_pullback_report(
            decompositions
        ),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)

    verify_parser = subparsers.add_parser("verify")
    verify_parser.add_argument("--max-n", type=int, default=4)

    counter_parser = subparsers.add_parser("counterexamples")
    counter_parser.add_argument(
        "--polynomials", type=Path, default=Path("data/polynomials.json")
    )
    counter_parser.add_argument(
        "--decompositions", type=Path,
        default=Path("见证/分解/recursive-decompositions.json"),
    )
    counter_parser.add_argument("--save", type=Path)

    args = parser.parse_args()
    if args.command == "verify":
        report = {
            "checks": verify_maps(args.max_n),
            "n2_zeta_tables": {
                "C": zeta_table(2, "C"), "B": zeta_table(2, "B"),
            },
            "boundary": (
                "Finite reproduction checks only; no partner statistic is implied."
            ),
        }
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return

    report = build_counterexamples(args.polynomials, args.decompositions)
    text = json.dumps(report, ensure_ascii=False, indent=2) + "\n"
    if args.save:
        args.save.write_text(text)
        print(json.dumps({
            "saved": str(args.save),
            "map_checks": len(report["map_verification"]),
            "negative_entry_orders_checked": len(
                report["negative_entry_defect_type_c"]
            ),
            "mak_mad_joint_counterexamples": len(
                report["mak_mad"]["joint_distributions_n2"]
            ),
            "dual_zeta_counterexamples": len(
                report["dual_zeta_inversion_candidates_n2"]
            ),
            "old_chain_pullback_rows": len(
                report["old_target_guided_chain_pullbacks"]
            ),
            "denert_results_included": False,
        }, ensure_ascii=False, indent=2))
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
