#!/usr/bin/env python3
"""Two-row SYT coordinates and centrally symmetric Dyck closures.

General results are proved in 成果.md §34.  The coordinate constructions read
no target coefficients and call no solver.  A fixed order-two reference is used
only in candidate_counterexamples to preserve exact falsifications; it is never
used to define a coordinate or statistic.  No chain is added to the official
family and no natural area partner is claimed.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
from typing import Sequence

from typeb.core import research


class VerificationError(ValueError):
    """A coordinate, path, tableau or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_word(n: int, word: str) -> str:
    require(type(n) is int and n >= 1 and type(word) is str, (n, word))
    require(len(word) == 2 * n and set(word) <= {"N", "E"}, (n, word))
    north = east = 0
    for step in word:
        if step == "N":
            north += 1
        else:
            east += 1
        require(north >= east, (n, word))
    return word


def validate_shape(n: int, k: int) -> tuple[int, int]:
    require(type(n) is int and type(k) is int and n >= 1 and 0 <= k <= n, (n, k))
    return n + k, n - k


def shape_of(word: str) -> tuple[int, int]:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    validate_word(n, word)
    k = word.count("N") - n
    return n, k


def tableau_from_word(word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """N positions form row one and E positions form row two."""
    shape_of(word)
    return (
        tuple(i + 1 for i, step in enumerate(word) if step == "N"),
        tuple(i + 1 for i, step in enumerate(word) if step == "E"),
    )


def word_from_tableau(rows: Sequence[Sequence[int]]) -> str:
    """Inverse map, with standardness and the two-row shape checked explicitly."""
    require(isinstance(rows, (tuple, list)) and len(rows) == 2, rows)
    first = tuple(rows[0])
    second = tuple(rows[1])
    require(len(first) >= len(second) and (len(first) - len(second)) % 2 == 0, rows)
    total = len(first) + len(second)
    require(total >= 2 and total % 2 == 0, rows)
    require(all(type(value) is int for value in first + second), rows)
    require(sorted(first + second) == list(range(1, total + 1)), rows)
    require(all(first[i] < first[i + 1] for i in range(len(first) - 1)), rows)
    require(all(second[i] < second[i + 1] for i in range(len(second) - 1)), rows)
    require(all(first[i] < second[i] for i in range(len(second))), rows)
    word = ["?"] * total
    for value in first:
        word[value - 1] = "N"
    for value in second:
        word[value - 1] = "E"
    result = "".join(word)
    n = total // 2
    validate_word(n, result)
    require(len(first) == n + result.count("N") - n, rows)
    return result


def inversion_ne(word: str) -> int:
    shape_of(word)
    north = value = 0
    for step in word:
        if step == "N":
            north += 1
        else:
            value += north
    return value


def capacity_sum(n: int, k: int) -> int:
    validate_shape(n, k)
    numerator = n * (n - 1) + k * (2 * n - k + 1)
    require(numerator % 2 == 0, (n, k, numerator))
    return numerator // 2


def inversion_shift(n: int, k: int) -> int:
    p, q = validate_shape(n, k)
    return p * q - capacity_sum(n, k)


def area_from_inversion(n: int, k: int, inversion: int) -> int:
    require(type(inversion) is int and inversion >= 0, (n, k, inversion))
    return inversion - inversion_shift(n, k)


def extreme_words(n: int, k: int) -> tuple[str, str]:
    p, q = validate_shape(n, k)
    lower = "NE" * q + "N" * (p - q)
    upper = "N" * p + "E" * q
    validate_word(n, lower)
    validate_word(n, upper)
    return lower, upper


def descents(word: str) -> tuple[int, ...]:
    shape_of(word)
    return tuple(i + 1 for i in range(len(word) - 1) if word[i:i + 2] == "NE")


def major_index(word: str) -> int:
    return sum(descents(word))


def comajor_index(word: str) -> int:
    return sum(len(word) - i for i in descents(word))


def tableau_descents(rows: Sequence[Sequence[int]]) -> tuple[int, ...]:
    return descents(word_from_tableau(rows))


def evacuate_two_row(rows: Sequence[Sequence[int]]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Schuetzenberger evacuation by successive forward jeu de taquin slides."""
    word_from_tableau(rows)  # full input validation
    current = [list(rows[0]), list(rows[1])]
    lengths = [len(current[0]), len(current[1])]
    result = [[None] * lengths[0], [None] * lengths[1]]
    total = sum(lengths)
    for label in range(total, 0, -1):
        require(current[0] and current[0][0] == min(sum(current, [])), (rows, label, current))
        row = column = 0
        current[0][0] = None
        while True:
            choices = []
            if column + 1 < len(current[row]):
                choices.append((current[row][column + 1], row, column + 1))
            other = row + 1
            if other < 2 and column < len(current[other]):
                choices.append((current[other][column], other, column))
            choices = [choice for choice in choices if choice[0] is not None]
            if not choices:
                break
            _, next_row, next_column = min(choices)
            current[row][column] = current[next_row][next_column]
            current[next_row][next_column] = None
            row, column = next_row, next_column
        require(column == len(current[row]) - 1 and current[row][column] is None,
                (rows, label, current, row, column))
        current[row].pop()
        result[row][column] = label
    answer = (tuple(result[0]), tuple(result[1]))
    word_from_tableau(answer)
    return answer


def evacuated_word(word: str) -> str:
    return word_from_tableau(evacuate_two_row(tableau_from_word(word)))


def central_closure(prefix: str) -> str:
    """Append swap(reverse(prefix)); the result is a balanced Dyck word."""
    shape_of(prefix)
    suffix = "".join("E" if step == "N" else "N" for step in reversed(prefix))
    closure = prefix + suffix
    height = 0
    for step in closure:
        height += 1 if step == "N" else -1
        require(height >= 0, (prefix, closure))
    require(height == 0 and closure.count("N") == closure.count("E") == len(prefix),
            (prefix, closure))
    return closure


def central_open(closure: str) -> str:
    require(type(closure) is str and len(closure) >= 4 and len(closure) % 4 == 0, closure)
    half = len(closure) // 2
    prefix = closure[:half]
    require(central_closure(prefix) == closure, closure)
    return prefix


def area_vector_type_a(word: str) -> tuple[int, ...]:
    require(type(word) is str and set(word) <= {"N", "E"}, word)
    x = y = 0
    result = []
    for step in word:
        if step == "N":
            result.append(y - x)
            y += 1
        else:
            x += 1
    return tuple(result)


def dinv_type_a(area_vector: Sequence[int]) -> int:
    a = tuple(area_vector)
    require(all(type(value) is int and value >= 0 for value in a), a)
    return sum(a[i] - a[j] in (0, 1) for i in range(len(a)) for j in range(i + 1, len(a)))


def _terms(counter: collections.Counter) -> list[list[int]]:
    return [[a, s, int(value)] for (a, s), value in sorted(counter.items())]


# Stump's order-two table, also committed in data/polynomials.json.  This fixed
# reference is used only by candidate_counterexamples, never by a construction.
N2_TARGET = collections.Counter({
    (0, 4): 1, (1, 1): 1, (1, 3): 1,
    (2, 2): 1, (3, 1): 1, (4, 0): 1,
})


def verify_two_row(max_n: int = 9) -> list[dict]:
    """Exhaustive transcription checks; the general statements have separate proofs."""
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = research.enumerate_paths(n)
        coordinate_digest = hashlib.sha256()
        closure_digest = hashlib.sha256()
        counts = {k: 0 for k in range(n + 1)}
        areas = {k: set() for k in range(n + 1)}
        extrema = {k: collections.Counter() for k in range(n + 1)}
        covers = terminal_edges = shape_preserving_edges = 0
        for word in paths:
            _, k = shape_of(word)
            p, q = validate_shape(n, k)
            rows = tableau_from_word(word)
            require(word_from_tableau(rows) == word, (n, word, rows))
            inversion = inversion_ne(word)
            shift = inversion_shift(n, k)
            actual = research.area(word)
            require(actual == inversion - shift == area_from_inversion(n, k, inversion),
                    (n, word, k, inversion, shift, actual))
            S = capacity_sum(n, k)
            require(k * k <= actual <= S, (n, word, k, actual, S))
            lower, upper = extreme_words(n, k)
            require(research.area(lower) == k * k, (n, k, lower, research.area(lower)))
            require(research.area(upper) == S, (n, k, upper, research.area(upper)))
            require(inversion_ne(lower) == q * (q + 1) // 2, (n, k, lower))
            require(inversion_ne(upper) == p * q, (n, k, upper))
            require(descents(word) == tableau_descents(rows), (n, word, rows))
            require(comajor_index(word) == sum(2 * n - i for i in descents(word)), (n, word))
            counts[k] += 1
            areas[k].add(actual)
            extrema[k][actual] += 1
            for successor in research.local_covers(word):
                _, new_k = shape_of(successor)
                require(research.area(successor) == actual + 1, (word, successor))
                covers += 1
                if successor[:-1] == word[:-1] and word.endswith("E") and successor.endswith("N"):
                    require(new_k == k + 1, (n, k, word, successor, new_k))
                    require(inversion_ne(successor) == inversion - (n + k),
                            (n, k, word, successor))
                    require(inversion_shift(n, k + 1) == shift - (n + k) - 1,
                            (n, k, shift))
                    terminal_edges += 1
                else:
                    require(new_k == k and successor != word, (n, k, word, successor, new_k))
                    shape_preserving_edges += 1
            closure = central_closure(word)
            require(central_open(closure) == word and len(closure) == 4 * n, (n, word, closure))
            vector = area_vector_type_a(closure)
            require(len(vector) == 2 * n and all(value >= 0 for value in vector),
                    (n, word, closure, vector))
            coordinate_digest.update(json.dumps(
                [word, k, inversion, shift, actual, list(rows[0]), list(rows[1]),
                 major_index(word), comajor_index(word)],
                separators=(",", ":")).encode("ascii"))
            coordinate_digest.update(b"\0")
            closure_digest.update(closure.encode("ascii"))
            closure_digest.update(b"\0")
        for k in range(n + 1):
            p, q = validate_shape(n, k)
            expected_count = math.comb(2 * n, q) - (math.comb(2 * n, q - 1) if q else 0)
            require(counts[k] == expected_count, (n, k, counts[k], expected_count))
            S = capacity_sum(n, k)
            require(areas[k] == set(range(k * k, S + 1)), (n, k, sorted(areas[k]), S))
            require(extrema[k][k * k] == extrema[k][S] == 1, (n, k, extrema[k]))
        require(sum(counts.values()) == math.comb(2 * n, n), (n, counts))
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "two_row_roundtrips_checked": len(paths),
            "central_closures_checked": len(paths),
            "counts_by_k": [counts[k] for k in range(n + 1)],
            "area_intervals_by_k": [[k * k, capacity_sum(n, k)] for k in range(n + 1)],
            "fixed_shape_intervals_filled": True,
            "unique_area_extrema_in_every_shape": True,
            "covers_checked": covers,
            "shape_preserving_covers_checked": shape_preserving_edges,
            "terminal_shape_raising_covers_checked": terminal_edges,
            "coordinate_rows_sha256": coordinate_digest.hexdigest(),
            "central_closures_sha256": closure_digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(row["paths_checked"] for row in reports) == 66196, reports)
    return reports


def verify_evacuation(max_n: int = 6) -> list[dict]:
    require(type(max_n) is int and 1 <= max_n <= 6, max_n)
    reports = []
    for n in range(1, max_n + 1):
        digest = hashlib.sha256()
        paths = research.enumerate_paths(n)
        for word in paths:
            rows = tableau_from_word(word)
            evacuated = evacuate_two_row(rows)
            image = word_from_tableau(evacuated)
            require(evacuate_two_row(evacuated) == rows, (n, word, rows, evacuated))
            require(len(evacuated[0]) == len(rows[0]) and len(evacuated[1]) == len(rows[1]),
                    (n, word, rows, evacuated))
            digest.update(json.dumps([word, image], separators=(",", ":")).encode("ascii"))
            digest.update(b"\0")
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "standard_two_row_output_checked": len(paths),
            "involution_checked": len(paths),
            "word_and_evacuation_sha256": digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 6:
        require(sum(row["paths_checked"] for row in reports) == 1274, reports)
    return reports


def verify_zero_area_orbits(max_n: int = 30) -> list[dict]:
    """Unlabelled dinv-pair reversal has n fixed pairs and n^2 orbits."""
    require(type(max_n) is int and 1 <= max_n <= 100, max_n)
    reports = []
    for n in range(1, max_n + 1):
        pairs = [(i, j) for i in range(1, 2 * n + 1) for j in range(i + 1, 2 * n + 1)]
        unseen = set(pairs)
        pair_set = set(pairs)
        fixed = 0
        orbits = 0
        for pair in pairs:
            i, j = pair
            image = (2 * n + 1 - j, 2 * n + 1 - i)
            require(image in pair_set, (n, pair, image))
            fixed += image == pair
            if pair in unseen:
                unseen.remove(pair)
                if image != pair:
                    unseen.remove(image)
                orbits += 1
        zero_word = central_closure("NE" * n)
        vector = area_vector_type_a(zero_word)
        require(vector == (0,) * (2 * n), (n, zero_word, vector))
        require(dinv_type_a(vector) == len(pairs) == n * (2 * n - 1), n)
        require(fixed == n and orbits == n * n and not unseen, (n, fixed, orbits))
        reports.append({
            "n": n,
            "unlabelled_pairs": len(pairs),
            "fixed_pairs_under_reversal": fixed,
            "reversal_orbits": orbits,
            "zero_area_type_A_dinv": dinv_type_a(vector),
        })
    return reports


def candidate_counterexamples() -> dict:
    """Order-two falsifications of direct descent and evacuation candidates."""
    rows = []
    candidates = {name: collections.Counter() for name in
                  ("major", "comajor_cocharge", "evacuated_major", "evacuated_comajor")}
    for word in research.enumerate_paths(2):
        tableau = tableau_from_word(word)
        evacuation = evacuate_two_row(tableau)
        evacuated = word_from_tableau(evacuation)
        area = research.area(word)
        values = {
            "major": major_index(word),
            "comajor_cocharge": comajor_index(word),
            "evacuated_major": major_index(evacuated),
            "evacuated_comajor": comajor_index(evacuated),
        }
        for name, value in values.items():
            candidates[name][area, value] += 1
        _, k = shape_of(word)
        rows.append({
            "word": word,
            "k": k,
            "area": area,
            "inversion_NE": inversion_ne(word),
            "inversion_shift": inversion_shift(2, k),
            "tableau": [list(tableau[0]), list(tableau[1])],
            "evacuated_word": evacuated,
            **values,
        })
    comparison = {}
    for name, candidate in candidates.items():
        require(candidate != N2_TARGET, (name, candidate))
        comparison[name] = {
            "matches_order_two_reference": False,
            "candidate_terms": _terms(candidate),
            "extra_terms": _terms(candidate - N2_TARGET),
            "missing_terms": _terms(N2_TARGET - candidate),
        }
    prefix = "NNEN"
    closure = central_closure(prefix)
    vector = area_vector_type_a(closure)
    reversed_vector = tuple(reversed(vector))
    require(closure == "NNENENEE" and vector == (0, 1, 1, 1), (closure, vector))
    require(dinv_type_a(vector) == 3 and dinv_type_a(reversed_vector) == 6,
            (vector, reversed_vector))
    return {
        "order_two_reference_terms": _terms(N2_TARGET),
        "reference_used_only_for_falsification": True,
        "rows": rows,
        "direct_statistic_candidates": comparison,
        "central_reversal_dinv_counterexample": {
            "prefix": prefix,
            "closure": closure,
            "area_vector": list(vector),
            "dinv": dinv_type_a(vector),
            "reversed_area_vector": list(reversed_vector),
            "reversed_dinv": dinv_type_a(reversed_vector),
            "reversal_preserves_dinv": False,
        },
    }


def representative_examples() -> dict:
    records = []
    for n, k in ((3, 0), (3, 1), (4, 2), (6, 0)):
        lower, upper = extreme_words(n, k)
        records.append({
            "n": n,
            "k": k,
            "minimum_word": lower,
            "minimum_tableau": [list(row) for row in tableau_from_word(lower)],
            "minimum_area": research.area(lower),
            "minimum_inversion": inversion_ne(lower),
            "maximum_word": upper,
            "maximum_tableau": [list(row) for row in tableau_from_word(upper)],
            "maximum_area": research.area(upper),
            "maximum_inversion": inversion_ne(upper),
            "inversion_shift": inversion_shift(n, k),
        })
    require(research.area(extreme_words(3, 0)[0]) == 0
            and research.area(extreme_words(3, 0)[1]) == 3, records)
    return {"extreme_shape_examples": records}


def build_analysis(max_n: int = 9, evacuation_max_n: int = 6, orbit_max_n: int = 30) -> dict:
    require(type(max_n) is int and 2 <= max_n <= 9
            and type(evacuation_max_n) is int and 2 <= evacuation_max_n <= 6
            and type(orbit_max_n) is int and 2 <= orbit_max_n <= 100,
            (max_n, evacuation_max_n, orbit_max_n))
    return {
        "metadata": {
            "witness_kind": "two_row_SYT_and_central_closure",
            "round": 30,
            "updated_on": "2026-11-29",
            "construction_reads_target_coefficients": False,
            "fixed_order_two_reference_used_only_for_candidate_falsification": True,
            "solver_used": False,
            "general_results": [
                "Ballot prefixes of order n and shape k biject to standard Young tableaux of shape (n+k,n-k).",
                "area(D)=I_NE(D)-d_{n,k}, where d_{n,k}=(n+k)(n-k)-S_{n,k}.",
                "Fixed-shape areas fill [k^2,S_{n,k}] and have unique explicit minimum and maximum words.",
                "Valley covers preserve k; a terminal cover raises k by one and lowers I_NE by n+k.",
                "Central closure bijects ballot prefixes to centrally symmetric Dyck paths of semilength 2n.",
                "At zero area, reversal of unlabelled Type-A dinv pairs has n fixed pairs and n^2 orbits.",
                "Naive area-vector reversal does not preserve Type-A dinv; NNENENEE gives 3 versus 6.",
            ],
            "ranges": {
                "two_row_max_n": max_n,
                "evacuation_max_n": evacuation_max_n,
                "zero_area_orbit_max_n": orbit_max_n,
            },
            "finite_regressions_are_not_general_proofs": True,
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_stable_zone": False,
            "complete_path_decomposition": False,
            "evidence_boundary": (
                "General statements follow from the tableau bijection, explicit inversion and area "
                "calculations, cover moves and pair involution. Exhaustive checks only test transcription. "
                "Major, comajor/cocharge and their evacuated versions fail at order two. Simple central "
                "reversal is not dinv-preserving. No target-fitted statistic, matroid claim, complete "
                "decomposition or new official chain is asserted."
            ),
        },
        "two_row_regression": verify_two_row(max_n),
        "evacuation_regression": verify_evacuation(evacuation_max_n),
        "zero_area_orbit_regression": verify_zero_area_orbits(orbit_max_n),
        "candidate_counterexamples": candidate_counterexamples(),
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    """Project-side deterministic rebuild; the read-only checker is independent."""
    path = Path(path)
    raw = json.loads(path.read_text(encoding="utf-8"))
    require(isinstance(raw, dict) and isinstance(raw.get("metadata"), dict), path)
    metadata = raw["metadata"]
    require(metadata.get("witness_kind") == "two_row_SYT_and_central_closure", path)
    ranges = metadata.get("ranges", {})
    rebuilt = build_analysis(
        ranges.get("two_row_max_n"),
        ranges.get("evacuation_max_n"),
        ranges.get("zero_area_orbit_max_n"),
    )
    require(raw == rebuilt, f"Witness differs from deterministic rebuild: {path}")
    return {
        "paths_checked": sum(row["paths_checked"] for row in raw["two_row_regression"]),
        "central_closures_checked": sum(
            row["central_closures_checked"] for row in raw["two_row_regression"]),
        "covers_checked": sum(row["covers_checked"] for row in raw["two_row_regression"]),
        "evacuation_involutions_checked": sum(
            row["involution_checked"] for row in raw["evacuation_regression"]),
        "zero_area_orbit_records_checked": len(raw["zero_area_orbit_regression"]),
        "direct_candidates_rejected_at_order_two": sorted(
            raw["candidate_counterexamples"]["direct_statistic_candidates"]),
        "new_chains_added_to_official_family": 0,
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
    parser.add_argument("--evacuation-max-n", type=int, default=6)
    parser.add_argument("--orbit-max-n", type=int, default=30)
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
    result = build_analysis(args.max_n, args.evacuation_max_n, args.orbit_max_n)
    output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "output": str(output),
        "paths_checked": sum(row["paths_checked"] for row in result["two_row_regression"]),
        "central_closures_checked": sum(
            row["central_closures_checked"] for row in result["two_row_regression"]),
        "covers_checked": sum(row["covers_checked"] for row in result["two_row_regression"]),
        "evacuation_involutions_checked": sum(
            row["involution_checked"] for row in result["evacuation_regression"]),
        "zero_area_orbit_records_checked": len(result["zero_area_orbit_regression"]),
        "new_chains_added_to_official_family": 0,
        "coverage_changed": False,
    }, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
