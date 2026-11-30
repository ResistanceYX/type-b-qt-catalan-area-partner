#!/usr/bin/env python3
"""Two-row promotion, exact area transport, and terminal-pair localization.

Round 33 proves the general statements in 成果.md §38.  Promotion and all
energy constructions are target-independent and use no solver.  The committed
order-two target is read only by the final flat-graph falsification, never by
a construction.  No official chain or natural area partner is added.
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
from typeb.transport import terminal_transport as terminal
from typeb.coordinates import two_row


class VerificationError(ValueError):
    """A tableau, transport identity, or saved witness failed verification."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_word(word: str) -> str:
    require(type(word) is str and bool(word), word)
    return terminal.validate_prefix(word)


def shape(word: str) -> tuple[int, int]:
    validate_word(word)
    return word.count("N"), word.count("E")


def tableau_from_word(word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    validate_word(word)
    return terminal.prefix_tableau(word)


def word_from_tableau(rows: Sequence[Sequence[int]]) -> str:
    require(isinstance(rows, (tuple, list)) and len(rows) == 2, rows)
    first, second = tuple(rows[0]), tuple(rows[1])
    require(len(first) >= len(second), rows)
    total = len(first) + len(second)
    require(total >= 1, rows)
    values = first + second
    require(all(type(value) is int for value in values), rows)
    require(sorted(values) == list(range(1, total + 1)), rows)
    require(all(first[i] < first[i + 1] for i in range(len(first) - 1)), rows)
    require(all(second[i] < second[i + 1] for i in range(len(second) - 1)), rows)
    require(all(first[i] < second[i] for i in range(len(second))), rows)
    letters = ["?"] * total
    for value in first:
        letters[value - 1] = "N"
    for value in second:
        letters[value - 1] = "E"
    return validate_word("".join(letters))


def inversion_ne(word: str) -> int:
    validate_word(word)
    north = value = 0
    for step in word:
        if step == "N":
            north += 1
        else:
            value += north
    return value


def comajor(word: str) -> int:
    validate_word(word)
    return sum(len(word) - i for i in range(1, len(word))
               if word[i - 1:i + 1] == "NE")


def first_return(word: str) -> int | None:
    """Return k when 2k is the first nonempty zero-height prefix."""
    validate_word(word)
    height = 0
    for position, step in enumerate(word, 1):
        height += 1 if step == "N" else -1
        if height == 0:
            require(position % 2 == 0, (word, position))
            return position // 2
    return None


def core_and_terminal_letter(word: str) -> tuple[str, str, int | None]:
    """The word-level promotion formula, before appending its last letter."""
    k = first_return(word)
    core = list(word[1:])
    if k is not None:
        position = 2 * k - 1
        require(1 <= position <= len(core) and core[position - 1] == "E",
                (word, k, "".join(core)))
        core[position - 1] = "N"
        return "".join(core), "E", k
    return "".join(core), "N", None


def formula_promotion(word: str) -> str:
    core, letter, _ = core_and_terminal_letter(word)
    return validate_word(core + letter)


def expected_inversion_delta(word: str) -> int:
    p, q = shape(word)
    k = first_return(word)
    return p + 1 - 2 * k if k is not None else -q


def jdt_promotion(word: str) -> tuple[str, int | None]:
    """Standard promotion by an explicit forward jeu-de-taquin slide."""
    rows = tableau_from_word(word)
    current = [list(rows[0]), list(rows[1])]
    total = len(word)
    require(current[0][0] == 1, (word, rows))
    current[0][0] = None
    row = column = 0
    down_column = None
    while True:
        choices = []
        if column + 1 < len(current[row]):
            choices.append((current[row][column + 1], row, column + 1))
        if row == 0 and column < len(current[1]):
            choices.append((current[1][column], 1, column))
        choices = [choice for choice in choices if choice[0] is not None]
        if not choices:
            break
        _, next_row, next_column = min(choices)
        if row == 0 and next_row == 1:
            require(down_column is None, (word, down_column, column + 1))
            down_column = column + 1
        current[row][column] = current[next_row][next_column]
        current[next_row][next_column] = None
        row, column = next_row, next_column
    current[row][column] = total + 1
    result = [[value - 1 for value in row] for row in current]
    return word_from_tableau(result), down_column


def promotion_record(word: str) -> dict:
    image, down = jdt_promotion(word)
    formula = formula_promotion(word)
    k = first_return(word)
    p, q = shape(word)
    inversion = inversion_ne(word)
    image_inversion = inversion_ne(image)
    delta = image_inversion - inversion
    require(image == formula and down == k, (word, image, formula, down, k))
    require(shape(image) == (p, q), (word, image))
    require(delta == expected_inversion_delta(word), (word, image, delta))
    record = {
        "word": word,
        "image": image,
        "shape": [p, q],
        "first_return_k": k,
        "jdt_down_column": down,
        "inversion_NE": inversion,
        "image_inversion_NE": image_inversion,
        "inversion_delta": delta,
    }
    if len(word) % 2 == 0:
        n = len(word) // 2
        two_row.validate_word(n, word)
        area = research.area(word)
        image_area = research.area(image)
        require(image_area - area == delta, (word, image, area, image_area, delta))
        record.update({
            "area": area,
            "image_area": image_area,
            "area_delta": image_area - area,
        })
    return record


def terminal_promotion_record(prefix: str) -> dict:
    """Promote P, PE and PN for an odd ballot prefix P of order n."""
    validate_word(prefix)
    require(len(prefix) % 2 == 1, prefix)
    n = (len(prefix) + 1) // 2
    m = 2 * n
    height = prefix.count("N") - prefix.count("E")
    require(height >= 1 and height % 2 == 1, (prefix, height))
    r = (height - 1) // 2
    e_word, n_word = prefix + "E", prefix + "N"
    two_row.validate_word(n, e_word)
    two_row.validate_word(n, n_word)
    prefix_record = promotion_record(prefix)
    e_record = promotion_record(e_word)
    n_record = promotion_record(n_word)
    core, _, k = core_and_terminal_letter(prefix)
    if k is not None:
        kind = "first_return"
        expected_e, expected_n = core + "EE", core + "NE"
        changed_position = m - 1
        expected_area_gap = 2
        expected_inversion_gap = 1 - (n + r)
    elif r > 0:
        kind = "positive_nonrectangular"
        expected_e, expected_n = core + "EN", core + "NN"
        changed_position = m - 1
        expected_area_gap = 2
        expected_inversion_gap = 1 - (n + r)
    else:
        kind = "positive_rectangular_exception"
        expected_e, expected_n = core + "NE", core + "NN"
        changed_position = m
        expected_area_gap = 1
        expected_inversion_gap = -n
    e_image, n_image = e_record["image"], n_record["image"]
    require((e_image, n_image) == (expected_e, expected_n),
            (prefix, kind, e_image, n_image, expected_e, expected_n))
    differences = [i for i, (a, b) in enumerate(zip(e_image, n_image), 1) if a != b]
    require(differences == [changed_position], (prefix, e_image, n_image, differences))
    require(e_image[changed_position - 1] == "E" and
            n_image[changed_position - 1] == "N", (prefix, e_image, n_image))
    area_gap = n_record["image_area"] - e_record["image_area"]
    inversion_gap = n_record["image_inversion_NE"] - e_record["image_inversion_NE"]
    require(research.area(n_word) == research.area(e_word) + 1, prefix)
    require(area_gap == expected_area_gap, (prefix, area_gap, expected_area_gap))
    require(inversion_gap == expected_inversion_gap,
            (prefix, inversion_gap, expected_inversion_gap))
    comajor_delta = comajor(n_image) - comajor(e_image)
    if kind == "positive_rectangular_exception":
        require(terminal.terminal_raise(e_image) == n_image, (prefix, e_image, n_image))
        require(comajor_delta == -1, (prefix, e_image, n_image, comajor_delta))
    else:
        left_n = int(core.endswith("N"))
        ends_e = int(e_image.endswith("E"))
        require(comajor_delta == ends_e - 2 * left_n,
                (prefix, e_image, n_image, comajor_delta, left_n, ends_e))
        require(n_image not in research.local_covers(e_image), (prefix, e_image, n_image))
    return {
        "prefix": prefix,
        "height_parameter_r": r,
        "kind": kind,
        "prefix_image": prefix_record["image"],
        "prefix_first_return_k": k,
        "E_word": e_word,
        "N_word": n_word,
        "E_image": e_image,
        "N_image": n_image,
        "E_jdt_down_column": e_record["jdt_down_column"],
        "N_jdt_down_column": n_record["jdt_down_column"],
        "E_inversion_delta": e_record["inversion_delta"],
        "N_inversion_delta": n_record["inversion_delta"],
        "E_area_delta": e_record["area_delta"],
        "N_area_delta": n_record["area_delta"],
        "E_area": e_record["area"],
        "N_area": n_record["area"],
        "E_image_area": e_record["image_area"],
        "N_image_area": n_record["image_area"],
        "image_area_gap": area_gap,
        "image_inversion_gap": inversion_gap,
        "image_comajor": comajor(e_image),
        "N_image_comajor": comajor(n_image),
        "image_comajor_delta": comajor_delta,
        "changed_position": changed_position,
        "terminal_cover_preserved": kind == "positive_rectangular_exception",
    }


def terms(counter: collections.Counter) -> list[list[int]]:
    return [[int(key), int(value)] for key, value in sorted(counter.items())]


def expected_kind_counts(n: int) -> dict[str, int]:
    require(type(n) is int and n >= 1, n)
    total = math.comb(2 * n - 1, n)
    positive = math.comb(2 * n - 2, n - 1)
    exceptional = positive // n
    require(exceptional == math.comb(2 * n - 2, n - 1) // n, n)
    nonrectangular = positive - exceptional
    returning = total - positive
    require(returning == math.comb(2 * n - 2, n), n)
    require(exceptional + nonrectangular + returning == total, n)
    return {
        "positive_rectangular_exception": exceptional,
        "positive_nonrectangular": nonrectangular,
        "first_return": returning,
    }


def _update_digest(digest: hashlib._Hash, record: dict) -> None:
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                  .encode("ascii") + b"\0")


def verify_promotion(max_n: int = 8) -> list[dict]:
    """Exhaustive regression; arbitrary-order proofs are in 成果.md §38."""
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = research.enumerate_paths(n)
        legal = set(paths)
        prefixes = sorted({word[:-1] for word in paths if word.endswith("E")})
        require(len(prefixes) == math.comb(2 * n - 1, n), n)
        terminal_digest = hashlib.sha256()
        promotion_digest = hashlib.sha256()
        kinds = collections.Counter()
        area_gaps = collections.Counter()
        comajor_deltas = collections.Counter()
        comajor_by_kind = {kind: collections.Counter() for kind in expected_kind_counts(n)}
        e_area_deltas = collections.Counter()
        n_area_deltas = collections.Counter()
        e_inversion_deltas = collections.Counter()
        n_inversion_deltas = collections.Counter()
        seen_e, seen_n = set(), set()
        for prefix in prefixes:
            record = terminal_promotion_record(prefix)
            kind = record["kind"]
            kinds[kind] += 1
            area_gaps[record["image_area_gap"]] += 1
            comajor_deltas[record["image_comajor_delta"]] += 1
            comajor_by_kind[kind][record["image_comajor_delta"]] += 1
            e_area_deltas[record["E_area_delta"]] += 1
            n_area_deltas[record["N_area_delta"]] += 1
            e_inversion_deltas[record["E_inversion_delta"]] += 1
            n_inversion_deltas[record["N_inversion_delta"]] += 1
            require(record["E_word"] in legal and record["N_word"] in legal, record)
            require(record["E_image"] in legal and record["N_image"] in legal, record)
            require(record["E_word"] not in seen_e and record["N_word"] not in seen_n, record)
            seen_e.add(record["E_word"])
            seen_n.add(record["N_word"])
            _update_digest(terminal_digest, record)
            for word in (prefix, record["E_word"], record["N_word"]):
                _update_digest(promotion_digest, promotion_record(word))
        require(seen_e | seen_n == legal and seen_e.isdisjoint(seen_n), n)
        expected = expected_kind_counts(n)
        actual_kind_counts = {kind: kinds[kind] for kind in expected}
        require(actual_kind_counts == expected, (n, kinds, expected))
        exceptional = expected["positive_rectangular_exception"]
        require(area_gaps == collections.Counter({1: exceptional, 2: len(prefixes) - exceptional}),
                (n, area_gaps))
        reports.append({
            "n": n,
            "paths_covered_by_terminal_pairs": len(paths),
            "odd_prefixes_checked": len(prefixes),
            "promotions_checked_including_odd_prefixes": len(paths) + len(prefixes),
            "kind_counts": {kind: kinds[kind] for kind in expected},
            "image_area_gap_terms": terms(area_gaps),
            "image_comajor_delta_terms": terms(comajor_deltas),
            "image_comajor_delta_terms_by_kind": {
                kind: terms(comajor_by_kind[kind]) for kind in expected
            },
            "E_promotion_area_delta_terms": terms(e_area_deltas),
            "N_promotion_area_delta_terms": terms(n_area_deltas),
            "E_promotion_inversion_delta_terms": terms(e_inversion_deltas),
            "N_promotion_inversion_delta_terms": terms(n_inversion_deltas),
            "terminal_rows_sha256": terminal_digest.hexdigest(),
            "promotion_rows_sha256": promotion_digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 8:
        require(sum(row["paths_covered_by_terminal_pairs"] for row in reports) == 17576, reports)
        require(sum(row["odd_prefixes_checked"] for row in reports) == 8788, reports)
        require(sum(row["promotions_checked_including_odd_prefixes"] for row in reports) == 26364,
                reports)
    return reports


def promotion_orbit(word: str) -> list[str]:
    require(len(word) % 2 == 0, word)
    start = word
    current = word
    seen = set()
    orbit = []
    while current not in seen:
        seen.add(current)
        orbit.append(current)
        image = formula_promotion(current)
        require(jdt_promotion(current)[0] == image, (word, current, image))
        current = image
    require(current == start, (word, current, orbit))
    return orbit


def orbit_comajor(word: str, statistic: str) -> int:
    require(statistic in {"min", "max"}, statistic)
    values = [comajor(image) for image in promotion_orbit(word)]
    return (min if statistic == "min" else max)(values)


def orbit_closure_energy(word: str, statistic: str, aggregation: str) -> int:
    require(statistic in {"min", "max"} and aggregation in {"upper", "lower"},
            (statistic, aggregation))
    two_row.shape_of(word)
    prefix = word[:-1]
    values = [orbit_comajor(prefix + letter, statistic) for letter in ("E", "N")]
    return (max if aggregation == "upper" else min)(values)


def flat_components_from_energy(paths: list[str], energy: dict[str, int]) -> list[list[str]]:
    legal = set(paths)
    require(set(energy) == legal, "energy domain mismatch")
    adjacency = {word: set() for word in paths}
    for word in paths:
        for image in research.local_covers(word):
            require(image in legal, (word, image))
            if energy[image] == energy[word]:
                adjacency[word].add(image)
                adjacency[image].add(word)
    unseen = set(paths)
    components = []
    while unseen:
        seed = min(unseen)
        unseen.remove(seed)
        stack = [seed]
        words = []
        while stack:
            word = stack.pop()
            words.append(word)
            for image in adjacency[word]:
                if image in unseen:
                    unseen.remove(image)
                    stack.append(image)
        words.sort(key=lambda w: (research.area(w), w))
        components.append(words)
    components.sort(key=lambda words: (research.area(words[0]), tuple(words)))
    require({word for words in components for word in words} == legal, "component cover mismatch")
    require(sum(map(len, components)) == len(paths), "component size mismatch")
    return components


def order_two_orbit_counterexample() -> dict:
    """The only function in this module that reads a fixed target reference."""
    n = 2
    paths = research.enumerate_paths(n)
    target_strings = research.sl2_decompose(two_row.N2_TARGET)
    target_lengths = sorted(length for _, length in target_strings)
    require(target_lengths == [1, 5], target_strings)
    expected_components = [
        ["NENE", "NENN", "NNEE", "NNEN"],
        ["NNNE", "NNNN"],
    ]
    records = {}
    for statistic in ("min", "max"):
        for aggregation in ("upper", "lower"):
            key = f"{statistic}_{aggregation}"
            energy = {word: orbit_closure_energy(word, statistic, aggregation) for word in paths}
            # Orbit and terminal-pair invariance are checked independently of flatness.
            for word in paths:
                require(orbit_comajor(word, statistic) == orbit_comajor(
                    formula_promotion(word), statistic), (key, word))
                pair = word[:-1] + ("N" if word.endswith("E") else "E")
                require(energy[word] == energy[pair], (key, word, pair))
            components = flat_components_from_energy(paths, energy)
            require(components == expected_components, (key, components))
            records[key] = {
                "energy_range": [min(energy.values()), max(energy.values())],
                "flat_components": components,
                "flat_component_lengths": [len(words) for words in components],
                "flat_component_area_multisets": [
                    [research.area(word) for word in words] for words in components
                ],
                "longest_flat_component": max(map(len, components)),
                "contains_required_length_five_component": any(len(words) == 5 for words in components),
            }
    require(all(not record["contains_required_length_five_component"] for record in records.values()),
            records)
    return {
        "candidate_constructions_read_target_coefficients": False,
        "fixed_order_two_reference_read_only_for_required_lengths": True,
        "required_order_two_string_lengths": target_lengths,
        "candidates": records,
        "boundary": (
            "Rejects only the four direct flat graphs built from orbit min/max comajor and "
            "terminal upper/lower closure at n=2. It does not reject other promotion "
            "statistics, nonflat transport, cocyclage, or crystal energies."
        ),
    }


def representative_examples() -> dict:
    promotion_words = ("NNNE", "NENE", "NNEE")
    terminal_prefixes = ("NNE", "NEN", "NNN")
    inversion_example = promotion_record("NNEE")
    require(inversion_example["inversion_NE"] + comajor("NNEE") == 6, inversion_example)
    require(inversion_example["image_inversion_NE"] + comajor("NENE") == 7, inversion_example)
    return {
        "fixed_shape_promotion": [promotion_record(word) for word in promotion_words],
        "terminal_trichotomy": [terminal_promotion_record(prefix) for prefix in terminal_prefixes],
        "inversion_plus_comajor_not_promotion_invariant": {
            "word": "NNEE",
            "image": "NENE",
            "before": 6,
            "after": 7,
        },
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 2 <= max_n <= 8, max_n)
    return {
        "metadata": {
            "witness_kind": "promotion-transport-round33-v1",
            "round": 33,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §38",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "fixed_order_two_reference_read_only_for_counterexample": True,
            "solver_used": False,
            "general_results": [
                "JDT down-at-k is exactly the first zero-height return at position 2k.",
                "For shape (p,q), promotion changes I_NE by -q without return and by p+1-2k with first return 2k.",
                "On a fixed even shape, area has the same delta as I_NE.",
                "Promoted terminal pairs have three explicit forms; only positive rectangular exceptions remain terminal covers.",
                "The exceptional count is Catalan(n-1); the other two counts are binomial(2n-2,n-2) and binomial(2n-2,n).",
                "All four direct orbit-comajor terminal closures fail the required length-five component at order two.",
            ],
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "promotion_regression": verify_promotion(max_n),
        "order_two_orbit_closure_counterexample": order_two_orbit_counterexample(),
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    path = Path(path)
    saved = json.loads(path.read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "promotion_regression", "order_two_orbit_closure_counterexample",
        "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "promotion-transport-round33-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    return {
        "n_records": len(saved["promotion_regression"]),
        "paths_checked": sum(row["paths_covered_by_terminal_pairs"]
                             for row in saved["promotion_regression"]),
        "terminal_pairs_checked": sum(row["odd_prefixes_checked"]
                                      for row in saved["promotion_regression"]),
        "promotions_checked": sum(row["promotions_checked_including_odd_prefixes"]
                                  for row in saved["promotion_regression"]),
        "order_two_direct_orbit_closures_rejected": len(
            saved["order_two_orbit_closure_counterexample"]["candidates"]),
        "new_chains_added_to_official_family": 0,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main() -> None:
    if not __debug__:
        raise SystemExit("optimized mode disables construction checks; refusing to run")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=8)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--force", action="store_true")
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    require(not (args.output and args.verify), "choose --output or --verify")
    if args.verify:
        require(not args.force, "--force is meaningless with --verify")
        print(json.dumps(verify_witness(args.verify), ensure_ascii=False, indent=2))
        return
    result = build_analysis(args.max_n)
    text = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        if args.output.exists() and not args.force:
            raise SystemExit(f"refusing to overwrite {args.output}; pass --force explicitly")
        args.output.write_text(text, encoding="utf-8")
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
