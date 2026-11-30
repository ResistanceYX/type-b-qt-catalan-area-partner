#!/usr/bin/env python3
"""Terminal comajor closures and their range--flatness dichotomy.

Round 32 studies the upper and lower comajor values on each terminal pair.
Both energies are target-independent and terminal-pair constant.  The upper
closure has the required maximum n^2 but admits no flat valley; the lower
closure has the same flat graph as round 31B but maximum only n^2-1.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.transport import terminal_transport as terminal
from typeb.transport import valley_transport as valley


class VerificationError(ValueError):
    """A closure identity, transport formula, or saved witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def raw_comajor(word: str) -> int:
    """Comajor of a binary word, without requiring the ballot condition."""
    require(isinstance(word, str) and set(word) <= {"N", "E"}, word)
    return sum(len(word) - i for i in range(1, len(word))
               if word[i - 1:i + 1] == "NE")


def closure_word(word: str, letter: str) -> str:
    """Replace the last letter, normalizing a terminal pair to E or N."""
    terminal.validate_prefix(word)
    require(word and letter in {"E", "N"}, (word, letter))
    return word[:-1] + letter


def closure_energy(word: str, letter: str) -> int:
    """Comajor of the E- or N-normalized member of the terminal pair."""
    return raw_comajor(closure_word(word, letter))


def energy_record(word: str) -> dict:
    """Suffix formulas and both terminal-closure energies."""
    terminal.validate_prefix(word)
    require(bool(word), word)
    cc = raw_comajor(word)
    e_value = closure_energy(word, "E")
    n_value = closure_energy(word, "N")
    prefix = word[:-1]
    epsilon = int(prefix.endswith("N"))
    require(e_value == cc + int(word.endswith("NN")), word)
    require(n_value == cc - int(word.endswith("NE")), word)
    require(e_value == raw_comajor(prefix) + terminal.descent_count(prefix) + epsilon,
            word)
    require(n_value == raw_comajor(prefix) + terminal.descent_count(prefix), word)
    require(e_value - n_value == epsilon, word)
    return {
        "word": word,
        "comajor": cc,
        "E_closure_word": closure_word(word, "E"),
        "N_closure_word": closure_word(word, "N"),
        "E_closure_energy": e_value,
        "N_closure_energy": n_value,
        "prefix_descents": terminal.descent_count(prefix),
        "prefix_ends_N": epsilon,
    }


def expected_valley_deltas(m: int, i: int, left: int, right: int) -> tuple[int, int]:
    """The (E-closure, N-closure) transport table for one EN -> NE swap."""
    require(type(m) is int and type(i) is int and 1 <= i < m, (m, i))
    require(left in {0, 1} and right in {0, 1}, (left, right))
    central = m - i
    comajor_delta = (1 - left - right) * central - left + right
    if i <= m - 3:
        return comajor_delta, comajor_delta
    if i == m - 2:
        return {
            (0, 0): (1, 2),
            (0, 1): (1, 2),
            (1, 0): (-2, -1),
            (1, 1): (-2, -1),
        }[left, right]
    require(right == 0, (m, i, left, right))
    return {(0, 0): (1, 0), (1, 0): (-1, -2)}[left, right]


def path_valley_energy_record(word: str, position: int) -> dict:
    """Transport both closures across a Type B valley cover."""
    record = valley.path_valley_record(word, position)
    m = len(word)
    i = position
    left = record["left_N"]
    right = record["right_E"]
    before = energy_record(word)
    after = energy_record(record["image"])
    e_delta = after["E_closure_energy"] - before["E_closure_energy"]
    n_delta = after["N_closure_energy"] - before["N_closure_energy"]
    expected = expected_valley_deltas(m, i, left, right)
    require((e_delta, n_delta) == expected, (record, expected))
    e_flat = e_delta == 0
    n_flat = n_delta == 0
    require(not e_flat, record)
    require(n_flat == (left == 0 and right == 0 and i == m - 1), record)
    require(n_flat == (word.endswith("EEN") and i == m - 1), record)
    record.update({
        "E_closure_delta": e_delta,
        "N_closure_delta": n_delta,
        "E_closure_flat": e_flat,
        "N_closure_flat": n_flat,
    })
    return record


def flat_components(n: int, letter: str) -> list[list[str]]:
    """The complete flat partition, using the proved valley classification."""
    require(type(n) is int and n >= 1 and letter in {"E", "N"}, (n, letter))
    if letter == "N":
        components = valley.flat_components(n)
    else:
        paths = research.enumerate_paths(n)
        components = []
        for word in paths:
            if word.endswith("E"):
                image = terminal.terminal_raise(word)
                components.append(sorted([word, image], key=lambda w: (research.area(w), w)))
        components.sort(key=lambda words: (research.area(words[0]), tuple(words)))
    for words in components:
        energies = {closure_energy(word, letter) for word in words}
        require(len(energies) == 1, (letter, words))
    return components


def component_record(words: list[str], letter: str) -> dict:
    """Area, common closure energy, and direct string defect of a component."""
    require(letter in {"E", "N"}, letter)
    areas = [research.area(word) for word in words]
    energies = {closure_energy(word, letter) for word in words}
    require(len(energies) == 1, words)
    require(areas == list(range(areas[0], areas[0] + len(words))), words)
    length = len(words)
    if letter == "E":
        require(length == 2, words)
    else:
        require(length in {2, 4}, words)
    if length == 2:
        require(words[0].endswith("E") and terminal.terminal_raise(words[0]) == words[1],
                words)
        kind = "terminal_pair"
    else:
        prefix = words[0][:-2]
        require(words == [prefix + "EE", prefix + "EN", prefix + "NE", prefix + "NN"],
                words)
        require(prefix.endswith("E") and valley.height(prefix) >= 2, words)
        kind = "quartet"
    minimum_area = areas[0]
    energy = energies.pop()
    return {
        "kind": kind,
        "length": length,
        "words": words,
        "minimum_area": minimum_area,
        "closure_energy": energy,
        "string_defect": energy - (2 * minimum_area + length - 1),
        "direct_closure_minus_area_string_compatible":
            energy == 2 * minimum_area + length - 1,
    }


def terms(counter: collections.Counter) -> list[list[int]]:
    return [[int(key), int(value)] for key, value in sorted(counter.items())]


def extreme_words(n: int) -> dict[str, list[str]]:
    require(type(n) is int and n >= 1, n)
    alternating = "NE" * n
    paired_alternating = "NE" * (n - 1) + "NN"
    return {
        "minimum": sorted(["N" * (2 * n), "N" * (2 * n - 1) + "E"]),
        "maximum": sorted([alternating, paired_alternating]),
    }


def _component_digest(records: list[dict]) -> str:
    digest = hashlib.sha256()
    for record in records:
        digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                      .encode("ascii") + b"\0")
    return digest.hexdigest()


def verify_closure_energy(max_n: int = 9) -> list[dict]:
    """Exhaustive regression; arbitrary-order proofs are in 成果.md §37."""
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = research.enumerate_paths(n)
        legal = set(paths)
        energy_digest = hashlib.sha256()
        energies = {"E": {}, "N": {}}
        terminal_pairs = 0
        for word in paths:
            record = energy_record(word)
            energy_digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                                 .encode("ascii") + b"\0")
            for letter in ("E", "N"):
                energies[letter][word] = record[f"{letter}_closure_energy"]
            if word.endswith("E"):
                image = terminal.terminal_raise(word)
                require(image in legal, (word, image))
                require(research.area(image) == research.area(word) + 1, word)
                for letter in ("E", "N"):
                    require(closure_energy(word, letter) == closure_energy(image, letter),
                            (letter, word, image))
                terminal_pairs += 1
        require(terminal_pairs == math.comb(2 * n - 1, n), n)

        extrema = extreme_words(n)
        for letter in ("E", "N"):
            values = energies[letter]
            minimum = min(values.values())
            maximum = max(values.values())
            require(minimum == (1 if letter == "E" else 0), (n, letter, minimum))
            require(maximum == n * n - (letter == "N"), (n, letter, maximum))
            minimizers = sorted(word for word, value in values.items() if value == minimum)
            maximizers = sorted(word for word, value in values.items() if value == maximum)
            require(minimizers == extrema["minimum"], (n, letter, minimizers))
            require(maximizers == extrema["maximum"], (n, letter, maximizers))

        delta_counts = {"E": collections.Counter(), "N": collections.Counter()}
        flat_valleys = {"E": 0, "N": 0}
        valley_edges = 0
        valley_digest = hashlib.sha256()
        for word in paths:
            for position in range(1, 2 * n):
                if word[position - 1:position + 1] != "EN":
                    continue
                record = path_valley_energy_record(word, position)
                require(record["image"] in legal, record)
                for letter in ("E", "N"):
                    delta = record[f"{letter}_closure_delta"]
                    delta_counts[letter][delta] += 1
                    flat_valleys[letter] += delta == 0
                valley_edges += 1
                valley_digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                                     .encode("ascii") + b"\0")
        require(valley_edges == (n - 1) * math.comb(2 * n - 1, n - 1), n)
        require(flat_valleys["E"] == 0, n)
        require(flat_valleys["N"] == valley.expected_quartets(n), n)

        records = {}
        for letter in ("E", "N"):
            components = flat_components(n, letter)
            require({word for words in components for word in words} == legal, (n, letter))
            require(sum(map(len, components)) == len(paths), (n, letter))
            records[letter] = [component_record(words, letter) for words in components]
        quartets = valley.expected_quartets(n)
        require(len(records["E"]) == terminal_pairs, n)
        require(sum(r["length"] == 4 for r in records["E"]) == 0, n)
        require(sum(r["length"] == 2 for r in records["N"]) == terminal_pairs - 2 * quartets,
                n)
        require(sum(r["length"] == 4 for r in records["N"]) == quartets, n)
        require(len(records["N"]) == terminal_pairs - quartets, n)

        defects = {
            "E_pair": collections.Counter(),
            "N_pair": collections.Counter(),
            "N_quartet": collections.Counter(),
        }
        compatible = {"E_pair": 0, "N_pair": 0, "N_quartet": 0}
        longest = {"E": 0, "N": 0}
        for letter in ("E", "N"):
            for record in records[letter]:
                if record["length"] == 2:
                    key = f"{letter}_pair"
                else:
                    key = "N_quartet"
                defects[key][record["string_defect"]] += 1
                compatible[key] += record["direct_closure_minus_area_string_compatible"]
                longest[letter] += (
                    record["length"] == n * n + 1
                    and record["minimum_area"] == 0
                    and record["closure_energy"] == n * n
                )
        require(longest["E"] == int(n == 1), (n, longest))
        require(longest["N"] == 0, (n, longest))
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "terminal_pairs_checked": terminal_pairs,
            "valley_edges_checked": valley_edges,
            "E_minimum_energy": 1,
            "E_maximum_energy": n * n,
            "N_minimum_energy": 0,
            "N_maximum_energy": n * n - 1,
            "minimum_energy_words": extrema["minimum"],
            "maximum_energy_words": extrema["maximum"],
            "E_closure_delta_terms": terms(delta_counts["E"]),
            "N_closure_delta_terms": terms(delta_counts["N"]),
            "E_flat_valley_edges": flat_valleys["E"],
            "N_flat_valley_edges": flat_valleys["N"],
            "E_flat_components": len(records["E"]),
            "E_flat_terminal_pair_components": len(records["E"]),
            "E_flat_quartet_components": 0,
            "N_flat_components": len(records["N"]),
            "N_flat_terminal_pair_components": terminal_pairs - 2 * quartets,
            "N_flat_quartet_components": quartets,
            "E_maximum_flat_component_length": 2,
            "N_maximum_flat_component_length": max(r["length"] for r in records["N"]),
            "required_longest_target_string_length": n * n + 1,
            "required_longest_string_energy": n * n,
            "E_required_longest_string_components": longest["E"],
            "N_required_longest_string_components": longest["N"],
            "N_energy_range_admits_required_longest_string": n * n - 1 >= n * n,
            "E_direct_string_compatible_pairs": compatible["E_pair"],
            "N_direct_string_compatible_pairs": compatible["N_pair"],
            "N_direct_string_compatible_quartets": compatible["N_quartet"],
            "E_pair_string_defect_terms": terms(defects["E_pair"]),
            "N_pair_string_defect_terms": terms(defects["N_pair"]),
            "N_quartet_string_defect_terms": terms(defects["N_quartet"]),
            "energy_rows_sha256": energy_digest.hexdigest(),
            "valley_rows_sha256": valley_digest.hexdigest(),
            "E_components_sha256": _component_digest(records["E"]),
            "N_components_sha256": _component_digest(records["N"]),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(row["paths_checked"] for row in reports) == 66196, reports)
        require(sum(row["terminal_pairs_checked"] for row in reports) == 33098, reports)
        require(sum(row["valley_edges_checked"] for row in reports) == 252763, reports)
        require(sum(row["E_flat_components"] for row in reports) == 33098, reports)
        require(sum(row["N_flat_components"] for row in reports) == 26365, reports)
        require(sum(row["N_flat_quartet_components"] for row in reports) == 6733, reports)
    return reports


def representative_examples() -> dict:
    valley_examples = []
    for word, position in (("NENN", 2), ("NENE", 2),
                           ("NNNEEN", 5), ("NNEENE", 4)):
        valley_examples.append(path_valley_energy_record(word, position))
    extremes = []
    for word in ("NNNNNN", "NNNNNE", "NENENN", "NENENE"):
        record = energy_record(word)
        record["area"] = research.area(word)
        extremes.append(record)
    quartet = component_record(["NNNEEE", "NNNEEN", "NNNENE", "NNNENN"], "N")
    return {
        "four_valley_contexts": valley_examples,
        "order_three_extreme_terminal_pairs": extremes,
        "N_closure_flat_quartet": quartet,
    }


def build_analysis(max_n: int = 9) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    return {
        "metadata": {
            "witness_kind": "terminal-closure-energy-round32-v1",
            "round": 32,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §37",
            "target_coefficients_read": False,
            "solver_used": False,
            "new_chains_added_to_official_family": 0,
            "official_chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_target_chain_decomposition_claimed": False,
        },
        "closure_energy_regression": verify_closure_energy(max_n),
        "representative_examples": representative_examples(),
    }


def verify_witness(path: Path) -> dict:
    saved = json.loads(path.read_text())
    require(type(saved) is dict and set(saved) == {
        "metadata", "closure_energy_regression", "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "terminal-closure-energy-round32-v1", metadata)
    require(metadata.get("target_coefficients_read") is False, metadata)
    max_n = metadata.get("max_n")
    expected = build_analysis(max_n)
    require(saved == expected, "saved witness differs from deterministic reconstruction")
    return {
        "n_records": len(saved["closure_energy_regression"]),
        "paths_checked": sum(row["paths_checked"] for row in saved["closure_energy_regression"]),
        "valley_edges_checked": sum(
            row["valley_edges_checked"] for row in saved["closure_energy_regression"]
        ),
        "E_flat_components_checked": sum(
            row["E_flat_components"] for row in saved["closure_energy_regression"]
        ),
        "N_flat_components_checked": sum(
            row["N_flat_components"] for row in saved["closure_energy_regression"]
        ),
        "target_coefficients_read": False,
        "official_chain_count_or_coverage_changed": False,
        "natural_area_partner_claimed": False,
        "complete_target_chain_decomposition_claimed": False,
    }


def main() -> None:
    if not __debug__:
        raise SystemExit("optimized mode disables safety checks; refusing to run")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=9)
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
        args.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
