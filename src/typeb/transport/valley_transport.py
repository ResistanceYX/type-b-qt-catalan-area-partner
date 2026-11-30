#!/usr/bin/env python3
"""Valley transport and the reduced-comajor-flat graph.

Round 31B proves the arbitrary-order statements in 成果.md §36.  All graph
constructions and coordinate formulas are target-independent and call no solver.
Only candidate_obstruction reads the fixed order-two reference target.  The flat
components are a diagnostic chain partition, not an addition to the official
SL2-string family and not a natural area partner.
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
from typeb.coordinates import two_row


class VerificationError(ValueError):
    """A valley identity, flat component, or saved witness failed verification."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def height(word: str) -> int:
    terminal.validate_prefix(word)
    return word.count("N") - word.count("E")


def valley_image(word: str, position: int) -> str:
    """Swap EN -> NE, where position is the one-based position of E."""
    terminal.validate_prefix(word)
    require(type(position) is int and 1 <= position < len(word), (word, position))
    require(word[position - 1:position + 1] == "EN", (word, position))
    image = word[:position - 1] + "NE" + word[position + 1:]
    terminal.validate_prefix(image)
    return image


def valley_record(word: str, position: int) -> dict:
    """Three-pair descent transport for one valley, on any ballot prefix."""
    image = valley_image(word, position)
    m = len(word)
    i = position
    left = int(i > 1 and word[i - 2] == "N")
    right = int(i + 1 < m and word[i + 1] == "E")
    central = m - i
    descent_delta = 1 - left - right
    comajor_delta = (1 - left - right) * central - left + right
    major_delta = (1 - left - right) * i + left - right
    reduced_delta = (1 - left - right) * (central - 1) + right - left
    record = {
        "word": word,
        "image": image,
        "position": i,
        "left_N": left,
        "right_E": right,
        "descent_delta": descent_delta,
        "comajor_delta": comajor_delta,
        "major_delta": major_delta,
        "reduced_comajor_delta": reduced_delta,
    }
    require(terminal.descent_count(image) - terminal.descent_count(word) == descent_delta,
            record)
    require(terminal.comajor_index(image) - terminal.comajor_index(word) == comajor_delta,
            record)
    require(terminal.major_index(image) - terminal.major_index(word) == major_delta,
            record)
    require(terminal.reduced_comajor(image) - terminal.reduced_comajor(word) == reduced_delta,
            record)
    is_flat = reduced_delta == 0
    require(is_flat == (left == 0 and right == 0 and i == m - 1), record)
    require(is_flat == (word.endswith("EEN") and i == m - 1), record)
    return record


def path_valley_record(word: str, position: int) -> dict:
    """Add area and shape checks when the ballot prefix is a Type B path."""
    n = len(word) // 2
    two_row.shape_of(word)
    record = valley_record(word, position)
    image = record["image"]
    two_row.shape_of(image)
    record["area"] = research.area(word)
    record["image_area"] = research.area(image)
    record["area_delta"] = record["image_area"] - record["area"]
    require(record["area_delta"] == 1, record)
    require(two_row.shape_of(word) == two_row.shape_of(image), record)
    require(n * 2 == len(word), (n, word))
    return record


def _add_edge(adjacency: dict[str, set[str]], lower: str, upper: str) -> None:
    require(terminal.reduced_comajor(lower) == terminal.reduced_comajor(upper),
            (lower, upper))
    adjacency[lower].add(upper)
    adjacency[upper].add(lower)


def flat_components(n: int) -> list[list[str]]:
    """Connected components of all R-preserving Type B area covers."""
    paths = research.enumerate_paths(n)
    legal = set(paths)
    adjacency = {word: set() for word in paths}
    for word in paths:
        if word.endswith("E"):
            _add_edge(adjacency, word, terminal.terminal_raise(word))
        for position in range(1, len(word)):
            if word[position - 1:position + 1] != "EN":
                continue
            record = path_valley_record(word, position)
            if record["reduced_comajor_delta"] == 0:
                _add_edge(adjacency, word, record["image"])
    unseen = set(paths)
    components = []
    while unseen:
        seed = min(unseen)
        stack = [seed]
        unseen.remove(seed)
        words = []
        while stack:
            word = stack.pop()
            words.append(word)
            for image in adjacency[word]:
                if image in unseen:
                    unseen.remove(image)
                    stack.append(image)
        words.sort(key=lambda item: (research.area(item), item))
        components.append(words)
    components.sort(key=lambda words: (research.area(words[0]), tuple(words)))
    require(sum(map(len, components)) == len(paths), n)
    require({word for words in components for word in words} == legal, n)
    return components


def component_record(words: list[str]) -> dict:
    areas = [research.area(word) for word in words]
    reduced = {terminal.reduced_comajor(word) for word in words}
    require(len(reduced) == 1, words)
    require(areas == list(range(areas[0], areas[0] + len(words))), words)
    require(len(words) in {2, 4}, words)
    r = reduced.pop()
    m = areas[0]
    length = len(words)
    if length == 4:
        prefix = words[0][:-2]
        expected = [prefix + "EE", prefix + "EN", prefix + "NE", prefix + "NN"]
        require(words == expected, (words, expected))
        require(height(prefix) >= 2 and prefix.endswith("E"), (prefix, words))
        kind = "quartet"
    else:
        require(words[0].endswith("E") and terminal.terminal_raise(words[0]) == words[1],
                words)
        kind = "terminal_pair"
    return {
        "kind": kind,
        "length": length,
        "words": words,
        "minimum_area": m,
        "reduced_comajor": r,
        "string_defect": r - (2 * m + length - 1),
        "direct_R_minus_area_string_compatible": r == 2 * m + length - 1,
    }


def expected_quartets(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return math.comb(2 * n - 3, n - 3) if n >= 3 else 0


def _terms(counter: collections.Counter) -> list[list[int]]:
    return [[int(key), int(value)] for key, value in sorted(counter.items())]


def verify_valley_transport(max_n: int = 9) -> list[dict]:
    """Exhaustive regression; arbitrary-order proofs are in 成果.md §36."""
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = research.enumerate_paths(n)
        legal = set(paths)
        context_counts = collections.Counter()
        reduced_deltas = collections.Counter()
        valley_edges = flat_valley_edges = 0
        valley_digest = hashlib.sha256()
        for word in paths:
            for position in range(1, len(word)):
                if word[position - 1:position + 1] != "EN":
                    continue
                record = path_valley_record(word, position)
                image = record["image"]
                require(image in legal and image in research.local_covers(word, legal), record)
                key = (record["left_N"], record["right_E"])
                context_counts[key] += 1
                reduced_deltas[record["reduced_comajor_delta"]] += 1
                flat_valley_edges += record["reduced_comajor_delta"] == 0
                valley_edges += 1
                valley_digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                                     .encode("ascii") + b"\0")
        expected_valleys = (n - 1) * math.comb(2 * n - 1, n - 1)
        quartets = expected_quartets(n)
        terminal_pairs = math.comb(2 * n - 1, n)
        require(valley_edges == expected_valleys, (n, valley_edges, expected_valleys))
        require(flat_valley_edges == quartets, (n, flat_valley_edges, quartets))

        components = flat_components(n)
        records = [component_record(words) for words in components]
        pair_records = [record for record in records if record["length"] == 2]
        quartet_records = [record for record in records if record["length"] == 4]
        require(len(quartet_records) == quartets, (n, len(quartet_records), quartets))
        require(len(pair_records) == terminal_pairs - 2 * quartets, n)
        require(len(records) == terminal_pairs - quartets, n)
        component_digest = hashlib.sha256()
        defect_counts = {2: collections.Counter(), 4: collections.Counter()}
        for record in records:
            defect_counts[record["length"]][record["string_defect"]] += 1
            component_digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                                    .encode("ascii") + b"\0")
        compatible = collections.Counter(
            record["length"] for record in records
            if record["direct_R_minus_area_string_compatible"]
        )
        required_longest = n * n + 1
        max_length = max(record["length"] for record in records)
        require((max_length >= required_longest) == (n == 1), (n, max_length))
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "valley_edges_checked": valley_edges,
            "valley_context_counts": {
                f"{left}{right}": context_counts[left, right]
                for left in (0, 1) for right in (0, 1)
            },
            "reduced_comajor_delta_terms": _terms(reduced_deltas),
            "flat_valley_edges": flat_valley_edges,
            "terminal_R_flat_edges": terminal_pairs,
            "flat_components": len(records),
            "flat_terminal_pair_components": len(pair_records),
            "flat_quartet_components": len(quartet_records),
            "flat_component_vertices": sum(map(len, components)),
            "maximum_flat_component_length": max_length,
            "required_longest_target_string_length": required_longest,
            "flat_graph_has_required_longest_string": max_length >= required_longest,
            "direct_R_minus_area_string_compatible_pairs": compatible[2],
            "direct_R_minus_area_string_compatible_quartets": compatible[4],
            "pair_string_defect_terms": _terms(defect_counts[2]),
            "quartet_string_defect_terms": _terms(defect_counts[4]),
            "valley_rows_sha256": valley_digest.hexdigest(),
            "flat_components_sha256": component_digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(row["paths_checked"] for row in reports) == 66196, reports)
        require(sum(row["valley_edges_checked"] for row in reports) == 252763, reports)
        require(sum(row["flat_valley_edges"] for row in reports) == 6733, reports)
        require(sum(row["flat_components"] for row in reports) == 26365, reports)
    return reports


def candidate_obstruction() -> dict:
    """Only this function reads a reference target, fixed at order two."""
    strings = research.sl2_decompose(two_row.N2_TARGET)
    required_lengths = sorted(length for _, length in strings)
    actual_lengths = sorted(len(words) for words in flat_components(2))
    require(required_lengths == [1, 5], required_lengths)
    require(actual_lengths == [2, 2, 2], actual_lengths)
    return {
        "n": 2,
        "required_order_two_string_lengths": required_lengths,
        "flat_component_lengths": actual_lengths,
        "matches_required_length_multiplicities": False,
        "general_length_obstruction": "For n>=2, the required longest length n^2+1 exceeds four.",
        "construction_reads_target_coefficients": False,
        "obstruction_check_reads_fixed_order_two_reference": True,
        "natural_area_partner_found": False,
    }


def representative_examples() -> dict:
    valley_examples = []
    for word, position in (("NENN", 2), ("NENE", 2),
                           ("NNNEEN", 5), ("NNEENE", 4)):
        valley_examples.append(path_valley_record(word, position))
    quartet_words = ["NNNEEE", "NNNEEN", "NNNENE", "NNNENN"]
    quartet = component_record(quartet_words)
    return {
        "four_valley_contexts": valley_examples,
        "flat_quartet": quartet,
    }


def build_analysis(max_n: int = 9) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    return {
        "metadata": {
            "witness_kind": "valley-transport-round31b-v1",
            "round": "31B",
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §36",
            "coordinate_constructions_read_target_coefficients": False,
            "solver_used": False,
            "flat_components_added_to_official_family": 0,
            "official_chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_target_chain_decomposition_claimed": False,
        },
        "valley_transport_regression": verify_valley_transport(max_n),
        "candidate_obstruction": candidate_obstruction(),
        "representative_examples": representative_examples(),
    }


def verify_witness(path: Path) -> dict:
    saved = json.loads(path.read_text())
    require(type(saved) is dict and set(saved) == {
        "metadata", "valley_transport_regression", "candidate_obstruction",
        "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "valley-transport-round31b-v1", metadata)
    max_n = metadata.get("max_n")
    expected = build_analysis(max_n)
    require(saved == expected, "saved witness differs from deterministic reconstruction")
    return {
        "n_records": len(saved["valley_transport_regression"]),
        "paths_checked": sum(row["paths_checked"] for row in saved["valley_transport_regression"]),
        "valley_edges_checked": sum(
            row["valley_edges_checked"] for row in saved["valley_transport_regression"]
        ),
        "flat_components_checked": sum(
            row["flat_components"] for row in saved["valley_transport_regression"]
        ),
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
