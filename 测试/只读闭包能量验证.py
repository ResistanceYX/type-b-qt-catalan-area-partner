#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/运输/closure-energy.json.

No project module or target file is imported/read, and no file is written.
The flat graphs are rebuilt from explicit adjacency rather than imported from
round 31B.  Explicit exceptions keep verification active under ``python -O``.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def enumerate_paths(n):
    require(type(n) is int and n >= 1, n)
    out = []

    def visit(word, north, east):
        if len(word) == 2 * n:
            out.append(word)
            return
        visit(word + "N", north + 1, east)
        if east < north:
            visit(word + "E", north, east + 1)

    visit("", 0, 0)
    require(len(out) == math.comb(2 * n, n), (n, len(out)))
    return out


def area(word):
    n = len(word) // 2
    total = north = east = 0
    for step in word:
        if step == "N":
            capacity = north if north < n else 2 * n - north
            total += capacity - east
            north += 1
        else:
            east += 1
    return total


def validate_prefix(word):
    require(type(word) is str and set(word) <= {"N", "E"}, word)
    north = east = 0
    for step in word:
        north += step == "N"
        east += step == "E"
        require(north >= east, word)
    return word


def descents(word):
    validate_prefix(word)
    return tuple(i + 1 for i in range(len(word) - 1) if word[i:i + 2] == "NE")


def des(word):
    return len(descents(word))


def cc(word):
    return sum(len(word) - i for i in descents(word))


def maj(word):
    return sum(descents(word))


def reduced(word):
    return cc(word) - des(word)


def raw_cc(word):
    require(type(word) is str and set(word) <= {"N", "E"}, word)
    return sum(len(word) - i for i in range(1, len(word))
               if word[i - 1:i + 1] == "NE")


def closure_word(word, letter):
    validate_prefix(word)
    require(word and letter in {"E", "N"}, (word, letter))
    return word[:-1] + letter


def closure_energy(word, letter):
    return raw_cc(closure_word(word, letter))


def energy_record(word):
    validate_prefix(word)
    require(bool(word), word)
    full = raw_cc(word)
    prefix = word[:-1]
    epsilon = int(prefix.endswith("N"))
    e_value = closure_energy(word, "E")
    n_value = closure_energy(word, "N")
    require(e_value == full + int(word.endswith("NN")), word)
    require(n_value == full - int(word.endswith("NE")), word)
    require(e_value == raw_cc(prefix) + des(prefix) + epsilon, word)
    require(n_value == raw_cc(prefix) + des(prefix), word)
    require(e_value - n_value == epsilon, word)
    return {
        "word": word,
        "comajor": full,
        "E_closure_word": closure_word(word, "E"),
        "N_closure_word": closure_word(word, "N"),
        "E_closure_energy": e_value,
        "N_closure_energy": n_value,
        "prefix_descents": des(prefix),
        "prefix_ends_N": epsilon,
    }


def terminal_raise(word):
    require(len(word) % 2 == 0 and word.endswith("E"), word)
    validate_prefix(word)
    image = word[:-1] + "N"
    validate_prefix(image)
    return image


def valley_image(word, position):
    validate_prefix(word)
    require(type(position) is int and 1 <= position < len(word), (word, position))
    require(word[position - 1:position + 1] == "EN", (word, position))
    image = word[:position - 1] + "NE" + word[position + 1:]
    validate_prefix(image)
    return image


def valley_record(word, position):
    image = valley_image(word, position)
    m = len(word)
    i = position
    left = int(i > 1 and word[i - 2] == "N")
    right = int(i + 1 < m and word[i + 1] == "E")
    central = m - i
    dd = 1 - left - right
    dc = dd * central - left + right
    dm = dd * i + left - right
    dr = dd * (central - 1) + right - left
    require(des(image) - des(word) == dd, (word, position))
    require(cc(image) - cc(word) == dc, (word, position))
    require(maj(image) - maj(word) == dm, (word, position))
    require(reduced(image) - reduced(word) == dr, (word, position))
    before = energy_record(word)
    after = energy_record(image)
    # Independent suffix correction, not the project module's lookup table.
    e_delta = dc + int(image.endswith("NN")) - int(word.endswith("NN"))
    n_delta = dc - int(image.endswith("NE")) + int(word.endswith("NE"))
    require(e_delta == after["E_closure_energy"] - before["E_closure_energy"],
            (word, position))
    require(n_delta == after["N_closure_energy"] - before["N_closure_energy"],
            (word, position))
    e_flat = e_delta == 0
    n_flat = n_delta == 0
    require(not e_flat, (word, position))
    require(n_flat == (left == 0 and right == 0 and i == m - 1), (word, position))
    require(n_flat == (word.endswith("EEN") and i == m - 1), (word, position))
    return {
        "word": word,
        "image": image,
        "position": i,
        "left_N": left,
        "right_E": right,
        "descent_delta": dd,
        "comajor_delta": dc,
        "major_delta": dm,
        "reduced_comajor_delta": dr,
        "area": area(word),
        "image_area": area(image),
        "area_delta": area(image) - area(word),
        "E_closure_delta": e_delta,
        "N_closure_delta": n_delta,
        "E_closure_flat": e_flat,
        "N_closure_flat": n_flat,
    }


def height(word):
    validate_prefix(word)
    return word.count("N") - word.count("E")


def expected_quartets(n):
    require(type(n) is int and n >= 1, n)
    return math.comb(2 * n - 3, n - 3) if n >= 3 else 0


def components_from_edges(paths, flat_valley_edges):
    """Independently rebuild connected components from explicit adjacency."""
    legal = set(paths)
    adjacency = {word: set() for word in paths}

    def add(lower, upper):
        require(lower in legal and upper in legal, (lower, upper))
        adjacency[lower].add(upper)
        adjacency[upper].add(lower)

    for word in paths:
        if word.endswith("E"):
            add(word, terminal_raise(word))
    for lower, upper in flat_valley_edges:
        add(lower, upper)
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
        words.sort(key=lambda w: (area(w), w))
        components.append(words)
    components.sort(key=lambda words: (area(words[0]), tuple(words)))
    require(sum(map(len, components)) == len(paths), len(paths))
    return components


def component_record(words, letter):
    require(letter in {"E", "N"}, letter)
    areas = [area(word) for word in words]
    energies = {closure_energy(word, letter) for word in words}
    require(len(energies) == 1, (letter, words))
    require(areas == list(range(areas[0], areas[0] + len(words))), words)
    length = len(words)
    require(length == 2 if letter == "E" else length in {2, 4}, (letter, words))
    if length == 2:
        require(words[0].endswith("E") and terminal_raise(words[0]) == words[1], words)
        kind = "terminal_pair"
    else:
        prefix = words[0][:-2]
        require(words == [prefix + "EE", prefix + "EN", prefix + "NE", prefix + "NN"],
                words)
        require(prefix.endswith("E") and height(prefix) >= 2, words)
        kind = "quartet"
    minimum = areas[0]
    energy = energies.pop()
    return {
        "kind": kind,
        "length": length,
        "words": words,
        "minimum_area": minimum,
        "closure_energy": energy,
        "string_defect": energy - (2 * minimum + length - 1),
        "direct_closure_minus_area_string_compatible":
            energy == 2 * minimum + length - 1,
    }


def terms(counter):
    return [[int(key), int(value)] for key, value in sorted(counter.items())]


def digest_records(records):
    digest = hashlib.sha256()
    for record in records:
        digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                      .encode("ascii") + b"\0")
    return digest.hexdigest()


def extreme_words(n):
    return {
        "minimum": sorted(["N" * (2 * n), "N" * (2 * n - 1) + "E"]),
        "maximum": sorted(["NE" * n, "NE" * (n - 1) + "NN"]),
    }


def regression(max_n):
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = enumerate_paths(n)
        legal = set(paths)
        energy_rows = []
        values = {"E": {}, "N": {}}
        terminal_pairs = 0
        for word in paths:
            record = energy_record(word)
            energy_rows.append(record)
            for letter in ("E", "N"):
                values[letter][word] = record[f"{letter}_closure_energy"]
            if word.endswith("E"):
                image = terminal_raise(word)
                require(area(image) == area(word) + 1, word)
                for letter in ("E", "N"):
                    require(closure_energy(word, letter) == closure_energy(image, letter),
                            (letter, word, image))
                terminal_pairs += 1
        require(terminal_pairs == math.comb(2 * n - 1, n), n)
        extrema = extreme_words(n)
        for letter in ("E", "N"):
            minimum = min(values[letter].values())
            maximum = max(values[letter].values())
            require(minimum == (1 if letter == "E" else 0), (n, letter, minimum))
            require(maximum == n * n - (letter == "N"), (n, letter, maximum))
            require(sorted(w for w, v in values[letter].items() if v == minimum)
                    == extrema["minimum"], (n, letter, "minimum"))
            require(sorted(w for w, v in values[letter].items() if v == maximum)
                    == extrema["maximum"], (n, letter, "maximum"))

        delta_counts = {"E": collections.Counter(), "N": collections.Counter()}
        flat_valleys = {"E": 0, "N": 0}
        flat_valley_edges = {"E": [], "N": []}
        valley_rows = []
        for word in paths:
            for position in range(1, 2 * n):
                if word[position - 1:position + 1] != "EN":
                    continue
                record = valley_record(word, position)
                require(record["image"] in legal and record["area_delta"] == 1, record)
                valley_rows.append(record)
                for letter in ("E", "N"):
                    delta = record[f"{letter}_closure_delta"]
                    delta_counts[letter][delta] += 1
                    flat_valleys[letter] += delta == 0
                    if delta == 0:
                        flat_valley_edges[letter].append((word, record["image"]))
        valley_edges = len(valley_rows)
        require(valley_edges == (n - 1) * math.comb(2 * n - 1, n - 1), n)
        require(flat_valleys["E"] == 0, n)
        require(flat_valleys["N"] == expected_quartets(n), n)

        records = {}
        for letter in ("E", "N"):
            components = components_from_edges(paths, flat_valley_edges[letter])
            require({w for words in components for w in words} == legal, (n, letter))
            records[letter] = [component_record(words, letter) for words in components]
        quartets = expected_quartets(n)
        require(len(records["E"]) == terminal_pairs, n)
        require(sum(r["length"] == 4 for r in records["E"]) == 0, n)
        require(sum(r["length"] == 2 for r in records["N"]) == terminal_pairs - 2 * quartets,
                n)
        require(sum(r["length"] == 4 for r in records["N"]) == quartets, n)
        require(len(records["N"]) == terminal_pairs - quartets, n)

        defects = {"E_pair": collections.Counter(),
                   "N_pair": collections.Counter(), "N_quartet": collections.Counter()}
        compatible = {"E_pair": 0, "N_pair": 0, "N_quartet": 0}
        longest = {"E": 0, "N": 0}
        for letter in ("E", "N"):
            for record in records[letter]:
                key = f"{letter}_pair" if record["length"] == 2 else "N_quartet"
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
            "energy_rows_sha256": digest_records(energy_rows),
            "valley_rows_sha256": digest_records(valley_rows),
            "E_components_sha256": digest_records(records["E"]),
            "N_components_sha256": digest_records(records["N"]),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(r["paths_checked"] for r in reports) == 66196, reports)
        require(sum(r["terminal_pairs_checked"] for r in reports) == 33098, reports)
        require(sum(r["valley_edges_checked"] for r in reports) == 252763, reports)
        require(sum(r["E_flat_components"] for r in reports) == 33098, reports)
        require(sum(r["N_flat_components"] for r in reports) == 26365, reports)
        require(sum(r["N_flat_quartet_components"] for r in reports) == 6733, reports)
    return reports


def representative_examples():
    valley_examples = [valley_record(word, position) for word, position in (
        ("NENN", 2), ("NENE", 2), ("NNNEEN", 5), ("NNEENE", 4))]
    extremes = []
    for word in ("NNNNNN", "NNNNNE", "NENENN", "NENENE"):
        record = energy_record(word)
        record["area"] = area(word)
        extremes.append(record)
    quartet = component_record(["NNNEEE", "NNNEEN", "NNNENE", "NNNENN"], "N")
    return {
        "four_valley_contexts": valley_examples,
        "order_three_extreme_terminal_pairs": extremes,
        "N_closure_flat_quartet": quartet,
    }


def build_analysis(max_n):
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
        "closure_energy_regression": regression(max_n),
        "representative_examples": representative_examples(),
    }


def verify(path):
    saved = json.loads(path.read_text())
    require(type(saved) is dict and set(saved) == {
        "metadata", "closure_energy_regression", "representative_examples",
    }, "unexpected top-level fields")
    require(saved["metadata"].get("witness_kind") == "terminal-closure-energy-round32-v1",
            saved["metadata"])
    require(saved["metadata"].get("target_coefficients_read") is False, saved["metadata"])
    expected = build_analysis(saved["metadata"].get("max_n"))
    require(saved == expected, "saved witness differs from independent reconstruction")
    rows = saved["closure_energy_regression"]
    return {
        "n_records": len(rows),
        "paths_checked": sum(r["paths_checked"] for r in rows),
        "valley_edges_checked": sum(r["valley_edges_checked"] for r in rows),
        "E_flat_components_checked": sum(r["E_flat_components"] for r in rows),
        "N_flat_components_checked": sum(r["N_flat_components"] for r in rows),
        "independent_standard_library_verifier": True,
        "target_file_read": False,
        "official_chain_count_or_coverage_changed": False,
        "natural_area_partner_claimed": False,
        "complete_target_chain_decomposition_claimed": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    if args.sha256 is not None:
        digest = hashlib.sha256(args.witness.read_bytes()).hexdigest()
        require(digest == args.sha256, (digest, args.sha256))
    print(json.dumps(verify(args.witness), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
