#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/运输/valley-transport.json.

No project module or target file is imported/read, and no file is written.  All
checks use explicit ``require`` calls so ``python3 -O`` remains effective.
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
        if north < 2 * n:
            visit(word + "N", north + 1, east)
        if east < 2 * n and north >= east + 1:
            visit(word + "E", north, east + 1)

    visit("", 0, 0)
    require(len(out) == math.comb(2 * n, n), (n, len(out)))
    return out


def area(word):
    n = len(word) // 2
    total = 0
    north = east = 0
    for step in word:
        if step == "N":
            cap = north if north < n else 2 * n - north
            total += cap - east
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


def height(word):
    validate_prefix(word)
    return word.count("N") - word.count("E")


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
    dc = (1 - left - right) * central - left + right
    dm = (1 - left - right) * i + left - right
    dr = (1 - left - right) * (central - 1) + right - left
    record = {
        "word": word, "image": image, "position": i,
        "left_N": left, "right_E": right,
        "descent_delta": dd, "comajor_delta": dc,
        "major_delta": dm, "reduced_comajor_delta": dr,
    }
    require(des(image) - des(word) == dd, record)
    require(cc(image) - cc(word) == dc, record)
    require(maj(image) - maj(word) == dm, record)
    require(reduced(image) - reduced(word) == dr, record)
    flat = dr == 0
    require(flat == (left == 0 and right == 0 and i == m - 1), record)
    require(flat == (word.endswith("EEN") and i == m - 1), record)
    return record


def path_valley_record(word, position):
    require(len(word) % 2 == 0, word)
    validate_prefix(word)
    record = valley_record(word, position)
    record["area"] = area(word)
    record["image_area"] = area(record["image"])
    record["area_delta"] = record["image_area"] - record["area"]
    require(record["area_delta"] == 1, record)
    require(word.count("N") == record["image"].count("N"), record)
    return record


def add_edge(adjacency, lower, upper):
    require(reduced(lower) == reduced(upper), (lower, upper))
    adjacency[lower].add(upper)
    adjacency[upper].add(lower)


def flat_components(n):
    paths = enumerate_paths(n)
    adjacency = {word: set() for word in paths}
    for word in paths:
        if word.endswith("E"):
            add_edge(adjacency, word, terminal_raise(word))
        for position in range(1, len(word)):
            if word[position - 1:position + 1] == "EN":
                record = path_valley_record(word, position)
                if record["reduced_comajor_delta"] == 0:
                    add_edge(adjacency, word, record["image"])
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
        words.sort(key=lambda item: (area(item), item))
        components.append(words)
    components.sort(key=lambda words: (area(words[0]), tuple(words)))
    require(sum(map(len, components)) == len(paths), n)
    return components


def component_record(words):
    areas = [area(word) for word in words]
    values = {reduced(word) for word in words}
    require(len(values) == 1, words)
    require(areas == list(range(areas[0], areas[0] + len(words))), words)
    require(len(words) in {2, 4}, words)
    r = values.pop()
    m = areas[0]
    length = len(words)
    if length == 4:
        prefix = words[0][:-2]
        require(words == [prefix + "EE", prefix + "EN", prefix + "NE", prefix + "NN"],
                words)
        require(height(prefix) >= 2 and prefix.endswith("E"), words)
        kind = "quartet"
    else:
        require(words[0].endswith("E") and terminal_raise(words[0]) == words[1], words)
        kind = "terminal_pair"
    return {
        "kind": kind, "length": length, "words": words,
        "minimum_area": m, "reduced_comajor": r,
        "string_defect": r - (2 * m + length - 1),
        "direct_R_minus_area_string_compatible": r == 2 * m + length - 1,
    }


def expected_quartets(n):
    return math.comb(2 * n - 3, n - 3) if n >= 3 else 0


def terms(counter):
    return [[int(key), int(value)] for key, value in sorted(counter.items())]


def regression(max_n):
    require(type(max_n) is int and 1 <= max_n <= 9, max_n)
    reports = []
    for n in range(1, max_n + 1):
        paths = enumerate_paths(n)
        legal = set(paths)
        contexts = collections.Counter()
        deltas = collections.Counter()
        valley_edges = flat_valleys = 0
        valley_digest = hashlib.sha256()
        for word in paths:
            for position in range(1, len(word)):
                if word[position - 1:position + 1] != "EN":
                    continue
                record = path_valley_record(word, position)
                require(record["image"] in legal, record)
                key = (record["left_N"], record["right_E"])
                contexts[key] += 1
                deltas[record["reduced_comajor_delta"]] += 1
                flat_valleys += record["reduced_comajor_delta"] == 0
                valley_edges += 1
                valley_digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                                     .encode("ascii") + b"\0")
        expected_valleys = (n - 1) * math.comb(2 * n - 1, n - 1)
        quartets = expected_quartets(n)
        terminal_pairs = math.comb(2 * n - 1, n)
        require(valley_edges == expected_valleys, n)
        require(flat_valleys == quartets, n)
        records = [component_record(words) for words in flat_components(n)]
        pairs = [record for record in records if record["length"] == 2]
        quartet_records = [record for record in records if record["length"] == 4]
        require(len(pairs) == terminal_pairs - 2 * quartets, n)
        require(len(quartet_records) == quartets, n)
        require(len(records) == terminal_pairs - quartets, n)
        digest = hashlib.sha256()
        defects = {2: collections.Counter(), 4: collections.Counter()}
        for record in records:
            defects[record["length"]][record["string_defect"]] += 1
            digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                          .encode("ascii") + b"\0")
        compatible = collections.Counter(
            record["length"] for record in records
            if record["direct_R_minus_area_string_compatible"]
        )
        required_longest = n * n + 1
        max_length = max(record["length"] for record in records)
        require((max_length >= required_longest) == (n == 1), n)
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "valley_edges_checked": valley_edges,
            "valley_context_counts": {
                f"{left}{right}": contexts[left, right]
                for left in (0, 1) for right in (0, 1)
            },
            "reduced_comajor_delta_terms": terms(deltas),
            "flat_valley_edges": flat_valleys,
            "terminal_R_flat_edges": terminal_pairs,
            "flat_components": len(records),
            "flat_terminal_pair_components": len(pairs),
            "flat_quartet_components": len(quartet_records),
            "flat_component_vertices": sum(record["length"] for record in records),
            "maximum_flat_component_length": max_length,
            "required_longest_target_string_length": required_longest,
            "flat_graph_has_required_longest_string": max_length >= required_longest,
            "direct_R_minus_area_string_compatible_pairs": compatible[2],
            "direct_R_minus_area_string_compatible_quartets": compatible[4],
            "pair_string_defect_terms": terms(defects[2]),
            "quartet_string_defect_terms": terms(defects[4]),
            "valley_rows_sha256": valley_digest.hexdigest(),
            "flat_components_sha256": digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 9:
        require(sum(row["paths_checked"] for row in reports) == 66196, reports)
        require(sum(row["valley_edges_checked"] for row in reports) == 252763, reports)
        require(sum(row["flat_valley_edges"] for row in reports) == 6733, reports)
        require(sum(row["flat_components"] for row in reports) == 26365, reports)
    return reports


def sl2_decompose(target):
    remaining = collections.Counter(target)
    strings = []
    while +remaining:
        remaining += collections.Counter()
        amax = max(a for (a, _), coefficient in remaining.items() if coefficient > 0)
        bmin = min(s for (a, s), coefficient in remaining.items()
                   if a == amax and coefficient > 0)
        length = amax - bmin + 1
        m = bmin
        for i in range(length):
            key = (amax - i, bmin + i)
            require(remaining[key] > 0, (m, length, key))
            remaining[key] -= 1
        strings.append((m, length))
    return strings


def obstruction():
    target = collections.Counter({
        (0, 4): 1, (1, 1): 1, (1, 3): 1,
        (2, 2): 1, (3, 1): 1, (4, 0): 1,
    })
    required = sorted(length for _, length in sl2_decompose(target))
    actual = sorted(len(words) for words in flat_components(2))
    require(required == [1, 5], required)
    require(actual == [2, 2, 2], actual)
    return {
        "n": 2,
        "required_order_two_string_lengths": required,
        "flat_component_lengths": actual,
        "matches_required_length_multiplicities": False,
        "general_length_obstruction": "For n>=2, the required longest length n^2+1 exceeds four.",
        "construction_reads_target_coefficients": False,
        "obstruction_check_reads_fixed_order_two_reference": True,
        "natural_area_partner_found": False,
    }


def examples():
    valleys = [path_valley_record(word, position) for word, position in (
        ("NENN", 2), ("NENE", 2), ("NNNEEN", 5), ("NNEENE", 4),
    )]
    quartet = component_record(["NNNEEE", "NNNEEN", "NNNENE", "NNNENN"])
    return {"four_valley_contexts": valleys, "flat_quartet": quartet}


def build_analysis(max_n):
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
        "valley_transport_regression": regression(max_n),
        "candidate_obstruction": obstruction(),
        "representative_examples": examples(),
    }


def verify(path):
    saved = json.loads(path.read_text())
    require(type(saved) is dict and set(saved) == {
        "metadata", "valley_transport_regression", "candidate_obstruction",
        "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "valley-transport-round31b-v1", metadata)
    expected = build_analysis(metadata.get("max_n"))
    require(saved == expected, "saved witness differs from independent reconstruction")
    rows = saved["valley_transport_regression"]
    return {
        "n_records": len(rows),
        "paths_checked": sum(row["paths_checked"] for row in rows),
        "valley_edges_checked": sum(row["valley_edges_checked"] for row in rows),
        "flat_components_checked": sum(row["flat_components"] for row in rows),
        "independent_standard_library_verifier": True,
        "official_chain_count_or_coverage_changed": False,
        "natural_area_partner_claimed": False,
        "complete_target_chain_decomposition_claimed": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    digest = hashlib.sha256(args.witness.read_bytes()).hexdigest()
    if args.sha256:
        require(digest == args.sha256, (digest, args.sha256))
    print(json.dumps(verify(args.witness), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
