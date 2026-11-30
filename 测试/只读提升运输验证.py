#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/运输/promotion-transport.json.

No project module or target file is imported/read and no file is written.
Both JDT slides and word formulas are reconstructed here.  Explicit exceptions
keep every check active under ``python -O``.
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


def validate(word):
    require(type(word) is str and bool(word) and set(word) <= {"N", "E"}, word)
    height = 0
    for step in word:
        height += 1 if step == "N" else -1
        require(height >= 0, word)
    return word


def paths(n):
    require(type(n) is int and n >= 1, n)
    result = []

    def visit(word, height):
        if len(word) == 2 * n:
            result.append(word)
            return
        visit(word + "N", height + 1)
        if height:
            visit(word + "E", height - 1)

    visit("", 0)
    require(len(result) == math.comb(2 * n, n), n)
    return result


def area(word):
    require(len(word) % 2 == 0, word)
    validate(word)
    n = len(word) // 2
    x = y = total = 0
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            total += capacity - x
            y += 1
        else:
            x += 1
    return total


def inversion(word):
    validate(word)
    north = result = 0
    for step in word:
        if step == "N":
            north += 1
        else:
            result += north
    return result


def comajor(word):
    validate(word)
    return sum(len(word) - i for i in range(1, len(word))
               if word[i - 1:i + 1] == "NE")


def local_covers(word):
    validate(word)
    result = []
    for i in range(1, len(word)):
        if word[i - 1:i + 1] == "EN":
            image = word[:i - 1] + "NE" + word[i + 1:]
            validate(image)
            require(area(image) == area(word) + 1, (word, image))
            result.append(image)
    if word.endswith("E"):
        image = word[:-1] + "N"
        validate(image)
        require(area(image) == area(word) + 1, (word, image))
        result.append(image)
    return result


def tableau(word):
    validate(word)
    return ([i for i, step in enumerate(word, 1) if step == "N"],
            [i for i, step in enumerate(word, 1) if step == "E"])


def from_tableau(rows):
    require(type(rows) is list and len(rows) == 2, rows)
    first, second = rows
    require(len(first) >= len(second) and first + second, rows)
    total = len(first) + len(second)
    require(sorted(first + second) == list(range(1, total + 1)), rows)
    require(all(first[i] < first[i + 1] for i in range(len(first) - 1)), rows)
    require(all(second[i] < second[i + 1] for i in range(len(second) - 1)), rows)
    require(all(first[i] < second[i] for i in range(len(second))), rows)
    word = ["?"] * total
    for value in first:
        word[value - 1] = "N"
    for value in second:
        word[value - 1] = "E"
    return validate("".join(word))


def first_return(word):
    validate(word)
    height = 0
    for position, step in enumerate(word, 1):
        height += 1 if step == "N" else -1
        if height == 0:
            require(position % 2 == 0, (word, position))
            return position // 2
    return None


def core(word):
    k = first_return(word)
    letters = list(word[1:])
    if k is None:
        return "".join(letters), "N", None
    position = 2 * k - 1
    require(position <= len(letters) and letters[position - 1] == "E", (word, k))
    letters[position - 1] = "N"
    return "".join(letters), "E", k


def formula(word):
    stem, letter, _ = core(word)
    return validate(stem + letter)


def jdt(word):
    rows = tableau(word)
    rows = [list(row) for row in rows]
    total = len(word)
    require(rows[0][0] == 1, word)
    rows[0][0] = None
    r = c = 0
    down = None
    while True:
        choices = []
        if c + 1 < len(rows[r]):
            choices.append((rows[r][c + 1], r, c + 1))
        if r == 0 and c < len(rows[1]):
            choices.append((rows[1][c], 1, c))
        choices = [choice for choice in choices if choice[0] is not None]
        if not choices:
            break
        _, nr, nc = min(choices)
        if r == 0 and nr == 1:
            require(down is None, word)
            down = c + 1
        rows[r][c] = rows[nr][nc]
        rows[nr][nc] = None
        r, c = nr, nc
    rows[r][c] = total + 1
    return from_tableau([[value - 1 for value in row] for row in rows]), down


def promotion_record(word):
    image, down = jdt(word)
    k = first_return(word)
    p, q = word.count("N"), word.count("E")
    expected_delta = p + 1 - 2 * k if k is not None else -q
    delta = inversion(image) - inversion(word)
    require(image == formula(word) and down == k, (word, image, down, k))
    require((image.count("N"), image.count("E")) == (p, q), word)
    require(delta == expected_delta, (word, image, delta, expected_delta))
    record = {
        "word": word,
        "image": image,
        "shape": [p, q],
        "first_return_k": k,
        "jdt_down_column": down,
        "inversion_NE": inversion(word),
        "image_inversion_NE": inversion(image),
        "inversion_delta": delta,
    }
    if len(word) % 2 == 0:
        before, after = area(word), area(image)
        require(after - before == delta, (word, image))
        record.update({"area": before, "image_area": after, "area_delta": after - before})
    return record


def terminal_record(prefix):
    validate(prefix)
    require(len(prefix) % 2 == 1, prefix)
    n = (len(prefix) + 1) // 2
    m = 2 * n
    height = prefix.count("N") - prefix.count("E")
    require(height >= 1 and height % 2 == 1, prefix)
    r = (height - 1) // 2
    e_word, n_word = prefix + "E", prefix + "N"
    pr, er, nr = promotion_record(prefix), promotion_record(e_word), promotion_record(n_word)
    stem, _, k = core(prefix)
    if k is not None:
        kind = "first_return"
        expected_e, expected_n = stem + "EE", stem + "NE"
        changed, gap, inversion_gap = m - 1, 2, 1 - (n + r)
    elif r:
        kind = "positive_nonrectangular"
        expected_e, expected_n = stem + "EN", stem + "NN"
        changed, gap, inversion_gap = m - 1, 2, 1 - (n + r)
    else:
        kind = "positive_rectangular_exception"
        expected_e, expected_n = stem + "NE", stem + "NN"
        changed, gap, inversion_gap = m, 1, -n
    ei, ni = er["image"], nr["image"]
    require((ei, ni) == (expected_e, expected_n), (prefix, ei, ni))
    differences = [i for i, (a, b) in enumerate(zip(ei, ni), 1) if a != b]
    require(differences == [changed] and ei[changed - 1] == "E" and ni[changed - 1] == "N",
            (prefix, ei, ni))
    require(area(n_word) == area(e_word) + 1, prefix)
    require(nr["image_area"] - er["image_area"] == gap, prefix)
    require(nr["image_inversion_NE"] - er["image_inversion_NE"] == inversion_gap, prefix)
    dc = comajor(ni) - comajor(ei)
    if kind == "positive_rectangular_exception":
        require(ni == ei[:-1] + "N" and dc == -1, (prefix, ei, ni, dc))
    else:
        require(dc == int(ei.endswith("E")) - 2 * int(stem.endswith("N")),
                (prefix, ei, ni, dc))
        require(ni not in local_covers(ei), (prefix, ei, ni))
    return {
        "prefix": prefix,
        "height_parameter_r": r,
        "kind": kind,
        "prefix_image": pr["image"],
        "prefix_first_return_k": k,
        "E_word": e_word,
        "N_word": n_word,
        "E_image": ei,
        "N_image": ni,
        "E_jdt_down_column": er["jdt_down_column"],
        "N_jdt_down_column": nr["jdt_down_column"],
        "E_inversion_delta": er["inversion_delta"],
        "N_inversion_delta": nr["inversion_delta"],
        "E_area_delta": er["area_delta"],
        "N_area_delta": nr["area_delta"],
        "E_area": er["area"],
        "N_area": nr["area"],
        "E_image_area": er["image_area"],
        "N_image_area": nr["image_area"],
        "image_area_gap": nr["image_area"] - er["image_area"],
        "image_inversion_gap": nr["image_inversion_NE"] - er["image_inversion_NE"],
        "image_comajor": comajor(ei),
        "N_image_comajor": comajor(ni),
        "image_comajor_delta": dc,
        "changed_position": changed,
        "terminal_cover_preserved": kind == "positive_rectangular_exception",
    }


def terms(counter):
    return [[int(key), int(value)] for key, value in sorted(counter.items())]


def expected_counts(n):
    total = math.comb(2 * n - 1, n)
    positive = math.comb(2 * n - 2, n - 1)
    exceptional = positive // n
    nonrectangular = positive - exceptional
    returning = total - positive
    require(returning == math.comb(2 * n - 2, n), n)
    return {
        "positive_rectangular_exception": exceptional,
        "positive_nonrectangular": nonrectangular,
        "first_return": returning,
    }


def digest_update(digest, record):
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":"))
                  .encode("ascii") + b"\0")


def regression(max_n):
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    reports = []
    for n in range(1, max_n + 1):
        path_list = paths(n)
        legal = set(path_list)
        prefixes = sorted({word[:-1] for word in path_list if word.endswith("E")})
        require(len(prefixes) == math.comb(2 * n - 1, n), n)
        terminal_digest = hashlib.sha256()
        promotion_digest = hashlib.sha256()
        kinds = collections.Counter()
        gaps = collections.Counter()
        dcs = collections.Counter()
        by_kind = {kind: collections.Counter() for kind in expected_counts(n)}
        ead = collections.Counter()
        nad = collections.Counter()
        eid = collections.Counter()
        nid = collections.Counter()
        seen_e, seen_n = set(), set()
        for prefix in prefixes:
            record = terminal_record(prefix)
            kind = record["kind"]
            kinds[kind] += 1
            gaps[record["image_area_gap"]] += 1
            dcs[record["image_comajor_delta"]] += 1
            by_kind[kind][record["image_comajor_delta"]] += 1
            ead[record["E_area_delta"]] += 1
            nad[record["N_area_delta"]] += 1
            eid[record["E_inversion_delta"]] += 1
            nid[record["N_inversion_delta"]] += 1
            require(record["E_word"] in legal and record["N_word"] in legal, record)
            require(record["E_image"] in legal and record["N_image"] in legal, record)
            seen_e.add(record["E_word"])
            seen_n.add(record["N_word"])
            digest_update(terminal_digest, record)
            for word in (prefix, record["E_word"], record["N_word"]):
                digest_update(promotion_digest, promotion_record(word))
        require(seen_e | seen_n == legal and seen_e.isdisjoint(seen_n), n)
        require(len(seen_e) == len(seen_n) == len(prefixes), n)
        expected = expected_counts(n)
        require({kind: kinds[kind] for kind in expected} == expected, n)
        exceptional = expected["positive_rectangular_exception"]
        require(gaps == collections.Counter({1: exceptional, 2: len(prefixes) - exceptional}), n)
        reports.append({
            "n": n,
            "paths_covered_by_terminal_pairs": len(path_list),
            "odd_prefixes_checked": len(prefixes),
            "promotions_checked_including_odd_prefixes": len(path_list) + len(prefixes),
            "kind_counts": {kind: kinds[kind] for kind in expected},
            "image_area_gap_terms": terms(gaps),
            "image_comajor_delta_terms": terms(dcs),
            "image_comajor_delta_terms_by_kind": {
                kind: terms(by_kind[kind]) for kind in expected
            },
            "E_promotion_area_delta_terms": terms(ead),
            "N_promotion_area_delta_terms": terms(nad),
            "E_promotion_inversion_delta_terms": terms(eid),
            "N_promotion_inversion_delta_terms": terms(nid),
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


def orbit(word):
    require(len(word) % 2 == 0, word)
    start = current = word
    seen = set()
    result = []
    while current not in seen:
        seen.add(current)
        result.append(current)
        image = formula(current)
        require(jdt(current)[0] == image, (word, current, image))
        current = image
    require(current == start, (word, current, result))
    return result


def orbit_value(word, statistic):
    values = [comajor(image) for image in orbit(word)]
    return (min if statistic == "min" else max)(values)


def energy(word, statistic, aggregation):
    require(len(word) % 2 == 0, word)
    prefix = word[:-1]
    values = [orbit_value(prefix + letter, statistic) for letter in ("E", "N")]
    return (max if aggregation == "upper" else min)(values)


def components(path_list, values):
    legal = set(path_list)
    require(set(values) == legal, "energy domain")
    adjacency = {word: set() for word in path_list}
    for word in path_list:
        for image in local_covers(word):
            if values[word] == values[image]:
                adjacency[word].add(image)
                adjacency[image].add(word)
    unseen = set(path_list)
    result = []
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
        result.append(words)
    result.sort(key=lambda words: (area(words[0]), tuple(words)))
    require({word for words in result for word in words} == legal, "component cover")
    require(sum(map(len, result)) == len(path_list), "component sizes")
    return result


def counterexample():
    # Fixed order-two reference, used only to obtain required string lengths.
    target = collections.Counter({
        (0, 4): 1, (1, 1): 1, (1, 3): 1,
        (2, 2): 1, (3, 1): 1, (4, 0): 1,
    })
    strings = [(0, 5), (1, 1)]
    reconstructed = collections.Counter()
    for minimum, length in strings:
        for i in range(length):
            reconstructed[minimum + length - 1 - i, minimum + i] += 1
    require(reconstructed == target, "fixed order-two reference mismatch")
    target_lengths = sorted(length for _, length in strings)
    path_list = paths(2)
    expected = [["NENE", "NENN", "NNEE", "NNEN"], ["NNNE", "NNNN"]]
    records = {}
    for statistic in ("min", "max"):
        for aggregation in ("upper", "lower"):
            key = statistic + "_" + aggregation
            values = {word: energy(word, statistic, aggregation) for word in path_list}
            for word in path_list:
                require(orbit_value(word, statistic) == orbit_value(formula(word), statistic),
                        (key, word))
                pair = word[:-1] + ("N" if word.endswith("E") else "E")
                require(values[word] == values[pair], (key, word, pair))
            comps = components(path_list, values)
            require(comps == expected, (key, comps))
            records[key] = {
                "energy_range": [min(values.values()), max(values.values())],
                "flat_components": comps,
                "flat_component_lengths": [len(words) for words in comps],
                "flat_component_area_multisets": [[area(word) for word in words] for words in comps],
                "longest_flat_component": max(map(len, comps)),
                "contains_required_length_five_component": any(len(words) == 5 for words in comps),
            }
    require(all(not row["contains_required_length_five_component"] for row in records.values()),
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


def representatives():
    example = promotion_record("NNEE")
    require(example["inversion_NE"] + comajor("NNEE") == 6, example)
    require(example["image_inversion_NE"] + comajor("NENE") == 7, example)
    return {
        "fixed_shape_promotion": [promotion_record(word) for word in ("NNNE", "NENE", "NNEE")],
        "terminal_trichotomy": [terminal_record(prefix) for prefix in ("NNE", "NEN", "NNN")],
        "inversion_plus_comajor_not_promotion_invariant": {
            "word": "NNEE", "image": "NENE", "before": 6, "after": 7,
        },
    }


def expected_analysis(max_n):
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
        "promotion_regression": regression(max_n),
        "order_two_orbit_closure_counterexample": counterexample(),
        "representative_examples": representatives(),
    }


def verify(path):
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(raw) is dict and set(raw) == {
        "metadata", "promotion_regression", "order_two_orbit_closure_counterexample",
        "representative_examples",
    }, "unexpected top-level fields")
    metadata = raw.get("metadata", {})
    require(metadata.get("witness_kind") == "promotion-transport-round33-v1", metadata)
    require(metadata.get("construction_reads_target_coefficients") is False, metadata)
    require(metadata.get("target_file_read") is False, metadata)
    require(metadata.get("solver_used") is False, metadata)
    require(raw == expected_analysis(metadata.get("max_n")),
            "witness differs from independent standard-library reconstruction")
    return {
        "n_records": len(raw["promotion_regression"]),
        "paths_checked": sum(row["paths_covered_by_terminal_pairs"]
                             for row in raw["promotion_regression"]),
        "terminal_pairs_checked": sum(row["odd_prefixes_checked"]
                                      for row in raw["promotion_regression"]),
        "promotions_checked": sum(row["promotions_checked_including_odd_prefixes"]
                                  for row in raw["promotion_regression"]),
        "order_two_direct_orbit_closures_rejected": len(
            raw["order_two_orbit_closure_counterexample"]["candidates"]),
        "target_file_read": False,
        "fixed_order_two_reference_read_only_for_counterexample": True,
        "new_chains_added_to_official_family": 0,
        "natural_area_partner_claimed": False,
        "complete_target_chain_decomposition_claimed": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    if args.sha256:
        actual = hashlib.sha256(args.witness.read_bytes()).hexdigest()
        require(actual == args.sha256, (actual, args.sha256))
    print(json.dumps(verify(args.witness), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
