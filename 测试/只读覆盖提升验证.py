#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/运输/promotion-covers.json.

No project module or target file is imported/read and no file is written.
JDT, word formulas, cover transport, digests, and closed counts are all rebuilt.
Explicit exceptions keep every check active under ``python -O``.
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
    validate(word)
    require(len(word) % 2 == 0, word)
    n = len(word) // 2
    x = y = value = 0
    for step in word:
        if step == "N":
            value += (y if y < n else 2 * n - y) - x
            y += 1
        else:
            x += 1
    return value


def inversion(word):
    validate(word)
    north = value = 0
    for step in word:
        if step == "N":
            north += 1
        else:
            value += north
    return value


def first_return(word):
    validate(word)
    height = 0
    for position, step in enumerate(word, 1):
        height += 1 if step == "N" else -1
        if height == 0:
            require(position % 2 == 0, (word, position))
            return position // 2
    return None


def formula(word):
    k = first_return(word)
    core = list(word[1:])
    if k is None:
        return validate("".join(core) + "N")
    position = 2 * k - 1
    require(position <= len(core) and core[position - 1] == "E", (word, k))
    core[position - 1] = "N"
    return validate("".join(core) + "E")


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
    letters = ["?"] * total
    for value in first:
        letters[value - 1] = "N"
    for value in second:
        letters[value - 1] = "E"
    return validate("".join(letters))


def jdt(word):
    rows = tableau(word)
    total = len(word)
    rows[0][0] = None
    row = column = 0
    down = None
    while True:
        choices = []
        if column + 1 < len(rows[row]):
            choices.append((rows[row][column + 1], row, column + 1))
        if row == 0 and column < len(rows[1]):
            choices.append((rows[1][column], 1, column))
        choices = [choice for choice in choices if choice[0] is not None]
        if not choices:
            break
        _, nr, nc = min(choices)
        if row == 0 and nr == 1:
            require(down is None, word)
            down = column + 1
        rows[row][column] = rows[nr][nc]
        rows[nr][nc] = None
        row, column = nr, nc
    rows[row][column] = total + 1
    return from_tableau([[value - 1 for value in row] for row in rows]), down


def promotion_record(word):
    image, down = jdt(word)
    k = first_return(word)
    require(image == formula(word) and down == k, (word, image, down, k))
    p, q = word.count("N"), word.count("E")
    require((image.count("N"), image.count("E")) == (p, q), word)
    delta = inversion(image) - inversion(word)
    require(delta == (p + 1 - 2 * k if k is not None else -q), (word, image, delta))
    record = {"word": word, "image": image, "first_return_k": k,
              "inversion_delta": delta}
    if len(word) % 2 == 0:
        before, after = area(word), area(image)
        require(after - before == delta, (word, image, before, after, delta))
        record.update({"area": before, "image_area": after})
    return record


def local_covers(word):
    validate(word)
    require(len(word) % 2 == 0, word)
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


def catalan(n):
    require(type(n) is int and n >= 0, n)
    return math.comb(2 * n, n) // (n + 1)


def convolution(order):
    require(type(order) is int and order >= 0, order)
    left = sum(catalan(j) * math.comb(2 * (order - j), order - j)
               for j in range(order + 1))
    right = math.comb(2 * order + 2, order + 1) // 2
    require(left == right, (order, left, right))
    return left, right


def cutting_by_k(n):
    require(type(n) is int and n >= 1, n)
    return {k: catalan(k - 1) * math.comb(2 * n - 2 * k, n - k)
            for k in range(1, n)}


def expected_counts(n):
    central = math.comb(2 * n, n)
    cat = catalan(n - 1)
    cut = central // 2 - cat
    require(sum(cutting_by_k(n).values()) == cut, n)
    convolution(n - 1)
    result = {
        "paths": central,
        "valley_edges": (n - 1) * central // 2,
        "stable_valley_edges": (n - 2) * central // 2 + cat,
        "first_return_cutting_valley_edges": cut,
        "terminal_edges": central // 2,
        "preserved_terminal_edges": cat,
        "cover_edges": n * central // 2,
        "preserved_cover_edges": (n - 2) * central // 2 + 2 * cat,
        "nonpreserved_cover_edges": central - 2 * cat,
    }
    require(result["stable_valley_edges"] + cut == result["valley_edges"], n)
    require(result["preserved_cover_edges"] + result["nonpreserved_cover_edges"]
            == result["cover_edges"], n)
    require(all(value >= 0 for value in result.values()), result)
    return result


def update(digest, record):
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def valley_record(word, cover, promotions):
    validate(word)
    validate(cover)
    require(len(word) == len(cover) and len(word) % 2 == 0, (word, cover))
    differences = [i for i, (a, b) in enumerate(zip(word, cover)) if a != b]
    require(len(differences) == 2 and differences[1] == differences[0] + 1,
            (word, cover))
    start = differences[0]
    require(word[start:start + 2] == "EN" and cover[start:start + 2] == "NE",
            (word, cover))
    require(cover in local_covers(word), (word, cover))
    left, right = promotions[word], promotions[cover]
    k, ell = first_return(word), first_return(cover)
    position = start + 1
    gap = right["image_area"] - left["image_area"]
    require(inversion(right["image"]) - inversion(left["image"]) == gap,
            (word, cover, gap))
    kind = "first_return_cutting_valley" if k is not None and position == 2 * k \
        else "stable_valley"
    image_differences = [i for i, (a, b) in enumerate(zip(left["image"], right["image"]))
                         if a != b]
    if kind == "stable_valley":
        require(ell == k and gap == 1, (word, cover, k, ell, gap))
        require(image_differences == [start - 1, start],
                (word, cover, left["image"], right["image"], image_differences))
        require(left["image"][start - 1:start + 1] == "EN"
                and right["image"][start - 1:start + 1] == "NE",
                (word, cover, left["image"], right["image"]))
        require(right["image"] in local_covers(left["image"]), (word, cover))
        expected_gap = 1
        image_position = position - 1
    else:
        require(ell is None or ell > k, (word, cover, k, ell))
        expected_gap = 1 - 2 * (ell - k) if ell is not None else 2 * k - len(word)
        require(gap == expected_gap and gap < 0, (word, cover, k, ell, gap))
        require(right["image"] not in local_covers(left["image"]),
                (word, cover, left["image"], right["image"], gap))
        image_position = None
    return {
        "word": word, "cover": cover,
        "word_image": left["image"], "cover_image": right["image"],
        "kind": kind, "valley_position": position,
        "image_valley_position": image_position,
        "first_return_k": k, "cover_first_return_k": ell,
        "image_area_gap": gap, "expected_image_area_gap": expected_gap,
    }


def terminal_record(word, cover, promotions):
    validate(word)
    require(word.endswith("E") and cover == word[:-1] + "N", (word, cover))
    require(cover in local_covers(word), (word, cover))
    left, right = promotions[word], promotions[cover]
    prefix = word[:-1]
    k = first_return(prefix)
    height = prefix.count("N") - prefix.count("E")
    require(height >= 1 and height % 2 == 1, prefix)
    r = (height - 1) // 2
    preserved = right["image"] in local_covers(left["image"])
    require(preserved == (k is None and r == 0), (word, cover, k, r, preserved))
    gap = right["image_area"] - left["image_area"]
    require(gap == (1 if preserved else 2), (word, cover, gap, preserved))
    return {
        "word": word, "cover": cover,
        "word_image": left["image"], "cover_image": right["image"],
        "kind": "preserved_terminal" if preserved else "nonpreserved_terminal",
        "prefix_first_return_k": k, "prefix_height_parameter_r": r,
        "image_area_gap": gap,
    }


def regression(max_n):
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    reports = []
    for n in range(1, max_n + 1):
        path_list = paths(n)
        legal = set(path_list)
        promotions = {word: promotion_record(word) for word in path_list}
        require({record["image"] for record in promotions.values()} == legal, n)
        valley_digest = hashlib.sha256()
        terminal_digest = hashlib.sha256()
        promotion_digest = hashlib.sha256()
        by_k = collections.Counter()
        counts = collections.Counter()
        for word in path_list:
            update(promotion_digest, promotions[word])
            for cover in local_covers(word):
                counts["cover_edges"] += 1
                if word.endswith("E") and cover == word[:-1] + "N":
                    record = terminal_record(word, cover, promotions)
                    update(terminal_digest, record)
                    counts["terminal_edges"] += 1
                    if record["kind"] == "preserved_terminal":
                        counts["preserved_terminal_edges"] += 1
                        counts["preserved_cover_edges"] += 1
                    else:
                        counts["nonpreserved_cover_edges"] += 1
                    continue
                record = valley_record(word, cover, promotions)
                update(valley_digest, record)
                counts["valley_edges"] += 1
                if record["kind"] == "stable_valley":
                    counts["stable_valley_edges"] += 1
                    counts["preserved_cover_edges"] += 1
                else:
                    counts["first_return_cutting_valley_edges"] += 1
                    counts["nonpreserved_cover_edges"] += 1
                    by_k[record["first_return_k"]] += 1
        expected = expected_counts(n)
        for key, value in expected.items():
            if key != "paths":
                require(counts[key] == value, (n, key, counts[key], value))
        require({k: by_k[k] for k in range(1, n)} == cutting_by_k(n), n)
        reports.append({
            "n": n,
            "paths_checked": len(path_list),
            "promotions_checked": len(promotions),
            "promotion_is_global_bijection": True,
            "valley_edges_checked": counts["valley_edges"],
            "stable_valley_edges_checked": counts["stable_valley_edges"],
            "first_return_cutting_valley_edges_checked":
                counts["first_return_cutting_valley_edges"],
            "cutting_by_first_return_k": {str(k): by_k[k] for k in range(1, n)},
            "stable_valley_position_shifts_checked": counts["stable_valley_edges"],
            "negative_cutting_area_gaps_checked":
                counts["first_return_cutting_valley_edges"],
            "terminal_edges_checked": counts["terminal_edges"],
            "preserved_terminal_edges_checked": counts["preserved_terminal_edges"],
            "cover_edges_checked": counts["cover_edges"],
            "preserved_cover_edges_checked": counts["preserved_cover_edges"],
            "nonpreserved_cover_edges_checked": counts["nonpreserved_cover_edges"],
            "promotion_rows_sha256": promotion_digest.hexdigest(),
            "valley_rows_sha256": valley_digest.hexdigest(),
            "terminal_rows_sha256": terminal_digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 8:
        require(sum(row["paths_checked"] for row in reports) == 17576, reports)
        require(sum(row["cover_edges_checked"] for row in reports) == 67071, reports)
        require(sum(row["first_return_cutting_valley_edges_checked"]
                    for row in reports) == 8162, reports)
        require(sum(row["preserved_cover_edges_checked"] for row in reports) == 50747,
                reports)
    return reports


def representatives():
    result = {}
    for key, word, cover in (
        ("stable_valley_without_return", "NNEN", "NNNE"),
        ("stable_valley_with_return", "NNENEE", "NNNEEE"),
        ("cutting_valley_with_later_return", "NENE", "NNEE"),
        ("cutting_valley_without_return", "NENN", "NNEN"),
    ):
        words = {word: promotion_record(word), cover: promotion_record(cover)}
        result[key] = valley_record(word, cover, words)
    require(result["stable_valley_without_return"]["image_valley_position"] == 2, result)
    require(result["stable_valley_with_return"]["image_valley_position"] == 2, result)
    require(result["cutting_valley_with_later_return"]["image_area_gap"] == -1, result)
    require(result["cutting_valley_without_return"]["image_area_gap"] == -2, result)
    for key, word, cover in (
        ("preserved_terminal", "NNEE", "NNEN"),
        ("nonpreserved_terminal", "NENE", "NENN"),
    ):
        words = {word: promotion_record(word), cover: promotion_record(cover)}
        result[key] = terminal_record(word, cover, words)
    return result


def expected_analysis(max_n):
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    for order in range(41):
        convolution(order)
    return {
        "metadata": {
            "witness_kind": "promotion-covers-round34-v1",
            "round": 34,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §39",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "convolution_identities_checked_through_order": 40,
            "general_results": [
                "A valley cover is preserved by promotion with its position shifted left by one unless the swap deletes the first zero-height return.",
                "A first-return-cutting valley has strictly negative promoted area gap, with two exact formulas.",
                "The number of cutting valleys is binomial(2n,n)/2-Catalan(n-1).",
                "Promotion preserves (n-2)*binomial(2n,n)/2+2*Catalan(n-1) covers in total.",
            ],
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "cover_regression": regression(max_n),
        "representative_examples": representatives(),
    }


def verify(path):
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(raw) is dict and set(raw) == {
        "metadata", "cover_regression", "representative_examples",
    }, "unexpected top-level fields")
    metadata = raw.get("metadata", {})
    require(metadata.get("witness_kind") == "promotion-covers-round34-v1", metadata)
    require(metadata.get("construction_reads_target_coefficients") is False, metadata)
    require(metadata.get("target_file_read") is False, metadata)
    require(metadata.get("solver_used") is False, metadata)
    require(raw == expected_analysis(metadata.get("max_n")),
            "witness differs from independent standard-library reconstruction")
    return {
        "n_records": len(raw["cover_regression"]),
        "paths_checked": sum(row["paths_checked"] for row in raw["cover_regression"]),
        "cover_edges_checked": sum(row["cover_edges_checked"]
                                   for row in raw["cover_regression"]),
        "stable_valley_edges_checked": sum(row["stable_valley_edges_checked"]
                                           for row in raw["cover_regression"]),
        "first_return_cutting_valley_edges_checked":
            sum(row["first_return_cutting_valley_edges_checked"]
                for row in raw["cover_regression"]),
        "preserved_cover_edges_checked": sum(row["preserved_cover_edges_checked"]
                                             for row in raw["cover_regression"]),
        "target_file_read": False,
        "solver_used": False,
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
