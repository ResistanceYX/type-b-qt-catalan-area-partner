#!/usr/bin/env python3
"""Promotion transport of valley and terminal covers, with exact counts.

Round 34 proves the general statements in 成果.md §39.  This module uses only
ballot words, jeu de taquin, area, and closed combinatorial formulas.  It reads
no target coefficients, invokes no solver, and adds no official chain.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
from typing import Sequence


class VerificationError(ValueError):
    """A cover, promotion identity, or saved witness failed verification."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def validate_word(word: str) -> str:
    require(type(word) is str and bool(word) and set(word) <= {"N", "E"}, word)
    height = 0
    for step in word:
        height += 1 if step == "N" else -1
        require(height >= 0, word)
    return word


def paths(n: int) -> list[str]:
    require(type(n) is int and n >= 1, n)
    result = []

    def visit(word: str, height: int) -> None:
        if len(word) == 2 * n:
            result.append(word)
            return
        visit(word + "N", height + 1)
        if height:
            visit(word + "E", height - 1)

    visit("", 0)
    require(len(result) == math.comb(2 * n, n), n)
    return result


def area(word: str) -> int:
    validate_word(word)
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


def inversion_ne(word: str) -> int:
    validate_word(word)
    north = value = 0
    for step in word:
        if step == "N":
            north += 1
        else:
            value += north
    return value


def first_return(word: str) -> int | None:
    validate_word(word)
    height = 0
    for position, step in enumerate(word, 1):
        height += 1 if step == "N" else -1
        if height == 0:
            require(position % 2 == 0, (word, position))
            return position // 2
    return None


def formula_promotion(word: str) -> str:
    k = first_return(word)
    core = list(word[1:])
    if k is None:
        return validate_word("".join(core) + "N")
    position = 2 * k - 1
    require(position <= len(core) and core[position - 1] == "E", (word, k))
    core[position - 1] = "N"
    return validate_word("".join(core) + "E")


def tableau_from_word(word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    validate_word(word)
    return (tuple(i for i, step in enumerate(word, 1) if step == "N"),
            tuple(i for i, step in enumerate(word, 1) if step == "E"))


def word_from_tableau(rows: Sequence[Sequence[int]]) -> str:
    require(isinstance(rows, (tuple, list)) and len(rows) == 2, rows)
    first, second = tuple(rows[0]), tuple(rows[1])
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
    return validate_word("".join(letters))


def jdt_promotion(word: str) -> tuple[str, int | None]:
    rows = [list(row) for row in tableau_from_word(word)]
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
        _, next_row, next_column = min(choices)
        if row == 0 and next_row == 1:
            require(down is None, (word, down))
            down = column + 1
        rows[row][column] = rows[next_row][next_column]
        rows[next_row][next_column] = None
        row, column = next_row, next_column
    rows[row][column] = total + 1
    return word_from_tableau([[value - 1 for value in row] for row in rows]), down


def promotion_record(word: str) -> dict:
    image, down = jdt_promotion(word)
    k = first_return(word)
    require(image == formula_promotion(word) and down == k, (word, image, down, k))
    p, q = word.count("N"), word.count("E")
    require((image.count("N"), image.count("E")) == (p, q), word)
    delta = inversion_ne(image) - inversion_ne(word)
    require(delta == (p + 1 - 2 * k if k is not None else -q), (word, image, delta))
    record = {"word": word, "image": image, "first_return_k": k,
              "inversion_delta": delta}
    if len(word) % 2 == 0:
        before, after = area(word), area(image)
        require(after - before == delta, (word, image, before, after, delta))
        record.update({"area": before, "image_area": after})
    return record


def local_covers(word: str) -> list[str]:
    validate_word(word)
    require(len(word) % 2 == 0, word)
    result = []
    for i in range(1, len(word)):
        if word[i - 1:i + 1] == "EN":
            image = word[:i - 1] + "NE" + word[i + 1:]
            validate_word(image)
            require(area(image) == area(word) + 1, (word, image))
            result.append(image)
    if word.endswith("E"):
        image = word[:-1] + "N"
        validate_word(image)
        require(area(image) == area(word) + 1, (word, image))
        result.append(image)
    return result


def catalan(n: int) -> int:
    require(type(n) is int and n >= 0, n)
    return math.comb(2 * n, n) // (n + 1)


def convolution_identity(order: int) -> tuple[int, int]:
    require(type(order) is int and order >= 0, order)
    left = sum(catalan(j) * math.comb(2 * (order - j), order - j)
               for j in range(order + 1))
    right = math.comb(2 * order + 2, order + 1) // 2
    require(left == right, (order, left, right))
    return left, right


def expected_cutting_by_k(n: int) -> dict[int, int]:
    require(type(n) is int and n >= 1, n)
    return {k: catalan(k - 1) * math.comb(2 * n - 2 * k, n - k)
            for k in range(1, n)}


def expected_counts(n: int) -> dict[str, int]:
    require(type(n) is int and n >= 1, n)
    central = math.comb(2 * n, n)
    cat = catalan(n - 1)
    cutting = central // 2 - cat
    require(sum(expected_cutting_by_k(n).values()) == cutting, n)
    convolution_identity(n - 1)
    result = {
        "paths": central,
        "valley_edges": (n - 1) * central // 2,
        "stable_valley_edges": (n - 2) * central // 2 + cat,
        "first_return_cutting_valley_edges": cutting,
        "terminal_edges": central // 2,
        "preserved_terminal_edges": cat,
        "cover_edges": n * central // 2,
        "preserved_cover_edges": (n - 2) * central // 2 + 2 * cat,
        "nonpreserved_cover_edges": central - 2 * cat,
    }
    require(result["stable_valley_edges"] + cutting == result["valley_edges"], n)
    require(result["preserved_cover_edges"] + result["nonpreserved_cover_edges"]
            == result["cover_edges"], n)
    require(all(value >= 0 for value in result.values()), result)
    return result


def digest_update(digest: "hashlib._Hash", record: dict) -> None:
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def valley_record(word: str, cover: str, promotions: dict[str, dict] | None = None) -> dict:
    validate_word(word)
    validate_word(cover)
    require(len(word) == len(cover) and len(word) % 2 == 0, (word, cover))
    differences = [i for i, (a, b) in enumerate(zip(word, cover)) if a != b]
    require(len(differences) == 2 and differences[1] == differences[0] + 1,
            (word, cover))
    start = differences[0]
    require(word[start:start + 2] == "EN" and cover[start:start + 2] == "NE",
            (word, cover))
    require(cover in local_covers(word), (word, cover))
    promotions = promotions or {}
    left = promotions.get(word) or promotion_record(word)
    right = promotions.get(cover) or promotion_record(cover)
    k, ell = first_return(word), first_return(cover)
    position = start + 1
    gap = right["image_area"] - left["image_area"]
    inversion_gap = inversion_ne(right["image"]) - inversion_ne(left["image"])
    require(inversion_gap == gap, (word, cover, inversion_gap, gap))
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
        require(cover in local_covers(word) and right["image"] in local_covers(left["image"]),
                (word, cover))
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
        "word": word,
        "cover": cover,
        "word_image": left["image"],
        "cover_image": right["image"],
        "kind": kind,
        "valley_position": position,
        "image_valley_position": image_position,
        "first_return_k": k,
        "cover_first_return_k": ell,
        "image_area_gap": gap,
        "expected_image_area_gap": expected_gap,
    }


def terminal_record(word: str, cover: str, promotions: dict[str, dict] | None = None) -> dict:
    validate_word(word)
    require(word.endswith("E") and cover == word[:-1] + "N", (word, cover))
    require(cover in local_covers(word), (word, cover))
    promotions = promotions or {}
    left = promotions.get(word) or promotion_record(word)
    right = promotions.get(cover) or promotion_record(cover)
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
        "word": word,
        "cover": cover,
        "word_image": left["image"],
        "cover_image": right["image"],
        "kind": "preserved_terminal" if preserved else "nonpreserved_terminal",
        "prefix_first_return_k": k,
        "prefix_height_parameter_r": r,
        "image_area_gap": gap,
    }


def verify_cover_transport(max_n: int = 8) -> list[dict]:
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
        cutting_by_k = collections.Counter()
        counts = collections.Counter()
        for word in path_list:
            digest_update(promotion_digest, promotions[word])
            for cover in local_covers(word):
                counts["cover_edges"] += 1
                if word.endswith("E") and cover == word[:-1] + "N":
                    record = terminal_record(word, cover, promotions)
                    digest_update(terminal_digest, record)
                    counts["terminal_edges"] += 1
                    if record["kind"] == "preserved_terminal":
                        counts["preserved_terminal_edges"] += 1
                        counts["preserved_cover_edges"] += 1
                    else:
                        counts["nonpreserved_cover_edges"] += 1
                    continue
                record = valley_record(word, cover, promotions)
                digest_update(valley_digest, record)
                counts["valley_edges"] += 1
                if record["kind"] == "stable_valley":
                    counts["stable_valley_edges"] += 1
                    counts["preserved_cover_edges"] += 1
                else:
                    counts["first_return_cutting_valley_edges"] += 1
                    counts["nonpreserved_cover_edges"] += 1
                    cutting_by_k[record["first_return_k"]] += 1
        expected = expected_counts(n)
        for key, value in expected.items():
            if key != "paths":
                require(counts[key] == value, (n, key, counts[key], value))
        require(counts["paths"] == 0, counts)
        require({k: cutting_by_k[k] for k in range(1, n)} == expected_cutting_by_k(n), n)
        reports.append({
            "n": n,
            "paths_checked": len(path_list),
            "promotions_checked": len(promotions),
            "promotion_is_global_bijection": True,
            "valley_edges_checked": counts["valley_edges"],
            "stable_valley_edges_checked": counts["stable_valley_edges"],
            "first_return_cutting_valley_edges_checked":
                counts["first_return_cutting_valley_edges"],
            "cutting_by_first_return_k": {str(k): cutting_by_k[k] for k in range(1, n)},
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


def representative_examples() -> dict:
    examples = {}
    for key, word, cover in (
        ("stable_valley_without_return", "NNEN", "NNNE"),
        ("stable_valley_with_return", "NNENEE", "NNNEEE"),
        ("cutting_valley_with_later_return", "NENE", "NNEE"),
        ("cutting_valley_without_return", "NENN", "NNEN"),
    ):
        record = valley_record(word, cover)
        examples[key] = record
    require(examples["stable_valley_without_return"]["image_valley_position"] == 2,
            examples)
    require(examples["stable_valley_with_return"]["image_valley_position"] == 2,
            examples)
    require(examples["cutting_valley_with_later_return"]["image_area_gap"] == -1,
            examples)
    require(examples["cutting_valley_without_return"]["image_area_gap"] == -2,
            examples)
    examples["preserved_terminal"] = terminal_record("NNEE", "NNEN")
    examples["nonpreserved_terminal"] = terminal_record("NENE", "NENN")
    return examples


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    for order in range(41):
        convolution_identity(order)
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
        "cover_regression": verify_cover_transport(max_n),
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "cover_regression", "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "promotion-covers-round34-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    return {
        "n_records": len(saved["cover_regression"]),
        "paths_checked": sum(row["paths_checked"] for row in saved["cover_regression"]),
        "cover_edges_checked": sum(row["cover_edges_checked"]
                                   for row in saved["cover_regression"]),
        "stable_valley_edges_checked": sum(row["stable_valley_edges_checked"]
                                           for row in saved["cover_regression"]),
        "first_return_cutting_valley_edges_checked":
            sum(row["first_return_cutting_valley_edges_checked"]
                for row in saved["cover_regression"]),
        "preserved_cover_edges_checked": sum(row["preserved_cover_edges_checked"]
                                             for row in saved["cover_regression"]),
        "target_file_read": False,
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
