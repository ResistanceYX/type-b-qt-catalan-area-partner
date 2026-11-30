#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/运输/unit-cover-conflicts.json.

No project module or target file is imported/read and no file is written.
Ballot words, JDT promotion, unit block families, preserved covers, high-NE
stable preimages, all target collisions, and every digest are rebuilt directly.
Explicit exceptions keep all checks active under ``python3 -O``.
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
    result=[]
    for i in range(1,len(word)):
        if word[i-1:i+1]=='EN':
            image=word[:i-1]+'NE'+word[i+1:]
            validate(image)
            require(area(image)==area(word)+1,(word,image))
            result.append(image)
    if word.endswith('E'):
        image=word[:-1]+'N'
        validate(image)
        require(area(image)==area(word)+1,(word,image))
        result.append(image)
    return result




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
    left = promotions.get(word) or promotion_record(word)
    right = promotions.get(cover) or promotion_record(cover)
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
        "word": word, "cover": cover,
        "word_image": left["image"], "cover_image": right["image"],
        "kind": "preserved_terminal" if preserved else "nonpreserved_terminal",
        "prefix_first_return_k": k, "prefix_height_parameter_r": r,
        "image_area_gap": gap,
    }



def block_height(word: str) -> int:
    if word:
        validate(word)
    return word.count("N") - word.count("E")


def nonnegative_words(semilength: int) -> list[str]:
    require(type(semilength) is int and semilength >= 0, semilength)
    return [""] if semilength == 0 else paths(semilength)


def dyck_words(semilength: int) -> list[str]:
    return [word for word in nonnegative_words(semilength)
            if block_height(word) == 0]


def primitive_dyck_words(semilength: int) -> list[str]:
    require(type(semilength) is int and semilength >= 1, semilength)
    return ["N" + interior + "E" for interior in dyck_words(semilength - 1)]


def is_dyck_word(word: str) -> bool:
    if len(word) % 2:
        return False
    if word:
        validate(word)
    return block_height(word) == 0


def is_primitive_dyck_word(word: str, semilength: int) -> bool:
    return (len(word) == 2 * semilength and word.startswith("N")
            and word.endswith("E") and is_dyck_word(word[1:-1]))


def catalan(order: int) -> int:
    require(type(order) is int and order >= 0, order)
    return math.comb(2 * order, order) // (order + 1)


def central(order: int) -> int:
    require(type(order) is int and order >= 0, order)
    return math.comb(2 * order, order)


def positive_unit_pair_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return sum(catalan(k - 1) ** 2 * central(n - 2 * k)
               for k in range(1, n // 2 + 1))


def negative_unit_pair_count(n: int) -> int:
    require(type(n) is int and n >= 1, n)
    return sum(catalan(t) * catalan(t - 1) * catalan(n - 2 * t - 1)
               for t in range(1, (n - 1) // 2 + 1))


def diagonal_unit_pair_count(n: int) -> int:
    """G_n: positive unit pairs with equal primitive blocks A=R."""
    require(type(n) is int and n >= 1, n)
    return sum(catalan(k - 1) * central(n - 2 * k)
               for k in range(1, n // 2 + 1))


def good_cover_edge_count(n: int) -> int:
    return 2 * diagonal_unit_pair_count(n)


def conflict_target_count(n: int) -> int:
    """Number of good targets already having a preserved predecessor."""
    require(type(n) is int and n >= 1, n)
    return max(0, good_cover_edge_count(n) - 1)


def digest_update(digest: "hashlib._Hash", record: dict) -> None:
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def promotion(word: str, promotions: dict[str, dict]) -> dict:
    record = promotions.get(word)
    return record if record is not None else promotion_record(word)


def oriented_cover(source: str, target: str, delta: int) -> bool:
    """Whether the two promoted words form a cover in either area direction."""
    if delta == 1:
        return target in local_covers(source)
    require(delta == -1, delta)
    return source in local_covers(target)


def unit_pair_record(
    kind: str,
    k: int,
    t: int,
    a: str,
    r_block: str,
    tail: str,
    promotions: dict[str, dict] | None = None,
) -> dict:
    """Build one finite-to-no-return unit pair directly from A,R,S."""
    promotions = promotions or {}
    require(kind in {"positive", "negative"}, kind)
    require(is_primitive_dyck_word(a, k) and is_primitive_dyck_word(r_block, t),
            (kind, k, t, a, r_block))
    require(len(tail) % 2 == 0, tail)
    if tail:
        validate(tail)
    u = len(tail) // 2
    height = block_height(tail)
    require(height >= 0 and height % 2 == 0, tail)
    r = height // 2
    if kind == "positive":
        require(k == t, (kind, k, t))
    else:
        require(k == t + 1 and r == 0, (kind, k, t, r))
        require(is_dyck_word(tail), tail)

    word = r_block + tail + a
    image = a[:-1] + "N" + tail + r_block
    cover = word[:-1] + "N"
    image_cover = image[:-1] + "N"
    n = len(word) // 2
    require(len(word) == len(image) == 2 * n and k + t + u == n,
            (kind, k, t, u, n))
    for item in (word, image, cover, image_cover):
        validate(item)
    require(first_return(word) == t, (word, t))
    require(first_return(image) is None, image)

    word_p = promotion(word, promotions)
    image_p = promotion(image, promotions)
    cover_p = promotion(cover, promotions)
    image_cover_p = promotion(image_cover, promotions)
    x, y = a[1:-1], r_block[1:-1]
    require(word_p["image"] == y + "N" + tail + a + "E", (word, word_p))
    require(image_p["image"] == x + "N" + tail + r_block + "N", (image, image_p))
    require(cover_p["image"] == y + "N" + tail + a[:-1] + "NE", (cover, cover_p))
    require(image_cover_p["image"] == x + "N" + tail + r_block[:-1] + "NN",
            (image_cover, image_cover_p))

    expected_delta = 1 if kind == "positive" else -1
    ordinary_delta = area(image) - area(word)
    expected_ordinary = 2 * (t * (r + 1) - k * r) + 2 * u + 1
    require(ordinary_delta == expected_ordinary, (word, ordinary_delta, expected_ordinary))
    for left, right in ((word_p, image_p), (cover_p, image_cover_p)):
        require(right["image_area"] - left["image_area"] == expected_delta,
                (kind, word, left, right))

    lower_cover = oriented_cover(word_p["image"], image_p["image"], expected_delta)
    upper_cover = oriented_cover(cover_p["image"], image_cover_p["image"], expected_delta)
    good = kind == "positive" and a == r_block
    require(lower_cover == upper_cover == good,
            (kind, a, r_block, tail, lower_cover, upper_cover, good))
    if kind == "negative":
        require(word_p["image"].count("N") + 1 == image_p["image"].count("N"),
                (word_p, image_p))
    return {
        "kind": kind,
        "n": n,
        "k": k,
        "t": t,
        "u": u,
        "r": r,
        "primitive_dyck_a": a,
        "primitive_dyck_r": r_block,
        "tail_s": tail,
        "finite_terminal_word": word,
        "no_return_terminal_word": image,
        "finite_terminal_cover": cover,
        "no_return_terminal_cover": image_cover,
        "finite_promoted": word_p["image"],
        "no_return_promoted": image_p["image"],
        "finite_cover_promoted": cover_p["image"],
        "no_return_cover_promoted": image_cover_p["image"],
        "promoted_area_delta": expected_delta,
        "ordinary_area_delta": ordinary_delta,
        "lower_is_cover": lower_cover,
        "upper_is_cover": upper_cover,
        "good_pair": good,
    }


def iter_unit_pair_records(n: int, promotions: dict[str, dict] | None = None):
    require(type(n) is int and n >= 1, n)
    for k in range(1, n // 2 + 1):
        tails = nonnegative_words(n - 2 * k)
        primitives = primitive_dyck_words(k)
        for a in primitives:
            for r_block in primitives:
                for tail in tails:
                    yield unit_pair_record("positive", k, k, a, r_block, tail, promotions)
    for t in range(1, (n - 1) // 2 + 1):
        tails = dyck_words(n - 2 * t - 1)
        for a in primitive_dyck_words(t + 1):
            for r_block in primitive_dyck_words(t):
                for tail in tails:
                    yield unit_pair_record("negative", t + 1, t, a, r_block, tail, promotions)


def high_ne_stable_preimage(word: str, promotions: dict[str, dict] | None = None) -> dict | None:
    """Construct a stable-valley preimage from an NE peak of height >2."""
    promotions = promotions or {}
    validate(word)
    require(first_return(word) is None, word)
    heights = [0]
    for step in word:
        heights.append(heights[-1] + (1 if step == "N" else -1))
    for position in range(len(word) - 1):
        if word[position:position + 2] != "NE":
            continue
        peak = heights[position] + 1
        if peak <= 2:
            continue
        predecessor = word[:position] + "EN" + word[position + 2:]
        validate(predecessor)
        require(first_return(predecessor) is None, (word, predecessor, peak))
        require(word in local_covers(predecessor), (predecessor, word))
        record = valley_record(predecessor, word, promotions)
        require(record["kind"] == "stable_valley", record)
        return {
            "original_predecessor": predecessor,
            "original_target": word,
            "valley_position": position + 1,
            "peak_height": peak,
            "promoted_predecessor": record["word_image"],
            "promoted_target": record["cover_image"],
        }
    return None


def preserved_cover_graph(
    path_list: list[str], promotions: dict[str, dict]
) -> tuple[dict[str, list[str]], set[tuple[str, str]]]:
    targets: dict[str, list[str]] = collections.defaultdict(list)
    edges = set()
    for word in path_list:
        for cover in local_covers(word):
            if word.endswith("E") and cover == word[:-1] + "N":
                record = terminal_record(word, cover, promotions)
                preserved = record["kind"] == "preserved_terminal"
            else:
                record = valley_record(word, cover, promotions)
                preserved = record["kind"] == "stable_valley"
            if not preserved:
                continue
            edge = (record["word_image"], record["cover_image"])
            require(edge not in edges, edge)
            edges.add(edge)
            targets[edge[1]].append(edge[0])
    return {target: sorted(sources) for target, sources in targets.items()}, edges


def canonical_maximum_record(n: int) -> dict:
    """The unique good pair having an unconflicted all-N upper target."""
    require(type(n) is int and n >= 2, n)
    record = unit_pair_record("positive", 1, 1, "NE", "NE", "N" * (2 * n - 4))
    require(record["good_pair"], record)
    require(record["no_return_terminal_cover"] == "N" * (2 * n), record)
    require(high_ne_stable_preimage(record["no_return_terminal_word"]) is not None,
            record)
    require(high_ne_stable_preimage(record["no_return_terminal_cover"]) is None, record)
    return record


def verify_unit_conflicts(max_n: int = 8) -> list[dict]:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    reports = []
    for n in range(1, max_n + 1):
        path_list = paths(n)
        legal = set(path_list)
        promotions = {word: promotion_record(word) for word in path_list}
        require({record["image"] for record in promotions.values()} == legal, n)
        preserved_targets, preserved_edges = preserved_cover_graph(path_list, promotions)
        unit_digest = hashlib.sha256()
        good_digest = hashlib.sha256()
        conflict_digest = hashlib.sha256()
        finite_words, no_return_words = set(), set()
        good_targets: dict[str, dict] = {}
        good_edges = set()
        positive = negative = good_pairs = 0

        for record in iter_unit_pair_records(n, promotions):
            word = record["finite_terminal_word"]
            image = record["no_return_terminal_word"]
            require(word not in finite_words and image not in no_return_words,
                    (word, image))
            finite_words.add(word)
            no_return_words.add(image)
            digest_update(unit_digest, record)
            if record["kind"] == "positive":
                positive += 1
            else:
                negative += 1
            if not record["good_pair"]:
                continue
            good_pairs += 1
            for part, original_target, source_key, target_key in (
                ("lower", image, "finite_promoted", "no_return_promoted"),
                ("upper", record["no_return_terminal_cover"],
                 "finite_cover_promoted", "no_return_cover_promoted"),
            ):
                source, target = record[source_key], record[target_key]
                require(target == source[:-1] + "N", (source, target))
                require(target in local_covers(source), (source, target))
                preimage = high_ne_stable_preimage(original_target, promotions)
                is_maximum = original_target == "N" * (2 * n)
                require((preimage is None) == is_maximum,
                        (n, part, original_target, preimage))
                if preimage is not None:
                    require(preimage["promoted_target"] == target, preimage)
                    require(preimage["promoted_predecessor"] in preserved_targets.get(target, []),
                            preimage)
                    require(preimage["promoted_predecessor"] != source, preimage)
                else:
                    require(part == "upper" and n >= 2, (n, part, original_target))
                good_record = {
                    "part": part,
                    "finite_terminal_word": word,
                    "no_return_terminal_word": image,
                    "primitive_dyck_a": record["primitive_dyck_a"],
                    "tail_s": record["tail_s"],
                    "original_target": original_target,
                    "good_source": source,
                    "good_target": target,
                    "stable_valley_preimage": preimage,
                    "is_all_N_target": is_maximum,
                }
                digest_update(good_digest, good_record)
                require(target not in good_targets, (target, good_targets.get(target)))
                good_targets[target] = good_record
                edge = (source, target)
                require(edge not in good_edges and edge not in preserved_edges, edge)
                good_edges.add(edge)

        expected_good = diagonal_unit_pair_count(n)
        require(positive == positive_unit_pair_count(n), n)
        require(negative == negative_unit_pair_count(n), n)
        require(good_pairs == expected_good, n)
        require(len(finite_words) == len(no_return_words) == positive + negative, n)
        require(not (finite_words & no_return_words), n)
        require(len(good_targets) == len(good_edges) == good_cover_edge_count(n), n)

        maximum = "N" * (2 * n)
        if n >= 2:
            require(maximum in good_targets and maximum not in preserved_targets, n)
            expected_conflicts = set(good_targets) - {maximum}
        else:
            require(not good_targets, n)
            expected_conflicts = set()
        conflict_targets = set(good_targets) & set(preserved_targets)
        require(conflict_targets == expected_conflicts,
                (n, conflict_targets ^ expected_conflicts))
        for target in sorted(conflict_targets):
            good_record = good_targets[target]
            sources = preserved_targets[target]
            require(sources and good_record["good_source"] not in sources, target)
            preimage = good_record["stable_valley_preimage"]
            require(preimage is not None
                    and preimage["promoted_predecessor"] in sources, good_record)
            digest_update(conflict_digest, {
                "target": target,
                "good_source": good_record["good_source"],
                "good_part": good_record["part"],
                "preserved_sources": sources,
                "explicit_stable_valley_source": preimage["promoted_predecessor"],
            })

        reports.append({
            "n": n,
            "paths_checked": len(path_list),
            "unit_pairs_checked": positive + negative,
            "positive_unit_pairs": positive,
            "negative_unit_pairs": negative,
            "diagonal_positive_unit_pairs": good_pairs,
            "off_diagonal_positive_unit_pairs": positive - good_pairs,
            "unit_pairs_without_cover": positive + negative - good_pairs,
            "lower_and_upper_cover_classifications_checked": 2 * (positive + negative),
            "good_lower_covers": good_pairs,
            "good_upper_covers": good_pairs,
            "good_cover_edges": len(good_edges),
            "distinct_good_targets": len(good_targets),
            "internal_good_target_collisions": 0,
            "preserved_cover_edges": len(preserved_edges),
            "conflicted_good_targets": len(conflict_targets),
            "unconflicted_good_targets": len(good_targets) - len(conflict_targets),
            "all_N_target_is_unique_unconflicted_target": n >= 2,
            "good_and_preserved_edge_duplicate_count": 0,
            "augmented_cover_edges_checked": len(preserved_edges) + len(good_edges),
            "unit_rows_sha256": unit_digest.hexdigest(),
            "good_cover_rows_sha256": good_digest.hexdigest(),
            "conflict_rows_sha256": conflict_digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 8:
        require(sum(row["paths_checked"] for row in reports) == 17576, reports)
        require(sum(row["unit_pairs_checked"] for row in reports) == 1538, reports)
        require(sum(row["diagonal_positive_unit_pairs"] for row in reports) == 1397, reports)
        require(sum(row["good_cover_edges"] for row in reports) == 2794, reports)
        require(sum(row["conflicted_good_targets"] for row in reports) == 2787, reports)
        require(sum(row["unit_pairs_without_cover"] for row in reports) == 141, reports)
        require(sum(row["preserved_cover_edges"] for row in reports) == 50747, reports)
    return reports


def representative_examples() -> dict:
    minimum = canonical_maximum_record(2)
    path_list = paths(2)
    promotions = {word: promotion_record(word) for word in path_list}
    preserved_targets, _ = preserved_cover_graph(path_list, promotions)
    lower_preimage = high_ne_stable_preimage(minimum["no_return_terminal_word"], promotions)
    require(lower_preimage is not None, minimum)
    require(minimum["no_return_promoted"] == "NNEN", minimum)
    require(preserved_targets["NNEN"] == ["NENN"], preserved_targets)

    positive = unit_pair_record("positive", 3, 3, "NNENEE", "NNNEEE", "")
    require(positive["promoted_area_delta"] == 1 and not positive["good_pair"], positive)
    require(not positive["lower_is_cover"] and not positive["upper_is_cover"], positive)
    negative = unit_pair_record("negative", 2, 1, "NNEE", "NE", "")
    require(negative["finite_terminal_word"] == "NENNEE"
            and negative["no_return_terminal_word"] == "NNENNE", negative)
    require(negative["promoted_area_delta"] == -1 and not negative["good_pair"], negative)
    return {
        "minimum_order_two_conflict": {
            "finite_terminal_word": minimum["finite_terminal_word"],
            "no_return_terminal_word": minimum["no_return_terminal_word"],
            "good_lower_source": minimum["finite_promoted"],
            "conflicted_target": minimum["no_return_promoted"],
            "preserved_lower_sources": preserved_targets["NNEN"],
            "explicit_stable_valley_preimage": lower_preimage,
            "good_upper_source": minimum["finite_cover_promoted"],
            "unconflicted_all_N_target": minimum["no_return_cover_promoted"],
            "preserved_upper_sources": preserved_targets.get("NNNN", []),
        },
        "minimum_positive_noncover": positive,
        "minimum_negative_noncover": negative,
    }


def verify_closed_formulas(max_order: int = 80) -> None:
    require(type(max_order) is int and 1 <= max_order <= 80, max_order)
    for n in range(1, max_order + 1):
        positive = positive_unit_pair_count(n)
        negative = negative_unit_pair_count(n)
        good = diagonal_unit_pair_count(n)
        require(0 <= good <= positive, n)
        require(good_cover_edge_count(n) == 2 * good, n)
        require(conflict_target_count(n) == max(0, 2 * good - 1), n)
        if n >= 2:
            require(good >= 1 and conflict_target_count(n) >= 1, n)
            canonical_maximum_record(n) if n <= 12 else None
        require(positive + negative - good >= 0, n)


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    verify_closed_formulas(80)
    return {
        "metadata": {
            "witness_kind": "unit-cover-conflicts-round39-v1",
            "round": 39,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §44",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependencies": ["promotion_covers.py"],
            "closed_formulas_checked_through_order": 80,
            "general_results": [
                "A unit conjugated pair gives promoted covers exactly in the positive diagonal class A=R.",
                "The lower and upper endpoint pairs have the same cover status.",
                "The number G_n of good pairs is sum C_{k-1} binomial(2n-4k,n-2k).",
                "The 2G_n good covers have distinct targets and no internal target merging.",
                "Exactly 2G_n-1 good targets already have a preserved promoted-cover predecessor.",
                "The all-N word is the unique unconflicted good target for every n>=2.",
            ],
            "good_pairs_are_not_saturated_chains": True,
            "direct_union_is_predecessor_unique": False,
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "unit_conflict_regression": verify_unit_conflicts(max_n),
        "representative_examples": representative_examples(),
    }




def verify(path):
    raw=json.loads(Path(path).read_text(encoding='utf-8'))
    require(type(raw) is dict and set(raw)=={'metadata',
        'unit_conflict_regression','representative_examples'},
        'unexpected top-level fields')
    metadata=raw.get('metadata',{})
    require(metadata.get('witness_kind')=='unit-cover-conflicts-round39-v1',metadata)
    require(metadata.get('construction_reads_target_coefficients') is False,metadata)
    require(metadata.get('target_file_read') is False,metadata)
    require(metadata.get('solver_used') is False,metadata)
    require(raw==build_analysis(metadata.get('max_n')),
        'witness differs from independent standard-library reconstruction')
    rows=raw['unit_conflict_regression']
    return {'n_records':len(rows),
        'paths_checked':sum(r['paths_checked'] for r in rows),
        'unit_pairs_checked':sum(r['unit_pairs_checked'] for r in rows),
        'good_cover_edges':sum(r['good_cover_edges'] for r in rows),
        'conflicted_good_targets':sum(r['conflicted_good_targets'] for r in rows),
        'target_file_read':False,'direct_union_is_predecessor_unique':False,
        'new_chains_added_to_official_family':0,
        'natural_area_partner_claimed':False,'complete_decomposition_claimed':False}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness',type=Path)
    parser.add_argument('--sha256')
    args=parser.parse_args()
    if args.sha256:
        actual=hashlib.sha256(args.witness.read_bytes()).hexdigest()
        require(actual==args.sha256,(actual,args.sha256))
    print(json.dumps(verify(args.witness),ensure_ascii=False,indent=2))


if __name__=='__main__':
    main()
