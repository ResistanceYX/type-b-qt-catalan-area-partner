#!/usr/bin/env python3
"""Independent standard-library verifier for 见证/运输/augmented-cover-obstruction.json.

No project module or target file is imported/read and no file is written.  The
verifier rebuilds ballot words, area, JDT promotion, cover transport, diagonal
good edges, both explicit families, all finite summaries, and every digest.
Explicit exceptions keep checks active under ``python3 -O``.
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


def digest_update(digest, record):
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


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


def formula_promotion(word):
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


def word_from_tableau(rows):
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


def jdt_promotion(word):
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
        _, next_row, next_column = min(choices)
        if row == 0 and next_row == 1:
            require(down is None, word)
            down = column + 1
        rows[row][column] = rows[next_row][next_column]
        rows[next_row][next_column] = None
        row, column = next_row, next_column
    rows[row][column] = total + 1
    return word_from_tableau([[value - 1 for value in row] for row in rows]), down


def promotion_record(word):
    image, down = jdt_promotion(word)
    k = first_return(word)
    require(image == formula_promotion(word) and down == k, (word, image, down, k))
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


def promotion(word, promotions):
    return promotions.get(word) or promotion_record(word)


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


def local_predecessors(word):
    validate(word)
    require(len(word) % 2 == 0, word)
    result = []
    for position in range(len(word) - 1):
        if word[position:position + 2] == "NE":
            predecessor = word[:position] + "EN" + word[position + 2:]
            validate(predecessor)
            require(word in local_covers(predecessor), (predecessor, word))
            result.append(predecessor)
    if word.endswith("N"):
        predecessor = word[:-1] + "E"
        validate(predecessor)
        require(word in local_covers(predecessor), (predecessor, word))
        result.append(predecessor)
    return result


def cover_record(word, cover, promotions):
    validate(word)
    validate(cover)
    require(cover in local_covers(word), (word, cover))
    left, right = promotion(word, promotions), promotion(cover, promotions)
    if word.endswith("E") and cover == word[:-1] + "N":
        prefix = word[:-1]
        k = first_return(prefix)
        height = prefix.count("N") - prefix.count("E")
        require(height >= 1 and height % 2 == 1, prefix)
        r = (height - 1) // 2
        preserved = right["image"] in local_covers(left["image"])
        require(preserved == (k is None and r == 0), (word, cover, k, r, preserved))
        gap = right["image_area"] - left["image_area"]
        require(gap == (1 if preserved else 2), (word, cover, gap, preserved))
        return {"kind": "preserved_terminal" if preserved else "nonpreserved_terminal",
                "word_image": left["image"], "cover_image": right["image"]}
    differences = [i for i, (a, b) in enumerate(zip(word, cover)) if a != b]
    require(len(differences) == 2 and differences[1] == differences[0] + 1,
            (word, cover))
    start = differences[0]
    require(word[start:start + 2] == "EN" and cover[start:start + 2] == "NE",
            (word, cover))
    k, ell = first_return(word), first_return(cover)
    position = start + 1
    gap = right["image_area"] - left["image_area"]
    require(inversion(right["image"]) - inversion(left["image"]) == gap,
            (word, cover, gap))
    stable = not (k is not None and position == 2 * k)
    if stable:
        require(ell == k and gap == 1, (word, cover, k, ell, gap))
        require(right["image"] in local_covers(left["image"]), (word, cover))
        image_differences = [i for i, (a, b) in enumerate(zip(left["image"], right["image"]))
                             if a != b]
        require(image_differences == [start - 1, start], (word, cover, image_differences))
        kind = "stable_valley"
    else:
        require(ell is None or ell > k, (word, cover, k, ell))
        expected = 1 - 2 * (ell - k) if ell is not None else 2 * k - len(word)
        require(gap == expected and gap < 0, (word, cover, gap, expected))
        require(right["image"] not in local_covers(left["image"]), (word, cover))
        kind = "first_return_cutting_valley"
    return {"kind": kind, "word_image": left["image"], "cover_image": right["image"]}


def is_preserved(kind):
    return kind in {"stable_valley", "preserved_terminal"}


def nonnegative_words(semilength):
    require(type(semilength) is int and semilength >= 0, semilength)
    return [""] if semilength == 0 else paths(semilength)


def is_dyck(word):
    if len(word) % 2:
        return False
    if word:
        validate(word)
    return word.count("N") == word.count("E")


def is_primitive(word, semilength):
    return (len(word) == 2 * semilength and word.startswith("N")
            and word.endswith("E") and is_dyck(word[1:-1]))


def primitive_words(semilength):
    return ["N" + interior + "E" for interior in nonnegative_words(semilength - 1)
            if is_dyck(interior)]


def valid_tail(word, semilength):
    if len(word) != 2 * semilength:
        return False
    if word:
        validate(word)
    return True


def good_source_roles(word):
    validate(word)
    require(len(word) % 2 == 0 and len(word) > 0, word)
    n = len(word) // 2
    k = first_return(word)
    if k is None or 2 * k > n:
        return []
    r_block = word[:2 * k]
    if not is_primitive(r_block, k):
        return []
    tail_semilength = n - 2 * k
    roles = []
    for role, suffix in (("lower", r_block), ("upper", r_block[:-1] + "N")):
        if not word.endswith(suffix):
            continue
        tail = word[2 * k:len(word) - len(suffix)]
        if valid_tail(tail, tail_semilength):
            require(word == r_block + tail + suffix, (word, role))
            roles.append(role)
    return roles


def good_pair_count(n):
    return sum(math.comb(2 * k - 2, k - 1) // k * math.comb(2 * n - 4 * k, n - 2 * k)
               for k in range(1, n // 2 + 1))


def good_edges(n, promotions):
    edges = set()
    targets = set()
    for k in range(1, n // 2 + 1):
        for a in primitive_words(k):
            for tail in nonnegative_words(n - 2 * k):
                word = a + tail + a
                image = a[:-1] + "N" + tail + a
                cover = word[:-1] + "N"
                image_cover = image[:-1] + "N"
                require(first_return(word) == k and first_return(image) is None,
                        (word, image))
                for source_word, target_word in ((word, image), (cover, image_cover)):
                    source = promotion(source_word, promotions)["image"]
                    target = promotion(target_word, promotions)["image"]
                    require(target == source[:-1] + "N" and target in local_covers(source),
                            (source, target))
                    require(target not in targets, (n, target))
                    targets.add(target)
                    edges.add((source, target))
    require(len(edges) == len(targets) == 2 * good_pair_count(n), n)
    return edges


def candidate_original(n):
    require(type(n) is int and n >= 3, n)
    return "NNEE" + "N" * (2 * n - 4)


def candidate_promoted(n):
    require(type(n) is int and n >= 3, n)
    return "NE" + "N" * (2 * n - 3) + "E"


def candidate_record(n, promotions=None):
    promotions = promotions or {}
    original = candidate_original(n)
    original_p = promotion(original, promotions)
    promoted = original_p["image"]
    require(promoted == candidate_promoted(n), (n, original, promoted))
    require(first_return(original) == 2 and area(promoted) == n * (n - 2), n)
    valley_predecessor = "NENE" + "N" * (2 * n - 4)
    terminal_predecessor = "NNEE" + "N" * (2 * n - 5) + "E"
    valley_successor = "NNE" + "NE" + "N" * (2 * n - 5)
    predecessors = local_predecessors(original)
    successors = local_covers(original)
    require(predecessors == [valley_predecessor, terminal_predecessor], (n, predecessors))
    require(successors == [valley_successor], (n, successors))
    incoming_valley = cover_record(valley_predecessor, original, promotions)
    incoming_terminal = cover_record(terminal_predecessor, original, promotions)
    outgoing_valley = cover_record(original, valley_successor, promotions)
    require(incoming_valley["kind"] == "first_return_cutting_valley", incoming_valley)
    require(incoming_terminal["kind"] == "nonpreserved_terminal", incoming_terminal)
    require(outgoing_valley["kind"] == "first_return_cutting_valley", outgoing_valley)
    require(not any(is_preserved(record["kind"]) for record in (
        incoming_valley, incoming_terminal, outgoing_valley)), n)
    roles = good_source_roles(original)
    require(roles == [], (n, original, roles))
    require(original.startswith("NNEE") and not original.endswith("NNEN"), original)
    value = n * (n - 2)
    central = 2 * value == n * n
    require(central == (n == 4), n)
    return {
        "n": n,
        "original_word": original,
        "promoted_word": promoted,
        "promoted_area": original_p["image_area"],
        "expected_promoted_area": value,
        "maximum_rank": n * n,
        "twice_area_minus_maximum_rank": 2 * value - n * n,
        "is_central_rank": central,
        "valley_predecessor": valley_predecessor,
        "valley_predecessor_kind": incoming_valley["kind"],
        "terminal_predecessor": terminal_predecessor,
        "terminal_predecessor_kind": incoming_terminal["kind"],
        "valley_successor": valley_successor,
        "valley_successor_kind": outgoing_valley["kind"],
        "original_cover_predecessors_checked": len(predecessors),
        "original_cover_successors_checked": len(successors),
        "preserved_original_indegree": 0,
        "preserved_original_outdegree": 0,
        "good_original_source_roles": roles,
        "good_original_target_possible": False,
        "promoted_candidate_isolated_in_augmented_candidate": True,
        "off_center_isolation_obstructs_rank_symmetric_decomposition": not central,
        "order_four_forces_at_most_a_central_singleton_not_an_obstruction": n == 4,
    }


def collision_words(n):
    require(type(n) is int and n >= 3, n)
    prefix = "NE" * (n - 3)
    return prefix + "NNNENE", prefix + "NNENNE", prefix + "NNNEEN"


def collision_record(n, promotions=None):
    promotions = promotions or {}
    target, first, second = collision_words(n)
    require(len({target, first, second}) == 3, n)
    left = cover_record(first, target, promotions)
    right = cover_record(second, target, promotions)
    require(left["kind"] == right["kind"] == "stable_valley", (left, right))
    require(left["cover_image"] == right["cover_image"], (left, right))
    require(left["word_image"] != right["word_image"], (left, right))
    return {
        "n": n,
        "original_target": target,
        "first_original_predecessor": first,
        "second_original_predecessor": second,
        "first_kind": left["kind"],
        "second_kind": right["kind"],
        "promoted_target": left["cover_image"],
        "first_promoted_predecessor": left["word_image"],
        "second_promoted_predecessor": right["word_image"],
        "distinct_promoted_predecessors": True,
        "preserved_graph_itself_is_predecessor_unique": False,
    }


def verify_closed_families(max_order=80):
    require(type(max_order) is int and 3 <= max_order <= 80, max_order)
    for n in range(3, max_order + 1):
        candidate = candidate_record(n)
        require(candidate["promoted_area"] == n * (n - 2), candidate)
        require(candidate["is_central_rank"] == (n == 4), candidate)
        require(candidate["off_center_isolation_obstructs_rank_symmetric_decomposition"]
                == (n != 4), candidate)
        require(collision_record(n)["distinct_promoted_predecessors"], n)


def integer_counter(counter):
    return {str(key): counter[key] for key in sorted(counter)}


def regression(max_n):
    reports = []
    for n in range(1, max_n + 1):
        path_list = paths(n)
        promotions = {word: promotion_record(word) for word in path_list}
        require({record["image"] for record in promotions.values()} == set(path_list), n)
        preserved_targets = collections.defaultdict(list)
        preserved_edges = set()
        for word in path_list:
            for cover in local_covers(word):
                record = cover_record(word, cover, promotions)
                if not is_preserved(record["kind"]):
                    continue
                edge = (record["word_image"], record["cover_image"])
                require(edge not in preserved_edges, edge)
                preserved_edges.add(edge)
                preserved_targets[edge[1]].append(edge[0])
        preserved_targets = {target: sorted(sources)
                             for target, sources in preserved_targets.items()}
        diagonal_edges = good_edges(n, promotions)
        require(not (preserved_edges & diagonal_edges), n)
        augmented = preserved_edges | diagonal_edges
        indegree = collections.Counter(target for _, target in augmented)
        outdegree = collections.Counter(source for source, _ in augmented)
        isolated = sorted(word for word in path_list
                          if indegree[word] == 0 and outdegree[word] == 0)
        off_center = [word for word in isolated if 2 * area(word) != n * n]
        isolated_digest = hashlib.sha256()
        inverse = {record["image"]: word for word, record in promotions.items()}
        for word in isolated:
            digest_update(isolated_digest, {
                "word": word,
                "area": area(word),
                "original_preimage": inverse[word],
                "is_central_rank": 2 * area(word) == n * n,
            })
        candidate = collision = None
        if n >= 3:
            candidate = candidate_record(n, promotions)
            word = candidate["promoted_word"]
            require(indegree[word] == outdegree[word] == 0 and word in isolated, n)
            collision = collision_record(n, promotions)
            target = collision["promoted_target"]
            require({collision["first_promoted_predecessor"],
                     collision["second_promoted_predecessor"]}
                    <= set(preserved_targets[target]), collision)
        reports.append({
            "n": n,
            "paths_checked": len(path_list),
            "preserved_cover_edges": len(preserved_edges),
            "good_cover_edges": len(diagonal_edges),
            "augmented_cover_edges": len(augmented),
            "preserved_and_good_edge_duplicates": 0,
            "preserved_targets": len(preserved_targets),
            "preserved_multi_predecessor_targets": sum(
                len(sources) > 1 for sources in preserved_targets.values()),
            "maximum_preserved_indegree": max(
                [0] + [len(sources) for sources in preserved_targets.values()]),
            "preserved_positive_indegree_histogram": integer_counter(collections.Counter(
                len(sources) for sources in preserved_targets.values())),
            "augmented_isolated_vertices": len(isolated),
            "augmented_off_center_isolated_vertices": len(off_center),
            "augmented_isolated_area_histogram": integer_counter(collections.Counter(
                area(word) for word in isolated)),
            "augmented_isolated_rows_sha256": isolated_digest.hexdigest(),
            "explicit_candidate": candidate,
            "explicit_preserved_collision": collision,
            "off_center_isolation_obstructs_rank_symmetric_decomposition": bool(off_center),
            "finite_isolated_count_is_not_a_general_classification": True,
        })
    if max_n == 8:
        require(sum(row["paths_checked"] for row in reports) == 17576, reports)
        require(sum(row["preserved_cover_edges"] for row in reports) == 50747, reports)
        require(sum(row["good_cover_edges"] for row in reports) == 2794, reports)
        require(sum(row["augmented_cover_edges"] for row in reports) == 53541, reports)
        require(sum(row["augmented_isolated_vertices"] for row in reports) == 7, reports)
        require(sum(row["augmented_off_center_isolated_vertices"] for row in reports) == 6,
                reports)
        require(sum(row["preserved_multi_predecessor_targets"] for row in reports) == 16006,
                reports)
        require([row["maximum_preserved_indegree"] for row in reports]
                == [1, 1, 2, 3, 4, 5, 6, 7], reports)
    return reports


def examples():
    return {
        "minimum_off_center_isolation": candidate_record(3),
        "central_isolation_at_order_four": candidate_record(4),
        "order_five_off_center_isolation": candidate_record(5),
        "minimum_preserved_collision": collision_record(3),
    }


def metadata(max_n):
    return {
        "witness_kind": "augmented-cover-obstruction-round40-v1",
        "round": 40,
        "date": "2026-11-30",
        "max_n": max_n,
        "general_theorem_reference": "成果.md §45",
        "construction_reads_target_coefficients": False,
        "target_file_read": False,
        "solver_used": False,
        "project_dependencies": ["promotion_covers.py", "unit_cover_conflicts.py"],
        "closed_families_checked_through_order": 80,
        "general_results": [
            "For n>=3, promotion(N^2E^2N^(2n-4))=NEN^(2n-3)E is isolated in the preserved-plus-good candidate.",
            "The isolated word has area n(n-2), twice whose value minus n^2 is n(n-4).",
            "For n=3 and every n>=5, the off-center isolated word excludes a complete rank-symmetric saturated chain decomposition using only this candidate edge set.",
            "At n=4 the isolated word is central; it forces a singleton if rank symmetry is required, but is not an impossibility proof.",
            "For every n>=3 the preserved graph itself has an explicit target with two stable-valley predecessors.",
        ],
        "restricted_to_preserved_plus_good_edges": True,
        "additional_nonunit_or_other_nonpreserved_edges_not_excluded": True,
        "positive_rank_chain_starts_are_allowed_in_general": True,
        "missing_predecessor_alone_does_not_obstruct_chain_decomposition": True,
        "finite_isolated_counts_are_general_classification": False,
        "new_chains_added_to_official_family": 0,
        "chain_count_or_coverage_changed": False,
        "natural_area_partner_found": False,
        "complete_path_decomposition": False,
        "finite_regressions_are_not_general_proofs": True,
    }


def build(max_n):
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    verify_closed_families(80)
    return {"metadata": metadata(max_n),
            "augmented_cover_regression": regression(max_n),
            "representative_examples": examples()}


def verify(path):
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "augmented_cover_regression", "representative_examples",
    }, "unexpected top-level fields")
    max_n = saved.get("metadata", {}).get("max_n")
    require(saved == build(max_n), "saved witness differs from independent reconstruction")
    return {
        "n_records": len(saved["augmented_cover_regression"]),
        "paths_checked": sum(row["paths_checked"] for row in saved["augmented_cover_regression"]),
        "preserved_cover_edges": sum(row["preserved_cover_edges"]
                                     for row in saved["augmented_cover_regression"]),
        "good_cover_edges": sum(row["good_cover_edges"]
                                for row in saved["augmented_cover_regression"]),
        "augmented_cover_edges": sum(row["augmented_cover_edges"]
                                     for row in saved["augmented_cover_regression"]),
        "explicit_isolated_family_checked_through_order": 80,
        "finite_isolated_vertices": sum(row["augmented_isolated_vertices"]
                                        for row in saved["augmented_cover_regression"]),
        "finite_off_center_isolated_vertices": sum(
            row["augmented_off_center_isolated_vertices"]
            for row in saved["augmented_cover_regression"]),
        "target_file_read": False,
        "restricted_edge_set_obstruction_only": True,
        "new_chains_added_to_official_family": 0,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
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
