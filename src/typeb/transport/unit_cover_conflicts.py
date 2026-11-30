#!/usr/bin/env python3
"""Unit promoted covers and their predecessor conflicts.

Round 39 proves the statements in 成果.md §44.  Unit conjugated pairs are
generated directly from their A,R,S decompositions.  The module determines
which pairs become genuine covers after promotion and compares their targets
with all preserved promoted covers.  No target coefficients or solvers are
used, and no official chain is added.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
import math
from pathlib import Path

from typeb.transport import promotion_covers as pc


class VerificationError(ValueError):
    """A unit-cover formula, conflict classification, or witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def block_height(word: str) -> int:
    if word:
        pc.validate_word(word)
    return word.count("N") - word.count("E")


def nonnegative_words(semilength: int) -> list[str]:
    require(type(semilength) is int and semilength >= 0, semilength)
    return [""] if semilength == 0 else pc.paths(semilength)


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
        pc.validate_word(word)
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
    return record if record is not None else pc.promotion_record(word)


def oriented_cover(source: str, target: str, delta: int) -> bool:
    """Whether the two promoted words form a cover in either area direction."""
    if delta == 1:
        return target in pc.local_covers(source)
    require(delta == -1, delta)
    return source in pc.local_covers(target)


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
        pc.validate_word(tail)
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
        pc.validate_word(item)
    require(pc.first_return(word) == t, (word, t))
    require(pc.first_return(image) is None, image)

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
    ordinary_delta = pc.area(image) - pc.area(word)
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
    pc.validate_word(word)
    require(pc.first_return(word) is None, word)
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
        pc.validate_word(predecessor)
        require(pc.first_return(predecessor) is None, (word, predecessor, peak))
        require(word in pc.local_covers(predecessor), (predecessor, word))
        record = pc.valley_record(predecessor, word, promotions)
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
        for cover in pc.local_covers(word):
            if word.endswith("E") and cover == word[:-1] + "N":
                record = pc.terminal_record(word, cover, promotions)
                preserved = record["kind"] == "preserved_terminal"
            else:
                record = pc.valley_record(word, cover, promotions)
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
        path_list = pc.paths(n)
        legal = set(path_list)
        promotions = {word: pc.promotion_record(word) for word in path_list}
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
                require(target in pc.local_covers(source), (source, target))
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
    paths = pc.paths(2)
    promotions = {word: pc.promotion_record(word) for word in paths}
    preserved_targets, _ = preserved_cover_graph(paths, promotions)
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


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "unit_conflict_regression", "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "unit-cover-conflicts-round39-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    return {
        "n_records": len(saved["unit_conflict_regression"]),
        "paths_checked": sum(row["paths_checked"] for row in saved["unit_conflict_regression"]),
        "unit_pairs_checked": sum(row["unit_pairs_checked"]
                                  for row in saved["unit_conflict_regression"]),
        "good_cover_edges": sum(row["good_cover_edges"]
                                for row in saved["unit_conflict_regression"]),
        "conflicted_good_targets": sum(row["conflicted_good_targets"]
                                       for row in saved["unit_conflict_regression"]),
        "target_file_read": False,
        "direct_union_is_predecessor_unique": False,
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
