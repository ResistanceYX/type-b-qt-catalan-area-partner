#!/usr/bin/env python3
"""Path-level return and defect involutions for cutting valleys.

Round 36 proves the general statements in 成果.md §41.  The construction uses
only nonnegative words and Rounds 34--35's target-independent routines.  It
reads no target coefficients, invokes no solver, and adds no official chain.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.transport import promotion_covers as pc
from typeb.transport import return_defects as rd


class VerificationError(ValueError):
    """A return involution, defect pairing, or saved witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def return_involution(word: str) -> str:
    """Switch the first-return E, or the N after the last height-one visit."""
    pc.validate_word(word)
    require(len(word) % 2 == 0 and bool(word), word)
    height = 0
    first_zero = None
    last_one = None
    for position, step in enumerate(word, 1):
        height += 1 if step == "N" else -1
        if height == 0 and first_zero is None:
            first_zero = position
        if height == 1:
            last_one = position
    if first_zero is not None:
        require(first_zero % 2 == 0 and word[first_zero - 1] == "E",
                (word, first_zero))
        image = word[:first_zero - 1] + "N" + word[first_zero:]
        pc.validate_word(image)
        require(pc.first_return(image) is None, (word, image))
        return image
    require(last_one is not None and last_one < len(word), (word, last_one))
    require(word[last_one] == "N", (word, last_one, word[last_one:last_one + 1]))
    image = word[:last_one] + "E" + word[last_one + 1:]
    pc.validate_word(image)
    require(pc.first_return(image) == (last_one + 1) // 2, (word, image))
    return image


def cutting_involution(word: str, promotions: dict[str, dict] | None = None) -> dict | None:
    """Apply the path-level defect involution to one cutting valley."""
    record = rd.cutting_record(word, promotions)
    if record is None:
        return None
    n = len(word) // 2
    prefix = record["primitive_dyck_prefix"]
    suffix = record["nonnegative_suffix"]
    h = record["suffix_first_return_h"]
    if h is not None:
        # word = A R S, where A and R are primitive Dyck words and ret(RS)=|R|/2.
        primitive_r = suffix[:2 * h]
        tail = suffix[2 * h:]
        combined = prefix + tail
        require(pc.first_return(combined) == len(prefix) // 2,
                (word, combined, prefix))
        changed = return_involution(combined)
        require(pc.first_return(changed) is None, (word, changed))
        image = primitive_r + changed
        direction = "finite_to_no_return"
        parameter_t = h
    else:
        # word = B Q with Q return-free.  If iota(Q)=AS, insert B after A:
        # the inverse image is A B S, not the generally wrong B A S.
        changed = return_involution(suffix)
        new_k = pc.first_return(changed)
        require(new_k is not None, (word, changed))
        primitive_a = changed[:2 * new_k]
        tail = changed[2 * new_k:]
        image = primitive_a + prefix + tail
        direction = "no_return_to_finite"
        parameter_t = record["first_return_k"]
    output = rd.cutting_record(image, promotions)
    require(output is not None, (word, image))
    require(image != word, (word, image))
    if h is not None:
        require(output["suffix_first_return_h"] is None
                and output["first_return_k"] == h, (record, output))
    else:
        require(output["suffix_first_return_h"] == record["first_return_k"],
                (record, output))
    require(record["defect_magnitude"] + output["defect_magnitude"] == 2 * n - 1,
            (record, output))
    return {
        "word": word,
        "image": image,
        "direction": direction,
        "return_parameter_t": parameter_t,
        "source_first_return_k": record["first_return_k"],
        "source_suffix_first_return_h": h,
        "image_first_return_k": output["first_return_k"],
        "image_suffix_first_return_h": output["suffix_first_return_h"],
        "source_defect_magnitude": record["defect_magnitude"],
        "image_defect_magnitude": output["defect_magnitude"],
        "defect_magnitude_sum": 2 * n - 1,
    }


def digest_update(digest: "hashlib._Hash", record: dict) -> None:
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def verify_defect_involution(max_n: int = 8) -> dict[str, list[dict]]:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    word_reports = []
    cutting_reports = []
    for n in range(1, max_n + 1):
        path_list = pc.paths(n)
        promotions = {word: pc.promotion_record(word) for word in path_list}
        word_rows = hashlib.sha256()
        cutting_rows = hashlib.sha256()
        returned = 0
        finite_by_t = collections.Counter()
        no_return_by_t = collections.Counter()
        finite = no_return = 0
        for word in path_list:
            changed = return_involution(word)
            had_return = pc.first_return(word) is not None
            returned += had_return
            require((pc.first_return(changed) is not None) != had_return,
                    (word, changed))
            require(return_involution(changed) == word, (word, changed))
            require(changed != word, word)
            digest_update(word_rows, {
                "word": word, "image": changed, "source_has_return": had_return,
            })
            source = rd.cutting_record(word, promotions)
            if source is None:
                continue
            record = cutting_involution(word, promotions)
            require(record is not None, word)
            image = record["image"]
            inverse = cutting_involution(image, promotions)
            require(inverse is not None and inverse["image"] == word,
                    (word, image, inverse))
            t = record["return_parameter_t"]
            if record["direction"] == "finite_to_no_return":
                finite += 1
                finite_by_t[t] += 1
                require(source["suffix_first_return_h"] == t, record)
            else:
                no_return += 1
                no_return_by_t[t] += 1
                require(source["first_return_k"] == t, record)
            digest_update(cutting_rows, record)
        total_words = len(path_list)
        require(2 * returned == total_words, (n, returned, total_words))
        expected_t = rd.expected_finite_by_t(n)
        expected_none = rd.expected_no_return_by_k(n)
        require({t: finite_by_t[t] for t in range(1, n)} == expected_t, n)
        require({t: no_return_by_t[t] for t in range(1, n)} == expected_none, n)
        require(finite == no_return and finite + no_return == rd.cutting_count(n), n)
        word_reports.append({
            "m": n,
            "nonnegative_words_checked": total_words,
            "with_return": returned,
            "without_return": total_words - returned,
            "return_status_switches_checked": total_words,
            "involutive_words_checked": total_words,
            "fixed_points": 0,
            "return_involution_rows_sha256": word_rows.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
        cutting_reports.append({
            "n": n,
            "paths_checked": total_words,
            "cutting_valleys_checked": finite + no_return,
            "finite_to_no_return_edges_checked": finite,
            "no_return_to_finite_edges_checked": no_return,
            "unordered_defect_pairs_checked": (finite + no_return) // 2,
            "finite_to_no_return_by_t": {
                str(t): finite_by_t[t] for t in range(1, n)
            },
            "no_return_to_finite_by_t": {
                str(t): no_return_by_t[t] for t in range(1, n)
            },
            "defect_magnitude_sum": 2 * n - 1,
            "defect_pairing_checked": finite + no_return,
            "involutive_cutting_valleys_checked": finite + no_return,
            "fixed_points": 0,
            "cutting_involution_rows_sha256": cutting_rows.hexdigest(),
            "nonpreserved_terminal_edges_included": False,
            "finite_regression_not_general_proof": True,
        })
    if max_n == 8:
        require(sum(row["nonnegative_words_checked"] for row in word_reports) == 17576,
                word_reports)
        require(sum(row["cutting_valleys_checked"] for row in cutting_reports) == 8162,
                cutting_reports)
        require(sum(row["unordered_defect_pairs_checked"]
                    for row in cutting_reports) == 4081, cutting_reports)
    return {
        "nonnegative_words": word_reports,
        "cutting_valleys": cutting_reports,
    }


def representative_examples() -> dict:
    pairs = [
        ("NENN", "NNNN"), ("NENE", "NNNE"), ("NNEE", "NNEN"),
        ("NNNN", "NENN"), ("NNNE", "NENE"), ("NNEN", "NNEE"),
    ]
    return_examples = []
    for source, expected in pairs:
        image = return_involution(source)
        require(image == expected and return_involution(image) == source,
                (source, image, expected))
        return_examples.append({"word": source, "image": image})
    finite = cutting_involution("NENE")
    infinite = cutting_involution("NENN")
    require(finite is not None and infinite is not None, (finite, infinite))
    require(finite["image"] == "NENN" and infinite["image"] == "NENE",
            (finite, infinite))
    source = "NNEENN"
    record = cutting_involution(source)
    require(record is not None and record["image"] == "NENNEE", record)
    naive = "NNEENE"
    naive_record = cutting_involution(naive)
    require(naive_record is not None and naive_record["image"] == "NENNEN",
            naive_record)
    require(naive_record["image"] != source, (source, naive_record))
    return {
        "return_involution": return_examples,
        "cutting_defect_pair": {"finite": finite, "no_return": infinite},
        "concatenation_order_counterexample": {
            "no_return_input": source,
            "correct_image": record["image"],
            "naive_block_rotation_image": naive,
            "naive_image_mapped_again": naive_record["image"],
            "naive_rule_is_not_inverse": True,
        },
        "area_nonpreservation_example": {
            "word": "NENN",
            "image": "NNNN",
            "area": pc.area("NENN"),
            "image_area": pc.area("NNNN"),
        },
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    for n in range(1, 81):
        rd.expected_counts(n)
    regression = verify_defect_involution(max_n)
    return {
        "metadata": {
            "witness_kind": "defect-involution-round36-v1",
            "round": 36,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §41",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependencies": ["promotion_covers.py", "return_defects.py"],
            "closed_formulas_checked_through_order": 80,
            "general_results": [
                "On nonempty even nonnegative words, switching the first-return E or the N after the last height-one visit is a fixed-point-free involution.",
                "The involution exchanges words with a zero-height return and return-free words.",
                "Cutting valleys admit a fixed-point-free path involution pairing defect magnitudes e and 2n-1-e.",
                "For every t, finite-return gap-t cutting valleys biject with no-return cutting valleys whose original first return is t.",
                "The Round 35 defect palindrome therefore has a path-level bijective proof.",
            ],
            "path_level_defect_involution_constructed": True,
            "area_preservation_claimed": False,
            "unit_defect_valley_edge_bijection_constructed": False,
            "nonpreserved_terminal_edges_included": False,
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "nonnegative_word_regression": regression["nonnegative_words"],
        "cutting_involution_regression": regression["cutting_valleys"],
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "nonnegative_word_regression", "cutting_involution_regression",
        "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "defect-involution-round36-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    words = saved["nonnegative_word_regression"]
    rows = saved["cutting_involution_regression"]
    return {
        "n_records": len(rows),
        "nonnegative_words_checked": sum(row["nonnegative_words_checked"] for row in words),
        "cutting_valleys_checked": sum(row["cutting_valleys_checked"] for row in rows),
        "unordered_defect_pairs_checked": sum(
            row["unordered_defect_pairs_checked"] for row in rows),
        "fixed_points": sum(row["fixed_points"] for row in words + rows),
        "target_file_read": False,
        "path_level_defect_involution_constructed": True,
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
