#!/usr/bin/env python3
"""Conjugated involution on nonpreserved terminal edges and area transport.

Round 38 proves the general statements in 成果.md §43.  The involution is
Phi o I_n o Phi^{-1}; its completeness and its exact ordinary/promoted area
transport are checked without target coefficients or solvers.  No official
chain is added.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.transport import area_transport as at
from typeb.transport import defect_involution as di
from typeb.transport import promotion_covers as pc
from typeb.transport import return_defects as rd


class VerificationError(ValueError):
    """A conjugated pair, area formula, count, or saved witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def block_height(word: str) -> int:
    """Height of a possibly empty nonnegative block."""
    if word:
        pc.validate_word(word)
    return word.count("N") - word.count("E")


def finite_parameters(word: str, promotions: dict[str, dict] | None = None) -> dict:
    """Extract k,t,u,r from the finite-return side w=A R S."""
    source = rd.cutting_record(word, promotions)
    require(source is not None and source["suffix_first_return_h"] is not None, word)
    k = source["first_return_k"]
    t = source["suffix_first_return_h"]
    q = source["nonnegative_suffix"]
    primitive_r = q[:2 * t]
    tail = q[2 * t:]
    require(pc.first_return(primitive_r) == t, (word, primitive_r, t))
    require(len(tail) % 2 == 0, (word, tail))
    u = len(tail) // 2
    require(k + t + u == len(word) // 2, (word, k, t, u))
    height = block_height(tail)
    require(height >= 0 and height % 2 == 0, (word, tail, height))
    return {
        "word": word,
        "primitive_dyck_a": source["primitive_dyck_prefix"],
        "primitive_dyck_r": primitive_r,
        "tail_s": tail,
        "finite_side_first_return_k": k,
        "return_parameter_t": t,
        "tail_semilength_u": u,
        "tail_height_parameter_r": height // 2,
    }


def terminal_involution_record(
    word: str,
    promotions: dict[str, dict] | None = None,
) -> dict | None:
    """Apply J_n=Phi I_n Phi^{-1} and check every exact transport formula."""
    inverse = at.terminal_record(word, promotions)
    if inverse is None:
        return None
    cutting_word = inverse["cutting_word"]
    pair = di.cutting_involution(cutting_word, promotions)
    require(pair is not None, (word, cutting_word))
    image_cutting_word = pair["image"]
    left = at.rotation_record(cutting_word, promotions)
    right = at.rotation_record(image_cutting_word, promotions)
    require(left is not None and right is not None, (word, left, right))
    require(left["rotated_word"] == word, (word, left))
    image = right["rotated_word"]
    image_cover = right["rotated_cover"]
    require(image != word, (word, image))

    if pair["direction"] == "finite_to_no_return":
        finite_left = left
        finite_right = right
        sign = 1
    else:
        finite_left = right
        finite_right = left
        sign = -1
    parameters = finite_parameters(finite_left["word"], promotions)
    require(finite_right["suffix_first_return_h"] is None, pair)
    k = parameters["finite_side_first_return_k"]
    t = parameters["return_parameter_t"]
    u = parameters["tail_semilength_u"]
    r = parameters["tail_height_parameter_r"]
    n = len(word) // 2
    require(k + t + u == n, (word, k, t, u, n))

    lower_delta = right["rotated_area"] - left["rotated_area"]
    cover_delta = pc.area(image_cover) - pc.area(left["rotated_cover"])
    promoted_lower_delta = right["rotated_promoted_area"] - left["rotated_promoted_area"]
    promoted_cover_delta = (
        right["rotated_cover_promoted_area"] - left["rotated_cover_promoted_area"]
    )
    expected_lower = 2 * (t * (r + 1) - k * r) + 2 * u + 1
    expected_promoted = 2 * (t - k) * (r + 1) + 1
    require(lower_delta == sign * expected_lower,
            (word, image, lower_delta, sign * expected_lower))
    require(cover_delta == lower_delta, (word, image, cover_delta, lower_delta))
    require(promoted_lower_delta == sign * expected_promoted,
            (word, image, promoted_lower_delta, sign * expected_promoted))
    require(promoted_cover_delta == promoted_lower_delta,
            (word, image, promoted_cover_delta, promoted_lower_delta))
    require(lower_delta % 2 == 1 or lower_delta % 2 == -1,
            (word, image, lower_delta))
    require(promoted_lower_delta != 0 and lower_delta != 0, (word, image))
    source_shape_r = word.count("N") - n
    image_shape_r = image.count("N") - n
    require(image_shape_r - source_shape_r == sign, (word, image, sign))
    require(source_shape_r == (r if sign == 1 else r + 1),
            (word, source_shape_r, r, sign))

    return {
        "word": word,
        "cover": left["rotated_cover"],
        "image": image,
        "image_cover": image_cover,
        "direction": pair["direction"],
        "cutting_word": cutting_word,
        "image_cutting_word": image_cutting_word,
        "finite_side_cutting_word": finite_left["word"],
        "no_return_side_cutting_word": finite_right["word"],
        "finite_side_terminal_word": finite_left["rotated_word"],
        "no_return_side_terminal_word": finite_right["rotated_word"],
        "finite_side_first_return_k": k,
        "return_parameter_t": t,
        "tail_semilength_u": u,
        "tail_height_parameter_r": r,
        "source_shape_r": source_shape_r,
        "image_shape_r": image_shape_r,
        "source_area": left["rotated_area"],
        "image_area": right["rotated_area"],
        "source_cover_area": pc.area(left["rotated_cover"]),
        "image_cover_area": pc.area(image_cover),
        "source_promoted_area": left["rotated_promoted_area"],
        "image_promoted_area": right["rotated_promoted_area"],
        "source_cover_promoted_area": left["rotated_cover_promoted_area"],
        "image_cover_promoted_area": right["rotated_cover_promoted_area"],
        "lower_area_delta": lower_delta,
        "cover_area_delta": cover_delta,
        "promoted_lower_area_delta": promoted_lower_delta,
        "promoted_cover_area_delta": promoted_cover_delta,
    }


def forward_positive_unit_count(n: int) -> int:
    """Number of unordered J-pairs with finite-to-no-return delta +1."""
    require(type(n) is int and n >= 1, n)
    return sum(
        rd.catalan(k - 1) ** 2 * rd.central(n - 2 * k)
        for k in range(1, n // 2 + 1)
    )


def forward_negative_unit_count(n: int) -> int:
    """Number of unordered J-pairs with finite-to-no-return delta -1."""
    require(type(n) is int and n >= 1, n)
    return sum(
        rd.catalan(t) * rd.catalan(t - 1) * rd.catalan(n - 2 * t - 1)
        for t in range(1, (n - 1) // 2 + 1)
    )


def absolute_unit_pair_count(n: int) -> int:
    return forward_positive_unit_count(n) + forward_negative_unit_count(n)


def digest_update(digest: "hashlib._Hash", record: dict) -> None:
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def integer_counter(counter: collections.Counter) -> dict[str, int]:
    return {str(key): counter[key] for key in sorted(counter)}


def verify_conjugated_transport(max_n: int = 8) -> list[dict]:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    reports = []
    for n in range(1, max_n + 1):
        path_list = pc.paths(n)
        promotions = {word: pc.promotion_record(word) for word in path_list}
        directed_digest = hashlib.sha256()
        forward_digest = hashlib.sha256()
        terminals = set()
        images = set()
        forward = reverse = 0
        positive_unit = negative_unit = 0
        original_distribution = collections.Counter()
        promoted_distribution = collections.Counter()
        for word in path_list:
            if not word.endswith("E"):
                continue
            record = terminal_involution_record(word, promotions)
            if record is None:
                continue
            image = record["image"]
            require(word not in terminals and image not in images, (word, image))
            terminals.add(word)
            images.add(image)
            require(image in path_list, (word, image))
            inverse = terminal_involution_record(image, promotions)
            require(inverse is not None and inverse["image"] == word,
                    (word, image, inverse))
            require(inverse["direction"] != record["direction"], (word, inverse))
            require(inverse["promoted_cover_area_delta"]
                    == -record["promoted_cover_area_delta"], (word, inverse))
            digest_update(directed_digest, record)
            if record["direction"] == "finite_to_no_return":
                forward += 1
                delta = record["promoted_cover_area_delta"]
                original_distribution[record["lower_area_delta"]] += 1
                promoted_distribution[delta] += 1
                k = record["finite_side_first_return_k"]
                t = record["return_parameter_t"]
                r = record["tail_height_parameter_r"]
                if delta == 1:
                    positive_unit += 1
                    require(k == t, record)
                elif delta == -1:
                    negative_unit += 1
                    require(k == t + 1 and r == 0, record)
                else:
                    require(abs(delta) > 1, record)
                digest_update(forward_digest, record)
            else:
                reverse += 1
        expected = rd.cutting_count(n)
        require(images == terminals, (n, "conjugated image mismatch"))
        require(len(images) == forward + reverse == expected, n)
        require(forward == reverse == expected // 2, n)
        require(positive_unit == forward_positive_unit_count(n), n)
        require(negative_unit == forward_negative_unit_count(n), n)
        require(positive_unit + negative_unit == absolute_unit_pair_count(n), n)
        require(all(delta != 0 for delta in promoted_distribution), n)
        reports.append({
            "n": n,
            "paths_checked": len(path_list),
            "nonpreserved_terminal_edges_checked": len(terminals),
            "directed_conjugated_edges_checked": forward + reverse,
            "unordered_conjugated_pairs_checked": forward,
            "finite_to_no_return_edges_checked": forward,
            "no_return_to_finite_edges_checked": reverse,
            "unique_images": len(images),
            "image_collisions": 0,
            "involutive_images_checked": len(terminals),
            "fixed_points": 0,
            "complete_terminal_edge_pairing": True,
            "ordinary_area_delta_distribution": integer_counter(original_distribution),
            "promoted_area_delta_distribution": integer_counter(promoted_distribution),
            "zero_ordinary_area_deltas": 0,
            "zero_promoted_area_deltas": 0,
            "forward_positive_unit_pairs": positive_unit,
            "forward_negative_unit_pairs": negative_unit,
            "absolute_unit_pairs": positive_unit + negative_unit,
            "nonunit_pairs": forward - positive_unit - negative_unit,
            "directed_rows_sha256": directed_digest.hexdigest(),
            "finite_oriented_rows_sha256": forward_digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 8:
        require(sum(row["paths_checked"] for row in reports) == 17576, reports)
        require(sum(row["nonpreserved_terminal_edges_checked"] for row in reports) == 8162,
                reports)
        require(sum(row["unordered_conjugated_pairs_checked"] for row in reports) == 4081,
                reports)
        require(sum(row["forward_positive_unit_pairs"] for row in reports) == 1435, reports)
        require(sum(row["forward_negative_unit_pairs"] for row in reports) == 103, reports)
        require(sum(row["absolute_unit_pairs"] for row in reports) == 1538, reports)
        require(sum(row["nonunit_pairs"] for row in reports) == 2543, reports)
    return reports


def representative_examples() -> dict:
    positive = terminal_involution_record("NENE")
    nonunit = terminal_involution_record("NNEENE")
    negative = terminal_involution_record("NENNEE")
    require(positive is not None and nonunit is not None and negative is not None,
            "representative terminal pair missing")
    require((positive["image"], positive["lower_area_delta"],
             positive["promoted_cover_area_delta"]) == ("NNNE", 3, 1), positive)
    require((nonunit["image"], nonunit["lower_area_delta"],
             nonunit["promoted_cover_area_delta"]) == ("NNNNEE", 5, 3), nonunit)
    require((negative["image"], negative["lower_area_delta"],
             negative["promoted_cover_area_delta"]) == ("NNENNE", 3, -1), negative)
    return {
        "unit_positive_n2": positive,
        "smallest_nonunit_n3": nonunit,
        "unit_negative_n3": negative,
        "general_nonunit_family": {
            "cutting_word": "NENNEE(NE)^(n-3)",
            "valid_for": "n>=3",
            "parameters": {"k": 1, "t": 2, "r": 0, "u": "n-3"},
            "promoted_area_delta": 3,
            "refutes_universal_unit_transport": True,
        },
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    for n in range(1, 81):
        pairs = rd.cutting_count(n) // 2
        units = absolute_unit_pair_count(n)
        require(0 <= units <= pairs, (n, units, pairs))
        if n <= 2:
            require(units == pairs, n)
        else:
            require(units < pairs, n)
            fixed = "NENNEE" + "NE" * (n - 3)
            require(pc.first_return(fixed) == 1, (n, fixed))
            suffix = fixed[2:]
            require(pc.first_return(suffix) == 2, (n, suffix))
            require(2 * (2 - 1) * (0 + 1) + 1 == 3, n)
    regression = verify_conjugated_transport(max_n)
    return {
        "metadata": {
            "witness_kind": "conjugated-transport-round38-v1",
            "round": 38,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §43",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependencies": [
                "promotion_covers.py", "return_defects.py", "defect_involution.py",
                "area_transport.py",
            ],
            "closed_formulas_checked_through_order": 80,
            "general_results": [
                "J_n=Phi I_n Phi^{-1} is a complete fixed-point-free involution on nonpreserved terminal edges.",
                "On the finite-return side w=ARS, ordinary and promoted area differences are odd exact polynomials in k,t,u,r.",
                "The promoted lower and cover differences both equal 2(t-k)(r+1)+1.",
                "Absolute unit transport occurs exactly when k=t, or k=t+1 and r=0, in the finite-to-no-return orientation.",
                "The family NENNEE(NE)^(n-3) has promoted area delta 3 for every n>=3.",
            ],
            "complete_fixed_point_free_terminal_involution": True,
            "unique_predecessor_and_no_image_merging": True,
            "area_preserving_pairs_under_conjugation": 0,
            "universal_unit_promoted_transport": False,
            "saturated_chain_decomposition_constructed": False,
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "conjugated_transport_regression": regression,
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "conjugated_transport_regression", "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "conjugated-transport-round38-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    rows = saved["conjugated_transport_regression"]
    return {
        "n_records": len(rows),
        "paths_checked": sum(row["paths_checked"] for row in rows),
        "nonpreserved_terminal_edges_checked": sum(
            row["nonpreserved_terminal_edges_checked"] for row in rows),
        "unordered_conjugated_pairs_checked": sum(
            row["unordered_conjugated_pairs_checked"] for row in rows),
        "absolute_unit_pairs": sum(row["absolute_unit_pairs"] for row in rows),
        "nonunit_pairs": sum(row["nonunit_pairs"] for row in rows),
        "target_file_read": False,
        "complete_fixed_point_free_terminal_involution": True,
        "universal_unit_promoted_transport": False,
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
