#!/usr/bin/env python3
"""Cyclic rotation and exact area transport for nonpreserved covers.

Round 37 proves the general statements in 成果.md §42.  It constructs a
cutting-valley/nonpreserved-terminal bijection and computes ordinary and
promoted area differences.  No target coefficients or solvers are used, and
no official chain is added.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path

from typeb.transport import defect_involution as di
from typeb.transport import promotion_covers as pc
from typeb.transport import return_defects as rd


class VerificationError(ValueError):
    """A rotation, area-transport identity, or saved witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def height(word: str) -> int:
    pc.validate_word(word)
    return word.count("N") - word.count("E")


def last_primitive_suffix(word: str) -> tuple[str, str]:
    """Split QA at the last visit to the terminal height before the end."""
    pc.validate_word(word)
    require(len(word) % 2 == 0 and word.endswith("E"), word)
    terminal_height = height(word)
    level = 0
    visits = []
    for position, step in enumerate(word[:-1], 1):
        level += 1 if step == "N" else -1
        if level == terminal_height:
            visits.append(position)
    start = max(visits, default=0)
    require(start > 0, (word, terminal_height, start))
    q, a = word[:start], word[start:]
    require(bool(q) and q.startswith("N") and len(a) % 2 == 0, (word, q, a))
    require(height(a) == 0 and pc.first_return(a) == len(a) // 2, (word, q, a))
    return q, a


def terminal_record(word: str, promotions: dict[str, dict] | None = None) -> dict | None:
    """Return a nonpreserved terminal edge and its unique inverse rotation."""
    pc.validate_word(word)
    require(len(word) % 2 == 0, word)
    if not word.endswith("E"):
        return None
    cover = word[:-1] + "N"
    record = pc.terminal_record(word, cover, promotions)
    if record["kind"] != "nonpreserved_terminal":
        return None
    q, a = last_primitive_suffix(word)
    source_word = a + q
    source = rd.cutting_record(source_word, promotions)
    require(source is not None, (word, q, a, source_word))
    require(source["primitive_dyck_prefix"] == a
            and source["nonnegative_suffix"] == q, (word, source, q, a))
    return {
        "terminal_word": word,
        "terminal_cover": cover,
        "cutting_word": source_word,
        "cutting_cover": source["cover"],
        "nonnegative_prefix_q": q,
        "primitive_dyck_suffix_a": a,
        "first_return_k": len(a) // 2,
        "suffix_first_return_h": source["suffix_first_return_h"],
        "suffix_height": height(q),
        "terminal_promoted_area_gap": record["image_area_gap"],
    }


def rotation_record(word: str, promotions: dict[str, dict] | None = None) -> dict | None:
    """Rotate AQ to QA and check all three exact area-transport formulas."""
    source = rd.cutting_record(word, promotions)
    if source is None:
        return None
    n = len(word) // 2
    a = source["primitive_dyck_prefix"]
    q = source["nonnegative_suffix"]
    k = source["first_return_k"]
    h = source["suffix_first_return_h"]
    rotated = q + a
    rotated_cover = rotated[:-1] + "N"
    terminal = pc.terminal_record(rotated, rotated_cover, promotions)
    require(terminal["kind"] == "nonpreserved_terminal", (word, rotated, terminal))
    require(last_primitive_suffix(rotated) == (q, a), (word, rotated, q, a))
    inverse = terminal_record(rotated, promotions)
    require(inverse is not None and inverse["cutting_word"] == word, (word, inverse))

    promotions = promotions or {}
    left = promotions.get(word) or pc.promotion_record(word)
    right = promotions.get(rotated) or pc.promotion_record(rotated)
    left_cover = promotions.get(source["cover"]) or pc.promotion_record(source["cover"])
    right_cover = promotions.get(rotated_cover) or pc.promotion_record(rotated_cover)
    require(pc.first_return(rotated) == h, (word, rotated, h))
    require(pc.first_return(rotated_cover) == h, (word, rotated_cover, h))

    suffix_height = height(q)
    lower_delta = pc.area(rotated) - pc.area(word)
    promoted_lower_delta = right["image_area"] - left["image_area"]
    promoted_cover_delta = right_cover["image_area"] - left_cover["image_area"]
    expected_lower = k * suffix_height
    if h is not None:
        expected_promoted_lower = expected_lower + 2 * (k - h)
        expected_promoted_cover = expected_lower + 2 * k + 1
    else:
        expected_promoted_lower = expected_lower + 2 * k - (2 * n + 1)
        expected_promoted_cover = expected_lower + 1
    require(lower_delta == expected_lower, (word, rotated, lower_delta, expected_lower))
    require(promoted_lower_delta == expected_promoted_lower,
            (word, rotated, promoted_lower_delta, expected_promoted_lower))
    require(promoted_cover_delta == expected_promoted_cover,
            (word, rotated, promoted_cover_delta, expected_promoted_cover))
    require(pc.area(source["cover"]) == pc.area(word) + 1
            and pc.area(rotated_cover) == pc.area(rotated) + 1, (word, rotated))
    require(terminal["image_area_gap"] == 2, terminal)
    return {
        "word": word,
        "cover": source["cover"],
        "rotated_word": rotated,
        "rotated_cover": rotated_cover,
        "primitive_dyck_prefix": a,
        "nonnegative_suffix": q,
        "first_return_k": k,
        "suffix_first_return_h": h,
        "suffix_height": suffix_height,
        "source_area": left["area"],
        "rotated_area": right["area"],
        "source_promoted_area": left["image_area"],
        "rotated_promoted_area": right["image_area"],
        "source_cover_promoted_area": left_cover["image_area"],
        "rotated_cover_promoted_area": right_cover["image_area"],
        "lower_area_delta": lower_delta,
        "promoted_lower_area_delta": promoted_lower_delta,
        "promoted_cover_area_delta": promoted_cover_delta,
        "terminal_promoted_area_gap": terminal["image_area_gap"],
    }


def defect_area_record(word: str, promotions: dict[str, dict] | None = None) -> dict | None:
    """Area transport of the Round 36 defect involution in either direction."""
    source = rd.cutting_record(word, promotions)
    if source is None:
        return None
    pair = di.cutting_involution(word, promotions)
    require(pair is not None, word)
    image = pair["image"]
    target = rd.cutting_record(image, promotions)
    require(target is not None, pair)
    promotions = promotions or {}
    left = promotions.get(word) or pc.promotion_record(word)
    right = promotions.get(image) or pc.promotion_record(image)
    left_cover = (promotions.get(source["cover"])
                  or pc.promotion_record(source["cover"]))
    right_cover = (promotions.get(target["cover"])
                   or pc.promotion_record(target["cover"]))
    lower_delta = pc.area(image) - pc.area(word)
    promoted_lower_delta = right["image_area"] - left["image_area"]
    promoted_cover_delta = right_cover["image_area"] - left_cover["image_area"]
    n = len(word) // 2
    t = pair["return_parameter_t"]
    if pair["direction"] == "finite_to_no_return":
        finite_k = source["first_return_k"]
        sign = 1
        require(source["suffix_first_return_h"] == t, pair)
    else:
        finite_k = target["first_return_k"]
        sign = -1
        require(target["suffix_first_return_h"] == t
                and source["first_return_k"] == t, pair)
    tail_semilength = n - finite_k - t
    require(tail_semilength >= 0, (word, image, finite_k, t, n))
    expected_lower = sign * (2 * tail_semilength + 1)
    expected_promoted_lower = sign * 2 * (n - 2 * t + 1)
    expected_promoted_cover = sign
    require(lower_delta == expected_lower, (word, image, lower_delta, expected_lower))
    require(promoted_lower_delta == expected_promoted_lower,
            (word, image, promoted_lower_delta, expected_promoted_lower))
    require(promoted_cover_delta == expected_promoted_cover,
            (word, image, promoted_cover_delta, expected_promoted_cover))
    return {
        "word": word,
        "cover": source["cover"],
        "image": image,
        "image_cover": target["cover"],
        "direction": pair["direction"],
        "finite_side_first_return_k": finite_k,
        "return_parameter_t": t,
        "finite_side_tail_semilength_u": tail_semilength,
        "source_area": left["area"],
        "image_area": right["area"],
        "source_promoted_area": left["image_area"],
        "image_promoted_area": right["image_area"],
        "source_cover_promoted_area": left_cover["image_area"],
        "image_cover_promoted_area": right_cover["image_area"],
        "lower_area_delta": lower_delta,
        "promoted_lower_area_delta": promoted_lower_delta,
        "promoted_cover_area_delta": promoted_cover_delta,
        "defect_magnitude_sum": pair["defect_magnitude_sum"],
    }


def digest_update(digest: "hashlib._Hash", record: dict) -> None:
    digest.update(json.dumps(record, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def integer_counter(counter: collections.Counter) -> dict[str, int]:
    return {str(key): counter[key] for key in sorted(counter)}


def verify_area_transport(max_n: int = 8) -> dict[str, list[dict]]:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    rotation_reports = []
    defect_reports = []
    for n in range(1, max_n + 1):
        path_list = pc.paths(n)
        promotions = {word: pc.promotion_record(word) for word in path_list}
        rotation_digest = hashlib.sha256()
        inverse_digest = hashlib.sha256()
        defect_digest = hashlib.sha256()
        rotated_images = set()
        terminal_images = set()
        finite = no_return = 0
        lower_distribution = collections.Counter()
        promoted_lower_distribution = collections.Counter()
        promoted_cover_distribution = collections.Counter()
        defect_lower_distribution = collections.Counter()
        defect_promoted_lower_distribution = collections.Counter()
        defect_cover_distribution = collections.Counter()
        defect_finite = defect_no_return = 0

        for word in path_list:
            source = rd.cutting_record(word, promotions)
            if source is not None:
                record = rotation_record(word, promotions)
                require(record is not None, word)
                rotated = record["rotated_word"]
                require(rotated not in rotated_images, (word, rotated))
                rotated_images.add(rotated)
                if record["suffix_first_return_h"] is None:
                    no_return += 1
                else:
                    finite += 1
                lower_distribution[record["lower_area_delta"]] += 1
                promoted_lower_distribution[record["promoted_lower_area_delta"]] += 1
                promoted_cover_distribution[record["promoted_cover_area_delta"]] += 1
                digest_update(rotation_digest, record)

                area_record = defect_area_record(word, promotions)
                require(area_record is not None, word)
                if area_record["direction"] == "finite_to_no_return":
                    defect_finite += 1
                else:
                    defect_no_return += 1
                defect_lower_distribution[area_record["lower_area_delta"]] += 1
                defect_promoted_lower_distribution[
                    area_record["promoted_lower_area_delta"]] += 1
                defect_cover_distribution[area_record["promoted_cover_area_delta"]] += 1
                digest_update(defect_digest, area_record)

            if word.endswith("E"):
                inverse = terminal_record(word, promotions)
                if inverse is not None:
                    require(word not in terminal_images, word)
                    terminal_images.add(word)
                    digest_update(inverse_digest, inverse)

        expected = rd.cutting_count(n)
        require(rotated_images == terminal_images, (n, "rotation image mismatch"))
        require(len(rotated_images) == finite + no_return == expected, n)
        require(defect_finite == defect_no_return
                and defect_finite + defect_no_return == expected, n)
        require(set(defect_cover_distribution) <= {1, -1}, defect_cover_distribution)
        require(defect_cover_distribution[1] == defect_finite
                and defect_cover_distribution[-1] == defect_no_return,
                defect_cover_distribution)
        rotation_reports.append({
            "n": n,
            "paths_checked": len(path_list),
            "cutting_valleys_checked": expected,
            "nonpreserved_terminal_edges_checked": len(terminal_images),
            "unique_rotated_words": len(rotated_images),
            "inverse_decompositions_checked": len(terminal_images),
            "rotation_image_set_equals_nonpreserved_terminals": True,
            "finite_return_suffixes": finite,
            "no_return_suffixes": no_return,
            "lower_area_delta_distribution": integer_counter(lower_distribution),
            "promoted_lower_area_delta_distribution": integer_counter(
                promoted_lower_distribution),
            "promoted_cover_area_delta_distribution": integer_counter(
                promoted_cover_distribution),
            "rotation_rows_sha256": rotation_digest.hexdigest(),
            "inverse_rotation_rows_sha256": inverse_digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
        defect_reports.append({
            "n": n,
            "paths_checked": len(path_list),
            "directed_defect_edges_checked": defect_finite + defect_no_return,
            "finite_to_no_return_edges_checked": defect_finite,
            "no_return_to_finite_edges_checked": defect_no_return,
            "lower_area_delta_distribution": integer_counter(defect_lower_distribution),
            "promoted_lower_area_delta_distribution": integer_counter(
                defect_promoted_lower_distribution),
            "promoted_cover_area_delta_distribution": integer_counter(
                defect_cover_distribution),
            "unit_promoted_cover_transport_checked": defect_finite + defect_no_return,
            "defect_area_rows_sha256": defect_digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    if max_n == 8:
        require(sum(row["paths_checked"] for row in rotation_reports) == 17576,
                rotation_reports)
        require(sum(row["cutting_valleys_checked"] for row in rotation_reports) == 8162,
                rotation_reports)
        require(sum(row["nonpreserved_terminal_edges_checked"]
                    for row in rotation_reports) == 8162, rotation_reports)
        require(sum(row["directed_defect_edges_checked"]
                    for row in defect_reports) == 8162, defect_reports)
        require(sum(row["unit_promoted_cover_transport_checked"]
                    for row in defect_reports) == 8162, defect_reports)
    return {"rotation": rotation_reports, "defect_area": defect_reports}


def representative_examples() -> dict:
    no_return = rotation_record("NENN")
    require(no_return is not None, "NENN rotation missing")
    require((no_return["rotated_word"], no_return["lower_area_delta"],
             no_return["promoted_lower_area_delta"],
             no_return["promoted_cover_area_delta"]) == ("NNNE", 2, -1, 3), no_return)
    require((no_return["source_promoted_area"], no_return["rotated_promoted_area"],
             no_return["source_cover_promoted_area"],
             no_return["rotated_cover_promoted_area"]) == (3, 2, 1, 4), no_return)
    finite = rotation_record("NNEENENE")
    require(finite is not None
            and (finite["rotated_word"], finite["lower_area_delta"],
                 finite["promoted_lower_area_delta"],
                 finite["promoted_cover_area_delta"])
            == ("NENENNEE", 0, 2, 5), finite)
    defect = defect_area_record("NENE")
    require(defect is not None
            and (defect["image"], defect["lower_area_delta"],
                 defect["promoted_lower_area_delta"],
                 defect["promoted_cover_area_delta"]) == ("NENN", 1, 2, 1), defect)
    reverse = defect_area_record("NENN")
    require(reverse is not None
            and (reverse["image"], reverse["lower_area_delta"],
                 reverse["promoted_lower_area_delta"],
                 reverse["promoted_cover_area_delta"]) == ("NENE", -1, -2, -1), reverse)
    return {
        "rotation_no_return": no_return,
        "rotation_finite_return": finite,
        "defect_involution_finite_to_no_return": defect,
        "defect_involution_no_return_to_finite": reverse,
        "promotion_area_field_counterexample": {
            "word": "NENN",
            "rotated_word": "NNNE",
            "ordinary_lower_area_delta": 2,
            "promoted_lower_area_delta": -1,
            "old_equal_delta_claim_refuted": True,
            "correct_promotion_field": "image_area",
            "incorrectly_used_field": "area",
        },
    }


def build_analysis(max_n: int = 8) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    for n in range(1, 81):
        expected = rd.expected_counts(n)
        require(expected["cutting_valleys"] == rd.central(n) // 2 - rd.catalan(n - 1), n)
    regression = verify_area_transport(max_n)
    return {
        "metadata": {
            "witness_kind": "area-transport-round37-v1",
            "round": 37,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §42",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependencies": [
                "promotion_covers.py", "return_defects.py", "defect_involution.py",
            ],
            "closed_formulas_checked_through_order": 80,
            "general_results": [
                "AQ -> QA bijects cutting valleys with nonpreserved terminal edges.",
                "The inverse split is at the last visit to the terminal height before the end.",
                "The ordinary lower area delta is k times the terminal height of Q.",
                "Promoted lower and cover area deltas have exact finite/no-return formulas.",
                "The defect involution has lower delta 2u+1, promoted lower delta 2(n-2t+1), and promoted cover delta 1 in the finite-to-no-return direction.",
            ],
            "cutting_to_nonpreserved_terminal_bijection_constructed": True,
            "nonpreserved_terminal_edges_included": True,
            "area_preservation_claimed": False,
            "promoted_lower_area_preserved": False,
            "unit_promoted_cover_transport_for_defect_involution": True,
            "unit_defect_valley_edge_bijection_constructed": False,
            "new_chains_added_to_official_family": 0,
            "chain_count_or_coverage_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
            "finite_regressions_are_not_general_proofs": True,
        },
        "rotation_regression": regression["rotation"],
        "defect_area_regression": regression["defect_area"],
        "representative_examples": representative_examples(),
    }


def verify_witness(path: str | Path) -> dict:
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "rotation_regression", "defect_area_regression",
        "representative_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "area-transport-round37-v1", metadata)
    require(saved == build_analysis(metadata.get("max_n")),
            "saved witness differs from deterministic reconstruction")
    rotations = saved["rotation_regression"]
    defects = saved["defect_area_regression"]
    return {
        "n_records": len(rotations),
        "paths_checked": sum(row["paths_checked"] for row in rotations),
        "cutting_valleys_checked": sum(row["cutting_valleys_checked"]
                                       for row in rotations),
        "nonpreserved_terminal_edges_checked": sum(
            row["nonpreserved_terminal_edges_checked"] for row in rotations),
        "directed_defect_edges_checked": sum(row["directed_defect_edges_checked"]
                                             for row in defects),
        "target_file_read": False,
        "cutting_to_nonpreserved_terminal_bijection_constructed": True,
        "area_preservation_claimed": False,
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
