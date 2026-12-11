#!/usr/bin/env python3
"""Round 225: minimum-b depth and balanced-pair insertion laws.

Arbitrary-order results are proved in Section 231.  The complete U depth
recurrence and the general U/area marginal remain unproved.  Enumerations are
finite regression evidence only.  No saved q,t target or solver is used.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

from typeb.transport import oblomkov_astb_interface as ob
from typeb.transport import oblomkov_depth_marginal as depth_transport

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-min-coordinate-insertion.json"
ROUND = 225
SECTION = 231
FIRST_MINIMUM_ORDERS = tuple(range(1, 11))
GENERAL_INSERTION_ORDERS = tuple(range(1, 8))
MINIMUM_COORDINATE_ORDERS = tuple(range(1, 9))


class VerificationError(ValueError):
    """A coordinate, insertion, witness, or evidence-boundary check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload: object) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def update_digest(digest: "hashlib._Hash", payload: object) -> None:
    digest.update(canonical_bytes(payload))


def a_minus_term(value: int) -> int:
    return 1 - 2 * value if value <= 0 else 0


def crossing_count(b: tuple[int, ...], value: int, before: int) -> int:
    """Cross dinv_1 terms after inserting value at b-index ``before``."""
    require(type(before) is int and 0 <= before <= len(b), before)
    return (sum((old - value) in (0, 1) for old in b[:before])
            + sum((value - old) in (0, 1) for old in b[before:]))


def pair_insertion_certificate(word: str, cut: int, pair: str) -> dict:
    """Replay the general 01/10 insertion theorem at one path cut."""
    n = ob.validate_balanced_word(word)
    require(type(cut) is int and 0 <= cut <= 2 * n, cut)
    require(pair in ("01", "10"), pair)
    old_b = depth_transport.b_values(word)
    old_u = ob.statistics(word)["U"]
    heights = depth_transport.heights(word)
    before = word[:cut].count("1")
    value = heights[cut] + (1 if pair == "10" else 0)
    image = word[:cut] + pair + word[cut:]
    new_b = depth_transport.b_values(image)
    new_u = ob.statistics(image)["U"]
    crossings = crossing_count(old_b, value, before)
    expected_b = old_b[:before] + (value,) + old_b[before:]
    expected_delta = a_minus_term(value) + crossings
    require(new_b == expected_b, (word, cut, pair, new_b, expected_b))
    require(new_u - old_u == expected_delta,
            (word, cut, pair, new_u - old_u, expected_delta))
    require(depth_transport.depth(image) >= depth_transport.depth(word),
            (word, cut, pair))
    return {
        "word": word, "cut": cut, "pair": pair, "image": image,
        "depth": depth_transport.depth(word), "image_depth": depth_transport.depth(image),
        "before": before, "new_b": value, "crossings": crossings,
        "A_minus_increment": a_minus_term(value),
        "U": old_u, "image_U": new_u, "U_delta": new_u - old_u,
    }


def first_minimum_cut(word: str) -> int:
    heights = depth_transport.heights(word)
    return heights.index(min(heights))


def depth_coordinate_certificate(word: str) -> dict:
    b = depth_transport.b_values(word)
    depth = depth_transport.depth(word)
    require(depth == 1 - min(b), (word, depth, b))
    return {"word": word, "depth": depth, "minimum_b": min(b), "b": b}


def first_minimum_01_certificate(word: str) -> dict:
    """The injective depth-plus-one branch, including its unique minimum."""
    depth = depth_transport.depth(word)
    cut = first_minimum_cut(word)
    row = pair_insertion_certificate(word, cut, "01")
    image = row["image"]
    new_b = depth_transport.b_values(image)
    new_heights = depth_transport.heights(image)
    require(row["new_b"] == -depth, row)
    require(row["crossings"] == 0, row)
    require(row["image_depth"] == depth + 1, row)
    require(row["U_delta"] == 2 * depth + 1, row)
    require(new_b.count(-depth) == 1 and min(new_b) == -depth, row)
    require(new_heights.count(-depth - 1) == 1, row)
    # In the image the unique lowest cut is between the inserted 0 and 1.
    lowest = new_heights.index(min(new_heights))
    require(image[lowest - 1:lowest + 1] == "01", row)
    require(image[:lowest - 1] + image[lowest + 1:] == word, row)
    row["unique_image_minimum"] = True
    row["inverse_deletes_unique_lowest_01"] = True
    return row


def first_minimum_10_certificate(word: str) -> dict:
    """Exact reverse-insertion increment for depth r>=1."""
    depth = depth_transport.depth(word)
    require(depth >= 1, word)
    b = depth_transport.b_values(word)
    minimum = 1 - depth
    cut = first_minimum_cut(word)
    before = word[:cut].count("1")
    row = pair_insertion_certificate(word, cut, "10")
    minimum_count = sum(value == minimum for value in b)
    next_before = sum(value == minimum + 1 for value in b[:before])
    expected_crossings = minimum_count + next_before
    expected_delta = 2 * depth - 1 + expected_crossings
    require(row["new_b"] == minimum, row)
    require(row["image_depth"] == depth, row)
    require(row["crossings"] == expected_crossings, row)
    require(row["U_delta"] == expected_delta, row)
    require(row["U_delta"] >= 2 * depth, row)
    require((row["U_delta"] == 2 * depth) == (minimum_count == 1 and next_before == 0), row)
    row["old_minimum_count"] = minimum_count
    row["next_minimum_before_count"] = next_before
    row["exactly_target_even_shift"] = row["U_delta"] == 2 * depth
    return row


def even_shift_source_inverse_certificate(word: str) -> dict:
    """Delete the unique deepest 01 exactly on the even-shift source set."""
    row = first_minimum_10_certificate(word)
    require(row["exactly_target_even_shift"], word)
    depth = depth_transport.depth(word)
    cut = first_minimum_cut(word)
    require(word[cut - 1:cut + 1] == "01", (word, cut))
    previous = word[:cut - 1] + word[cut + 1:]
    if previous:
        require(depth_transport.depth(previous) == depth - 1, (word, previous))
        require(first_minimum_cut(previous) == cut - 1, (word, previous, cut))
        require(first_minimum_01_certificate(previous)["image"] == word, (word, previous))
    else:
        require((word, depth, cut) == ("01", 1, 1), (word, depth, cut))
    return {"word": word, "previous": previous, "cut": cut,
            "previous_depth": depth - 1, "round_trip": True}


def first_minimum_census(n: int) -> dict:
    records = hashlib.sha256()
    image_digest = hashlib.sha256()
    words = depth_transport.balanced_words(n)
    images = set()
    even_shift_sources = set()
    reverse_insertions = 0
    for word in words:
        coordinate = depth_coordinate_certificate(word)
        forward = first_minimum_01_certificate(word)
        require(forward["image"] not in images, (n, word, "collision"))
        images.add(forward["image"])
        compact = [word, coordinate["depth"], coordinate["minimum_b"],
                   forward["image"], forward["U_delta"]]
        if coordinate["depth"] >= 1:
            reverse = first_minimum_10_certificate(word)
            reverse_insertions += 1
            if reverse["exactly_target_even_shift"]:
                even_shift_sources.add(word)
                even_shift_source_inverse_certificate(word)
            compact.extend([reverse["image"], reverse["U_delta"], reverse["crossings"],
                            reverse["old_minimum_count"], reverse["next_minimum_before_count"]])
        update_digest(records, compact)
    previous_images = ({"01"} if n == 1 else {
        first_minimum_01_certificate(word)["image"]
        for word in depth_transport.balanced_words(n - 1)
    })
    require(even_shift_sources == previous_images,
            (n, even_shift_sources ^ previous_images))
    for image in sorted(images):
        update_digest(image_digest, image)
    require(len(images) == len(words), n)
    return {
        "order": n, "words": len(words), "injective_01_images": len(images),
        "reverse_10_words": reverse_insertions,
        "reverse_10_exactly_even_shift_words": len(even_shift_sources),
        "even_shift_sources_equal_previous_01_images": True,
        "records_sha256": records.hexdigest(), "sorted_01_images_sha256": image_digest.hexdigest(),
    }


def general_insertion_census(n: int) -> dict:
    digest = hashlib.sha256()
    operations = 0
    depth_nondecreasing = True
    for word in depth_transport.balanced_words(n):
        for cut in range(2 * n + 1):
            for pair in ("01", "10"):
                row = pair_insertion_certificate(word, cut, pair)
                operations += 1
                depth_nondecreasing &= row["image_depth"] >= row["depth"]
                update_digest(digest, [word, cut, pair, row["new_b"], row["before"],
                                       row["crossings"], row["U_delta"], row["image_depth"]])
    require(depth_nondecreasing, n)
    require(operations == 2 * (2 * n + 1) * len(depth_transport.balanced_words(n)), n)
    return {"order": n, "operations": operations,
            "all_coordinate_and_U_formulas_pass": True,
            "all_depths_nondecreasing": True, "records_sha256": digest.hexdigest()}


def minimum_coordinate_census(n: int) -> dict:
    digest = hashlib.sha256()
    operations = 0
    minimum_crossings = None
    for word in depth_transport.balanced_words(n):
        depth = depth_transport.depth(word)
        if depth < 1:
            continue
        b = depth_transport.b_values(word)
        minimum = 1 - depth
        heights = depth_transport.heights(word)
        for cut in range(2 * n + 1):
            for pair in ("01", "10"):
                value = heights[cut] + (1 if pair == "10" else 0)
                if value != minimum:
                    continue
                row = pair_insertion_certificate(word, cut, pair)
                operations += 1
                require(row["image_depth"] == depth, row)
                require(row["crossings"] >= 1, row)
                require(row["U_delta"] >= 2 * depth, row)
                minimum_crossings = (row["crossings"] if minimum_crossings is None
                                     else min(minimum_crossings, row["crossings"]))
                update_digest(digest, [word, cut, pair, row["crossings"], row["U_delta"]])
    require(operations > 0 and minimum_crossings == 1, (n, operations, minimum_crossings))
    return {"order": n, "minimum_coordinate_insertions": operations,
            "zero_crossing_cases": 0, "minimum_observed_crossings": minimum_crossings,
            "all_U_deltas_at_least_2r": True, "records_sha256": digest.hexdigest()}


def exact_examples() -> list[dict]:
    rows = []
    for word in ("1001", "101001", "0011", "0101"):
        forward = first_minimum_01_certificate(word)
        reverse = first_minimum_10_certificate(word)
        rows.append({
            "word": word, "depth": depth_transport.depth(word),
            "b": list(depth_transport.b_values(word)), "cut": first_minimum_cut(word),
            "insert_01": forward["image"], "01_delta": forward["U_delta"],
            "insert_10": reverse["image"], "10_delta": reverse["U_delta"],
            "10_crossings": reverse["crossings"],
            "10_exactly_even_shift": reverse["exactly_target_even_shift"],
        })
    expected = [("1001", 3, 3), ("101001", 3, 4), ("0011", 5, 4), ("0101", 3, 3)]
    require([(row["word"], row["01_delta"], row["10_delta"]) for row in rows] == expected, rows)
    return rows


def build_analysis() -> dict:
    first = [first_minimum_census(n) for n in FIRST_MINIMUM_ORDERS]
    general = [general_insertion_census(n) for n in GENERAL_INSERTION_ORDERS]
    minimum = [minimum_coordinate_census(n) for n in MINIMUM_COORDINATE_ORDERS]
    return {
        "metadata": {
            "witness_kind": "oblomkov-min-coordinate-insertion-round225-v1",
            "round": ROUND, "section": SECTION, "date": "2026-12-11",
            "title": "Oblomkov depth as minimum b and exact balanced-pair insertion laws",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "natural_area_partner_constructed": False, "original_problem_solved": False,
            "general_marginal_theorem_proved": False, "U_depth_recurrence_proved": False,
        },
        "arbitrary_order_results": {
            "depth_formula": "r(w)=1-min_i b_i for every nonempty balanced word",
            "pair_insertion_b": "At a cut of height h with k preceding ones, 01 inserts b=h and 10 inserts b=h+1 at position k+1; every old b is unchanged.",
            "pair_insertion_U": "Delta U=(1-2c if c<=0 else 0)+C_k(b,c), with C_k the displayed old/new dinv_1 crossing count.",
            "pair_insertion_depth": "Every such insertion has depth at least the old depth; hence a single insertion cannot realize the depth-lowering source branch.",
            "first_minimum_01": "F is injective, has a unique lowest image cut, raises depth r to r+1, and adds exactly 2r+1=2(r+1)-1 to U.",
            "minimum_coordinate_obstruction": "For r>=1, every insertion preserving old b and adding the old minimum b=1-r has at least one crossing and Delta U>=2r, never 2r-1.",
            "first_minimum_10": "For r>=1 and m=1-r, Delta U=(2r-1)+N_m+N_(m+1)^before; equality with 2r holds exactly when N_m=1 and N_(m+1)^before=0.",
            "even_shift_source_characterization": "The even-shift 10 sources are exactly the previous-order first-minimum 01 images: delete their unique deepest 01 at the first old minimum and apply F to recover them.",
            "proof_location": "文档/定理/Oblomkov最低坐标插入与递归障碍.md, Theorems 231.1--231.6",
        },
        "finite_first_minimum_censuses": first,
        "finite_general_pair_insertion_censuses": general,
        "finite_minimum_coordinate_censuses": minimum,
        "exact_examples": exact_examples(),
        "evidence_summary": {
            "first_minimum_orders": list(FIRST_MINIMUM_ORDERS),
            "first_minimum_words": sum(row["words"] for row in first),
            "first_minimum_injective_images": sum(row["injective_01_images"] for row in first),
            "general_insertion_orders": list(GENERAL_INSERTION_ORDERS),
            "general_insertion_operations": sum(row["operations"] for row in general),
            "minimum_coordinate_orders": list(MINIMUM_COORDINATE_ORDERS),
            "minimum_coordinate_insertions": sum(row["minimum_coordinate_insertions"] for row in minimum),
            "zero_crossing_minimum_coordinate_cases": 0,
            "finite_computation_is_not_general_proof": True,
            "general_U_depth_recurrence_remains_unproved": True,
            "general_marginal_remains_unresolved": True,
        },
        "scope_boundary": "Only the stated pair-insertion class is excluded for the missing shifts. Other rotations, deletions, splice maps, global generating-function arguments, and weight-preserving bijections remain open. No natural area partner, second exponent, general marginal, complete target decomposition, or original-problem solution is claimed.",
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), (str(path), "refuse to overwrite"))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), (str(path), "noncanonical bytes"))
    require(result == build_analysis(), (str(path), "content mismatch"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness()
        print(f"verified {DEFAULT_WITNESS}", file=sys.stderr)
        return
    result = build_analysis()
    if args.write:
        write_new(result)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
