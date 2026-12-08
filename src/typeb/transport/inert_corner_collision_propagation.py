#!/usr/bin/env python3
"""Round 197: arbitrary-area inert-corner collision propagation.

A common isolated ordinary corner adds the same two odd-zero rows and one even
 descent to two equal-signature decorated paths.  Nonconsecutive padding of the
area-four 00101 seed gives explicit collisions and a binomial lower bound in
every area at least four.  This is a construction, not a high-area census or a
partner proof.  No saved target or solver is read.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from typeb.rowmotion import global_strict_partition as strict
from typeb.transport import area_shape_descent_partner_obstruction as coordinates

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "inert-corner-collision-propagation.json"


class VerificationError(ValueError):
    """A decoration, path, signature, propagated pair, or witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def path_record(word: str) -> dict:
    actual = coordinates.path_record(word)
    return {"word": word, "area": actual["area"],
            "descent_positions": actual["descent_positions"]}


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    return strict.path_from_partition(n, partition)


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    return strict.root_filter_partition(n, word)


# INDEPENDENT COMMON START
DECORATION_SCAN_ORDERS = tuple(range(2, 8))
DECORATION_SCAN_MAX_AREA = 7
PADDING_REPLAY_ORDERS = tuple(range(5, 14))
PADDING_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(4, 21))
HIGH_ORDER_CASES = (
    (50, (4, 5, 6, 7, 12, 25)),
    (1000, (4, 5, 6, 7, 12, 25, 100)),
)
EXPECTED_DECORATION_SCAN_COUNT = 736
EXPECTED_PADDING_REPLAY_COUNT = 88


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def validate_support(n: int, support: tuple[int, ...]) -> tuple[int, ...]:
    validate_order(n)
    require(type(support) is tuple and support and
            list(support) == sorted(set(support)) and
            all(type(row) is int and 0 <= row < n for row in support),
            (n, support))
    return support


def maximal_runs(rows: tuple[int, ...]) -> list[tuple[int, int]]:
    rows = tuple(rows)
    require(rows and list(rows) == sorted(set(rows)) and
            all(type(row) is int and row >= 0 for row in rows), rows)
    result: list[tuple[int, int]] = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result


def run_successors(n: int, support: tuple[int, ...]) -> set[int]:
    """Rows immediately after nonterminal maximal runs of the support."""
    support = validate_support(n, support)
    result = set()
    for start, length in maximal_runs(support):
        end = start + length - 1
        if end < n - 1:
            result.add(end + 1)
    return result


def corner_word(n: int, support: tuple[int, ...]) -> str:
    """The one-corner loss word, uniformly written by maximal runs."""
    support = validate_support(n, support)
    pieces = []
    position = 0
    for number, (start, length) in enumerate(maximal_runs(support)):
        gap = start - position if number == 0 else start - position - 1
        require(gap >= 0, (n, support, start, position, gap))
        pieces.append("NE" * gap)
        terminal = start + length == n
        pieces.append("NN" + "EN" * (length - 1) + ("" if terminal else "EE"))
        position = start + length
    pieces.append("NE" * max(0, n - 1 - position))
    result = "".join(pieces)
    require(len(result) == 2 * n, (n, support, result))
    return result


def replace_en_with_ne(word: str, heavy_row: int) -> str:
    position = 2 * heavy_row + 2
    require(type(heavy_row) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN",
            (heavy_row, word, position, word[position:position + 2]))
    return word[:position] + "NE" + word[position + 2:]


def validate_decoration(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]
) -> tuple[tuple[int, ...], tuple[int, ...]]:
    support = validate_support(n, support)
    require(type(heavy_rows) is tuple and
            list(heavy_rows) == sorted(set(heavy_rows)) and
            set(heavy_rows) <= set(support), (n, support, heavy_rows))
    return support, heavy_rows


def decoration_losses(
        support: tuple[int, ...], heavy_rows: tuple[int, ...]) -> dict[int, int]:
    losses = {row: 1 for row in support}
    for row in heavy_rows:
        losses[row] += 1
    return losses


def decorated_partition(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]
) -> tuple[int, ...]:
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    losses = decoration_losses(support, heavy_rows)
    partition = list(staircase(n))
    for row, loss in losses.items():
        partition[row] -= loss
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition), (n, support, heavy_rows, partition))
    require(all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)),
            (n, support, heavy_rows, partition))
    area = len(support) + len(heavy_rows)
    require(sum(partition) == n * n - area, (n, support, heavy_rows, partition))
    return tuple(partition)


def decorated_word(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]) -> str:
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    decorated_partition(n, support, heavy_rows)
    word = corner_word(n, support)
    for row in heavy_rows:
        word = replace_en_with_ne(word, row)
    return word


def decorated_components(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]
) -> tuple[set[int], set[int]]:
    """Odd-zero rows Z and even descent positions E of a decoration."""
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    decorated_partition(n, support, heavy_rows)
    heavy = set(heavy_rows)
    zero = (set(support) - {row + 1 for row in heavy}) | run_successors(n, support)
    even = {2 * row + 2 for row in support
            if row < n - 1 and row not in heavy and row - 1 not in heavy}
    return zero, even


def signature_from_components(n: int, zero: set[int], even: set[int]) -> list[int]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return sorted(odd | set(even))


def decorated_signature(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...]) -> list[int]:
    zero, even = decorated_components(n, support, heavy_rows)
    return signature_from_components(n, zero, even)


def decorated_record(
        n: int, support: tuple[int, ...], heavy_rows: tuple[int, ...],
        check_strict_inverse: bool = True, include_partition: bool = True) -> dict:
    support, heavy_rows = validate_decoration(n, support, heavy_rows)
    partition = decorated_partition(n, support, heavy_rows)
    word = decorated_word(n, support, heavy_rows)
    actual = path_record(word)
    expected_area = len(support) + len(heavy_rows)
    require(actual["area"] == expected_area, (n, support, heavy_rows, actual))
    zero, even = decorated_components(n, support, heavy_rows)
    signature = signature_from_components(n, zero, even)
    require(actual["descent_positions"] == signature,
            (n, support, heavy_rows, actual, signature))
    if check_strict_inverse:
        require(path_from_partition(n, partition) == word,
                (n, support, heavy_rows, partition, word))
        require(root_filter_partition(n, word) == partition,
                (n, support, heavy_rows, partition, word))
    result = {
        "order": n, "support_rows": list(support), "heavy_rows": list(heavy_rows),
        "losses": [[row, loss] for row, loss in
                   sorted(decoration_losses(support, heavy_rows).items())],
        "area": expected_area, "word": word,
        "descent_positions": actual["descent_positions"],
        "odd_zero_rows": sorted(zero), "even_descent_positions": sorted(even),
        "strict_vector_validated": True,
        "strict_inverse_checked": check_strict_inverse,
    }
    if include_partition:
        result["strict_partition"] = list(partition)
    else:
        result["strict_partition_length"] = len(partition)
        result["strict_partition_size"] = sum(partition)
    return result


def isolated_nonterminal_row(
        n: int, supports: tuple[tuple[int, ...], ...], row: int) -> bool:
    """A nonterminal row at distance at least two from every support row."""
    validate_order(n)
    return (type(row) is int and 0 <= row < n - 1 and
            all(abs(row - existing) >= 2
                for support in supports for existing in support))


def propagate_decorated_pair(
        n: int,
        left: tuple[tuple[int, ...], tuple[int, ...]],
        right: tuple[tuple[int, ...], tuple[int, ...]],
        row: int, check_strict_inverse: bool = True) -> dict:
    """Add one common ordinary isolated corner to an existing equal-key pair."""
    first = decorated_record(n, *left, check_strict_inverse)
    second = decorated_record(n, *right, check_strict_inverse)
    require(first["word"] != second["word"] and
            first["descent_positions"] == second["descent_positions"] and
            first["area"] == second["area"], (n, left, right))
    require(isolated_nonterminal_row(n, (left[0], right[0]), row),
            (n, left, right, row, "not isolated"))
    new_left = (tuple(sorted(left[0] + (row,))), left[1])
    new_right = (tuple(sorted(right[0] + (row,))), right[1])
    augmented_first = decorated_record(n, *new_left, check_strict_inverse)
    augmented_second = decorated_record(n, *new_right, check_strict_inverse)
    require(augmented_first["word"] != augmented_second["word"] and
            augmented_first["descent_positions"] ==
            augmented_second["descent_positions"] and
            augmented_first["area"] == first["area"] + 1 ==
            augmented_second["area"], (n, row, left, right))
    for old, new in ((first, augmented_first), (second, augmented_second)):
        require(set(new["odd_zero_rows"]) - set(old["odd_zero_rows"]) ==
                {row, row + 1}, (n, row, old, new))
        require(set(new["even_descent_positions"]) -
                set(old["even_descent_positions"]) == {2 * row + 2},
                (n, row, old, new))
    return {
        "order": n, "added_row": row, "old_area": first["area"],
        "new_area": augmented_first["area"],
        "old_descent_positions": first["descent_positions"],
        "new_descent_positions": augmented_first["descent_positions"],
        "first": augmented_first, "second": augmented_second,
        "strictly_legal_augmentation_checked": True,
    }


def padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-7} of the requested size."""
    validate_order(n, 5)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 6))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def padding_bound(n: int, area: int) -> int:
    """The proved number of distinct constructed keys in the stated range."""
    validate_order(n, 1)
    require(type(area) is int and area >= 4, (n, area))
    if n < 2 * area - 3:
        return 0
    added = area - 4
    return math.comb(n - area - 1, added)


def canonical_padding_rows(area: int) -> tuple[int, ...]:
    require(type(area) is int and area >= 4, area)
    return tuple(range(0, 2 * (area - 4), 2))


def padding_pair(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    """The two explicit paddings of the area-four 00101 collision."""
    validate_order(n, 5)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 7 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))
    i = n - 5
    left_support = tuple(sorted(padding_rows + (i, i + 1, i + 2)))
    right_support = tuple(sorted(padding_rows + (i, n - 2, n - 1)))
    first = decorated_record(n, left_support, (i + 1,), check_strict_inverse,
                             include_partition)
    second = decorated_record(n, right_support, (n - 2,), check_strict_inverse,
                              include_partition)
    area = 4 + len(padding_rows)
    require(first["word"] != second["word"] and
            first["area"] == second["area"] == area and
            first["descent_positions"] == second["descent_positions"],
            (n, padding_rows, first, second))
    zero = (set(padding_rows) | {row + 1 for row in padding_rows} |
            {n - 5, n - 4, n - 2})
    even = {2 * row + 2 for row in padding_rows} | {2 * n - 8}
    signature = signature_from_components(n, zero, even)
    for member in (first, second):
        require(set(member["odd_zero_rows"]) == zero and
                set(member["even_descent_positions"]) == even and
                member["descent_positions"] == signature,
                (n, padding_rows, member, zero, even))
        member["reading"] = "adjacent_core" if member is first else "terminal_core"
    return {
        "order": n, "area": area, "added_corner_count": len(padding_rows),
        "padding_rows": list(padding_rows),
        "core_index_i": i, "seed_code": "00101",
        "first": first, "second": second,
        "common_odd_zero_rows": sorted(zero),
        "common_even_descent_positions": sorted(even),
        "constructed_collision_key": {
            "descent_positions": signature,
            "words": sorted((first["word"], second["word"])),
            "constructed_pair_size": 2,
            "actual_global_fiber_size_claimed": False,
        },
        "constructed_pair_not_an_exhaustive_fiber_classification": True,
    }


def decoration_scan() -> dict:
    """Every legal decoration in a small parameter box, not a full path census."""
    records = []
    for n in DECORATION_SCAN_ORDERS:
        for mask in range(1, 1 << n):
            support = tuple(row for row in range(n) if mask & (1 << row))
            for heavy_mask in range(1 << len(support)):
                heavy = tuple(support[index] for index in range(len(support))
                              if heavy_mask & (1 << index))
                if len(support) + len(heavy) > DECORATION_SCAN_MAX_AREA:
                    continue
                try:
                    decorated_partition(n, support, heavy)
                except VerificationError:
                    continue
                records.append(decorated_record(n, support, heavy, True, True))
    records.sort(key=lambda row: (row["order"], row["support_rows"], row["heavy_rows"]))
    require(len(records) == EXPECTED_DECORATION_SCAN_COUNT, len(records))
    cells = {}
    for row in records:
        key = (row["order"], row["area"])
        cells[key] = cells.get(key, 0) + 1
    return {
        "orders": list(DECORATION_SCAN_ORDERS),
        "maximum_area": DECORATION_SCAN_MAX_AREA,
        "legal_decoration_count": len(records),
        "cell_counts": [{"order": n, "area": area, "count": count}
                        for (n, area), count in sorted(cells.items())],
        "records": records,
        "all_words_match_strict_partition_inverse": True,
        "all_signatures_match_complete_parity_formula": True,
        "complete_for_stated_decoration_parameter_box_only": True,
        "not_a_complete_shifted_ballot_path_census": True,
    }


def padding_replays() -> list[dict]:
    pairs = []
    for n in PADDING_REPLAY_ORDERS:
        for added in range(PADDING_REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in padding_choices(n, added):
                pairs.append(padding_pair(n, choice, True, True))
    require(len(pairs) == EXPECTED_PADDING_REPLAY_COUNT, len(pairs))
    cells = {}
    for pair in pairs:
        cells.setdefault((pair["order"], pair["area"]), []).append(pair)
    for (n, area), cell in cells.items():
        signatures = {tuple(pair["constructed_collision_key"]["descent_positions"])
                      for pair in cell}
        require(len(signatures) == len(cell) == padding_bound(n, area),
                (n, area, len(signatures), len(cell), padding_bound(n, area)))
    return pairs


def minimal_area_replays() -> list[dict]:
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 3
        pair = padding_pair(n, canonical_padding_rows(area), True, True)
        pair["minimal_order_for_this_general_construction"] = True
        result.append(pair)
    return result


def high_order_replays() -> list[dict]:
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            pair = padding_pair(n, canonical_padding_rows(area), False, False)
            pair["arithmetic_padding_bound"] = padding_bound(n, area)
            pair["full_area_fiber_enumerated"] = False
            pair["strict_partition_inverse_replayed"] = False
            result.append(pair)
    return result


def low_order_consistency_checks() -> list[dict]:
    """Compare the new lower bound with old exact formulas, never replacing them."""
    rows = []
    for n in range(5, 21):
        bound = padding_bound(n, 4)
        rows.append({"area": 4, "order": n, "constructed_lower_bound": bound,
                     "proved_exact_collision_class_count": 1,
                     "exact_minus_constructed_bound": 1 - bound})
    for n in range(7, 21):
        exact = 2 * n - 8
        bound = padding_bound(n, 5)
        require(exact - bound == n - 2, (n, exact, bound))
        rows.append({"area": 5, "order": n, "constructed_lower_bound": bound,
                     "proved_exact_collision_class_count": exact,
                     "exact_minus_constructed_bound": exact - bound})
    for n in range(9, 21):
        exact = (3 * n * n - 25 * n + 44) // 2
        bound = padding_bound(n, 6)
        require(exact - bound == (n - 6) * (n + 1), (n, exact, bound))
        rows.append({"area": 6, "order": n, "constructed_lower_bound": bound,
                     "proved_exact_collision_class_count": exact,
                     "exact_minus_constructed_bound": exact - bound})
    require(all(row["constructed_lower_bound"] <=
                row["proved_exact_collision_class_count"] and
                row["exact_minus_constructed_bound"] >= 0 for row in rows), rows)
    require(len(rows) == 42, len(rows))
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "decoration_loss_vector": "beta_r=1_R(r)+1_A(r); area=|R|+|A|",
        "odd_zero_formula": "Z=(R minus (A+1)) union successors_n(R)",
        "even_descent_formula": (
            "E={2r+2 : r in R, r<n-1, r notin A, r-1 notin A}; "
            "equivalently ordinary rows are R minus (A union (A+1))"
        ),
        "complete_descent_formula": (
            "DesT = odd positions {1,3,...,2n-1} except {2z+1:z in Z}, union E"
        ),
        "single_corner_propagation": (
            "For an equal-signature pair, a common legally augmentable nonterminal row "
            "at distance at least two from both supports adds {r,r+1} to both Z sets, "
            "adds 2r+2 to both E sets, preserves equality, and increases area by one"
        ),
        "padding_seed": "the area-four 00101 pair at i=n-5, distances 1 and 3",
        "padding_choices": "nonconsecutive subsets F of {0,...,n-7} of size m",
        "padded_common_zero_formula": (
            "Z(F)=F union (F+1) union {n-5,n-4,n-2}"
        ),
        "padded_common_even_formula": "E(F)={2r+2:r in F} union {2n-8}",
        "constructed_collision_key_lower_bound": (
            "c_a(n) >= binomial(n-a-1,a-4) for every a>=4 and n>=2a-3"
        ),
        "key_deficit_lower_bound": (
            "P_a(n)-K_a(n) >= binomial(n-a-1,a-4) in the same range"
        ),
        "fixed_order_area_band": (
            "at order n, the construction hits every integer area 4<=a<=floor((n+3)/2)"
        ),
        "different_padding_rows_give_different_keys": True,
        "constructed_fibers_are_not_claimed_to_be_binary": True,
        "old_area_four_exact_count_replaced": False,
        "old_area_five_exact_count_replaced": False,
        "old_area_six_exact_count_replaced": False,
        "area_six_exact_minus_bound": "(n-6)(n+1) for n>=9",
        "area_seven_or_higher_complete_classification_claimed": False,
        "outside_stated_range_injective_claimed": False,
        "global_key_injective_claimed": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 197, "section": 203, "date": "2026-12-08",
        "title": "Arbitrary-area inert-corner collision propagation and padding bound",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "maximal-run support calculus, even-heavy corner decorations, common "
            "isolated-corner augmentation, and nonconsecutive-subset stars and bars"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "packaging_deferred_until_after_round_205": True,
    }


def build_analysis() -> dict:
    scan = decoration_scan()
    padding = padding_replays()
    minimal = minimal_area_replays()
    high = high_order_replays()
    consistency = low_order_consistency_checks()
    theorem = arbitrary_order_theorem()
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": theorem,
        "decoration_parameter_scan": scan,
        "nonconsecutive_padding_replays": padding,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "old_exact_formula_consistency": consistency,
        "summary": {
            "decoration_records": len(scan["records"]),
            "decoration_strict_inverses_checked": len(scan["records"]),
            "padding_pairs": len(padding),
            "minimal_order_area_pairs": len(minimal),
            "high_order_selected_pairs": len(high),
            "saved_constructed_pair_records_including_separate_replay_sections":
                len(padding) + len(minimal) + len(high),
            "low_order_consistency_rows": len(consistency),
            "high_order_full_fibers_enumerated": False,
            "arbitrary_area_collision_existence_proved": True,
            "arbitrary_area_collision_lower_bound_proved": True,
            "area_seven_classified": False,
            "higher_area_complete_classification_claimed": False,
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "natural_area_partner_excluded": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
    }


# INDEPENDENT COMMON END


def write_new(result: dict, path: Path = DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), f"refuse to overwrite {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    result = json.loads(raw)
    require(raw == canonical_bytes(result), "witness is not canonical bytes")
    rebuilt = build_analysis()
    require(rebuilt == result, "witness differs from complete reconstruction")
    require(raw == canonical_bytes(rebuilt), "canonical replay differs")
    return {
        "status": "ok", "round": result["metadata"]["round"],
        "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": result["summary"],
    }


def main(argv: list[str] | None = None) -> int:
    if not __debug__:
        print("optimized mode is refused; use ordinary Python", file=sys.stderr)
        return 2
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    if args.verify:
        report = verify_witness(args.output or DEFAULT_WITNESS)
    else:
        result = build_analysis()
        output = args.output or DEFAULT_WITNESS
        write_new(result, output)
        report = {"status": "written", "bytes": output.stat().st_size,
                  "sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
                  "summary": result["summary"]}
    print(json.dumps(report, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
