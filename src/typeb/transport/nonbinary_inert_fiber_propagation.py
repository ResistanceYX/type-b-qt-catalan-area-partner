"""Round 198: inert propagation of nonbinary fibers and weighted key deficit.

The construction never reads a saved target.  It propagates the unique area-six
HHH triple by common isolated ordinary corners, separates the resulting keys
from the Round 197 binary keys, and weights every constructed key by its proved
minimum fiber cardinality.  Constructed triples are not full global fibers.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

from . import inert_corner_collision_propagation as base

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "nonbinary-inert-fiber-propagation.json"

TRIPLE_REPLAY_ORDERS = tuple(range(9, 18))
TRIPLE_REPLAY_MAX_ADDED_CORNERS = 4
MINIMAL_AREA_REPLAYS = tuple(range(6, 21))
HIGH_ORDER_CASES = (
    (50, (6, 7, 8, 12, 25)),
    (1000, (6, 7, 8, 12, 25, 100)),
)
AREA_SIX_CONSISTENCY_ORDERS = tuple(range(9, 21))
EXPECTED_TRIPLE_REPLAY_COUNT = 88
EXPECTED_MIXED_CELL_COUNT = 25
EXPECTED_MIXED_BINARY_KEY_COUNT = 530

VerificationError = base.VerificationError
require = base.require
canonical_bytes = base.canonical_bytes


def triple_padding_choices(n: int, added_count: int) -> list[tuple[int, ...]]:
    """Nonconsecutive subsets of {0,...,n-11} of the requested size."""
    base.validate_order(n, 9)
    require(type(added_count) is int and added_count >= 0, (n, added_count))
    candidates = range(max(0, n - 10))
    return [choice for choice in itertools.combinations(candidates, added_count)
            if all(right - left >= 2 for left, right in zip(choice, choice[1:]))]


def triple_bound(n: int, area: int) -> int:
    """Number of proved distinct HHH-padding keys in the stated range."""
    base.validate_order(n, 1)
    require(type(area) is int and area >= 6, (n, area))
    if n < 2 * area - 3:
        return 0
    return math.comb(n - area - 3, area - 6)


def canonical_triple_padding_rows(area: int) -> tuple[int, ...]:
    """The unique saturated padding at the minimum order n=2a-3."""
    require(type(area) is int and area >= 6, area)
    return tuple(range(0, 2 * (area - 6), 2))


def hhh_core_rows(n: int) -> tuple[tuple[int, int, int], tuple[int, int, int]]:
    """The three single rows and the three possible heavy rows."""
    base.validate_order(n, 9)
    return ((n - 9, n - 6, n - 3), (n - 8, n - 5, n - 2))


def hhh_components(
        n: int, padding_rows: tuple[int, ...]) -> tuple[set[int], set[int]]:
    """Common odd-zero rows and even descents after HHH padding."""
    base.validate_order(n, 9)
    padding = set(padding_rows)
    zero = (padding | {row + 1 for row in padding} |
            {n - 9, n - 8, n - 6, n - 5, n - 3, n - 2})
    even = ({2 * row + 2 for row in padding} |
            {2 * n - 16, 2 * n - 10, 2 * n - 4})
    return zero, even


def padding_triple(
        n: int, padding_rows: tuple[int, ...], check_strict_inverse: bool = True,
        include_partition: bool = True) -> dict:
    """The three explicit isolated-corner paddings of the area-six HHH triple."""
    base.validate_order(n, 9)
    require(type(padding_rows) is tuple and
            list(padding_rows) == sorted(set(padding_rows)) and
            all(type(row) is int and 0 <= row <= n - 11 for row in padding_rows) and
            all(right - left >= 2
                for left, right in zip(padding_rows, padding_rows[1:])),
            (n, padding_rows))
    singles, heavy_choices = hhh_core_rows(n)
    members = []
    for h in heavy_choices:
        support = tuple(sorted(padding_rows + (h, h + 1) + singles))
        member = base.decorated_record(n, support, (h,), check_strict_inverse,
                                       include_partition)
        member["reading"] = "two_one_three_singles"
        member["heavy_choice"] = h
        members.append(member)
    area = 6 + len(padding_rows)
    require(len({member["word"] for member in members}) == 3 and
            all(member["area"] == area for member in members) and
            len({tuple(member["descent_positions"]) for member in members}) == 1,
            (n, padding_rows, members))
    zero, even = hhh_components(n, padding_rows)
    signature = base.signature_from_components(n, zero, even)
    for member in members:
        require(set(member["odd_zero_rows"]) == zero and
                set(member["even_descent_positions"]) == even and
                member["descent_positions"] == signature,
                (n, padding_rows, member, zero, even))
    return {
        "order": n, "area": area, "added_corner_count": len(padding_rows),
        "padding_rows": list(padding_rows), "single_rows": list(singles),
        "heavy_choices": list(heavy_choices), "seed_code": "HHH",
        "members": members,
        "common_odd_zero_rows": sorted(zero),
        "common_even_descent_positions": sorted(even),
        "constructed_collision_key": {
            "descent_positions": signature,
            "words": sorted(member["word"] for member in members),
            "constructed_family_size": 3,
            "proved_actual_global_fiber_size_at_least": 3,
            "actual_global_fiber_size_claimed": False,
        },
        "constructed_triple_not_an_exhaustive_fiber_classification": True,
    }


def triple_padding_replays() -> list[dict]:
    """All stated small-order paddings, with strict diagram inverse checks."""
    triples = []
    for n in TRIPLE_REPLAY_ORDERS:
        for added in range(TRIPLE_REPLAY_MAX_ADDED_CORNERS + 1):
            for choice in triple_padding_choices(n, added):
                triples.append(padding_triple(n, choice, True, True))
    require(len(triples) == EXPECTED_TRIPLE_REPLAY_COUNT, len(triples))
    cells: dict[tuple[int, int], list[dict]] = {}
    for triple in triples:
        cells.setdefault((triple["order"], triple["area"]), []).append(triple)
    require(len(cells) == EXPECTED_MIXED_CELL_COUNT, len(cells))
    for (n, area), cell in cells.items():
        signatures = {tuple(triple["constructed_collision_key"]["descent_positions"])
                      for triple in cell}
        require(len(signatures) == len(cell) == triple_bound(n, area),
                (n, area, len(signatures), len(cell), triple_bound(n, area)))
        for triple in cell:
            even = triple["common_even_descent_positions"]
            padding_even = {2 * row + 2 for row in triple["padding_rows"]}
            require(set(even) - padding_even ==
                    {2 * n - 16, 2 * n - 10, 2 * n - 4} and
                    all(2 * row + 2 <= 2 * n - 20
                        for row in triple["padding_rows"]),
                    (n, area, triple["padding_rows"], even))
    return triples


def minimal_area_replays() -> list[dict]:
    """One minimum-order replay for every area from six through twenty."""
    result = []
    for area in MINIMAL_AREA_REPLAYS:
        n = 2 * area - 3
        triple = padding_triple(n, canonical_triple_padding_rows(area), True, True)
        require(triple["padding_rows"] == list(canonical_triple_padding_rows(area)) and
                len(triple_padding_choices(n, area - 6)) == 1 and
                triple_bound(n, area) == 1, (n, area))
        triple["minimal_order_for_this_general_construction"] = True
        result.append(triple)
    return result


def high_order_replays() -> list[dict]:
    """High-order arithmetic and word checks without full inverse enumeration."""
    result = []
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            triple = padding_triple(n, canonical_triple_padding_rows(area), False, False)
            triple["arithmetic_triple_bound"] = triple_bound(n, area)
            triple["full_area_fiber_enumerated"] = False
            triple["strict_partition_inverse_replayed"] = False
            result.append(triple)
    return result


def mixed_cell_separation(triples: list[dict]) -> list[dict]:
    """Replay both constructions in each common cell and compare complete keys."""
    cells: dict[tuple[int, int], list[dict]] = {}
    for triple in triples:
        cells.setdefault((triple["order"], triple["area"]), []).append(triple)
    rows = []
    total_binary = 0
    for (n, area), cell in sorted(cells.items()):
        binary_keys = set()
        for choice in base.padding_choices(n, area - 4):
            pair = base.padding_pair(n, choice, False, False)
            signature = tuple(pair["constructed_collision_key"]["descent_positions"])
            require(max(pair["common_even_descent_positions"]) == 2 * n - 8,
                    (n, area, choice, pair["common_even_descent_positions"]))
            binary_keys.add(signature)
        ternary_keys = {tuple(triple["constructed_collision_key"]["descent_positions"])
                        for triple in cell}
        require(all(max(triple["common_even_descent_positions"]) == 2 * n - 4
                    for triple in cell), (n, area))
        require(len(binary_keys) == base.padding_bound(n, area) and
                len(ternary_keys) == len(cell) == triple_bound(n, area) and
                binary_keys.isdisjoint(ternary_keys),
                (n, area, len(binary_keys), len(ternary_keys), len(cell)))
        total_binary += len(binary_keys)
        rows.append({
            "order": n, "area": area,
            "binary_constructed_key_count": len(binary_keys),
            "ternary_constructed_key_count": len(ternary_keys),
            "binary_maximum_even_descent": 2 * n - 8,
            "ternary_maximum_even_descent": 2 * n - 4,
            "constructed_key_sets_disjoint": True,
            "collision_key_lower_bound_in_cell": len(binary_keys) + len(ternary_keys),
            "cardinality_weighted_deficit_lower_bound_in_cell":
                len(binary_keys) + 2 * len(ternary_keys),
            "actual_full_fibers_enumerated": False,
        })
    require(total_binary == EXPECTED_MIXED_BINARY_KEY_COUNT, total_binary)
    return rows


def area_six_consistency_checks() -> list[dict]:
    """Compare new lower bounds with old exact area-six formulas, without replacement."""
    rows = []
    for n in AREA_SIX_CONSISTENCY_ORDERS:
        binary_constructed = base.padding_bound(n, 6)
        ternary_constructed = triple_bound(n, 6)
        exact_binary = (3 * n * n - 25 * n + 44) // 2
        require(ternary_constructed == 1 and
                exact_binary - binary_constructed == (n - 6) * (n + 1),
                (n, binary_constructed, ternary_constructed, exact_binary))
        rows.append({
            "order": n, "area": 6,
            "binary_constructed_key_lower_bound": binary_constructed,
            "ternary_constructed_key_lower_bound": ternary_constructed,
            "combined_collision_key_lower_bound": binary_constructed + 1,
            "combined_weighted_deficit_lower_bound": binary_constructed + 2,
            "proved_exact_binary_collision_class_count": exact_binary,
            "proved_exact_nonbinary_collision_class_count": 1,
            "proved_exact_collision_class_count": exact_binary + 1,
            "proved_exact_key_deficit": exact_binary + 2,
            "exact_collision_count_minus_new_bound": exact_binary - binary_constructed,
            "exact_deficit_minus_new_bound": exact_binary - binary_constructed,
            "old_exact_formulas_replaced": False,
        })
    return rows


def arbitrary_order_theorem() -> dict:
    return {
        "finite_family_inert_propagation": (
            "For any finite family of pairwise distinct legal even-heavy decorations "
            "with one common complete descent signature, every common legally "
            "augmentable nonterminal row at distance at least two from every support "
            "adds {r,r+1} to every Z set and 2r+2 to every E set; distinctness, "
            "signature equality and family cardinality persist, and every area rises by one"
        ),
        "independent_repetition": (
            "The augmentation can be repeated at pairwise nonadjacent rows isolated "
            "from the original cores; no saved target or actual fiber census is read"
        ),
        "hhh_seed": (
            "For n>=9, S={n-9,n-6,n-3}, h in {n-8,n-5,n-2}, "
            "R_h={h,h+1} union S and A={h} give the unique area-six HHH triple"
        ),
        "padding_choices": "nonconsecutive subsets F of {0,...,n-11} of size m",
        "padded_support": "R_h(F)=F union {h,h+1} union S; A={h}",
        "padded_common_zero_formula": (
            "Z_3(F)=F union (F+1) union "
            "{n-9,n-8,n-6,n-5,n-3,n-2}"
        ),
        "padded_common_even_formula": (
            "E_3(F)={2r+2:r in F} union {2n-16,2n-10,2n-4}"
        ),
        "ternary_constructed_key_bound": (
            "t_a(n)=binomial(n-a-3,a-6) for a>=6 and n>=2a-3; otherwise t_a(n)=0"
        ),
        "fixed_order_area_band": (
            "at order n>=9, the HHH construction hits every integer area "
            "6<=a<=floor((n+3)/2)"
        ),
        "minimum_order_unique_padding": (
            "at n=2a-3 the unique padding is F={0,2,4,...,2(a-6)-2}"
        ),
        "different_ternary_paddings_give_different_keys": (
            "padding even descents are at most 2n-20 while core even descents "
            "start at 2n-16, so E_3(F) recovers F"
        ),
        "binary_ternary_key_separation": (
            "Round 197 binary keys have max E_b=2n-8, whereas HHH ternary keys "
            "have max E_3=2n-4; their constructed key sets are disjoint"
        ),
        "collision_key_lower_bound": (
            "c_a(n)>=b_a(n)+t_a(n), where b_a(n)=binomial(n-a-1,a-4)"
        ),
        "at_least_ternary_key_lower_bound": "c_a^{(3+)}(n)>=t_a(n)",
        "cardinality_weighted_key_deficit": (
            "P_a(n)-K_a(n)=sum_kappa(f_kappa-1)>=b_a(n)+2t_a(n), "
            "because each binary constructed key contributes at least one and each "
            "disjoint ternary constructed key contributes at least two"
        ),
        "area_six_exact_minus_combined_bounds": "(n-6)(n+1) for n>=9",
        "constructed_fibers_are_not_claimed_to_be_exactly_ternary": True,
        "larger_actual_fibers_excluded": False,
        "area_seven_or_higher_complete_classification_claimed": False,
        "old_area_six_exact_formulas_replaced": False,
        "natural_area_partner_constructed_or_excluded": False,
    }


def metadata() -> dict:
    return {
        "round": 198, "section": 204, "date": "2026-12-08",
        "title": "Nonbinary inert-fiber propagation and cardinality-weighted key deficit",
        "fixed_key": "K(D)=(area(D),Des(T(D)))",
        "independent_structure_source": (
            "finite-family isolated-corner propagation, the HHH three-heavy-row "
            "interface, nonconsecutive-subset stars and bars, maximum even-descent "
            "key separation, and fiber-cardinality weighting"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
        "packaging_deferred_until_after_round_205": True,
    }


def build_analysis() -> dict:
    triples = triple_padding_replays()
    minimal = minimal_area_replays()
    high = high_order_replays()
    mixed = mixed_cell_separation(triples)
    consistency = area_six_consistency_checks()
    theorem = arbitrary_order_theorem()
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": theorem,
        "nonconsecutive_hhh_padding_replays": triples,
        "minimal_order_area_replays": minimal,
        "high_order_selected_replays": high,
        "mixed_binary_ternary_cell_separation": mixed,
        "old_area_six_exact_formula_consistency": consistency,
        "summary": {
            "hhh_padding_triples": len(triples),
            "hhh_padding_cells": len({(row["order"], row["area"]) for row in triples}),
            "minimal_order_area_triples": len(minimal),
            "high_order_selected_triples": len(high),
            "saved_constructed_triple_records_including_separate_replay_sections":
                len(triples) + len(minimal) + len(high),
            "saved_member_path_records_including_separate_replay_sections":
                3 * (len(triples) + len(minimal) + len(high)),
            "mixed_cells_checked": len(mixed),
            "mixed_binary_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] for row in mixed),
            "mixed_ternary_constructed_keys_checked":
                sum(row["ternary_constructed_key_count"] for row in mixed),
            "mixed_all_constructed_keys_checked":
                sum(row["binary_constructed_key_count"] +
                    row["ternary_constructed_key_count"] for row in mixed),
            "area_six_consistency_rows": len(consistency),
            "strict_inverse_checks_in_padding_and_minimal_sections":
                3 * (len(triples) + len(minimal)),
            "high_order_full_fibers_enumerated": False,
            "actual_fibers_claimed_exactly_ternary": False,
            "arbitrary_area_at_least_ternary_existence_proved": True,
            "arbitrary_area_weighted_deficit_lower_bound_proved": True,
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
