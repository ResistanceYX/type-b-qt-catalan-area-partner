#!/usr/bin/env python3
"""Round 191: completeness boundary of the (area, full descent set) key.

The NE suspension preserves area and shifts descents by two after adding one.
Three exact order-five collisions therefore propagate to every higher order.
Areas zero, one and two, conversely, have injective descent signatures by
explicit arbitrary-order formulas.  This is not a partner-exclusion theorem.

No saved target or solver is read.  Finite censuses only certify their stated
orders; arbitrary-order assertions use the suspension and signature proofs.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
import hashlib
import json
import math
import sys
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import global_strict_partition as strict
from typeb.transport import area_shape_partner_obstruction as area_two
from typeb.transport import area_shape_descent_partner_obstruction as coordinates

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "area-descent-set-completeness.json"
EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (20, 50)
COLLISION_REPLAY_ORDERS = tuple(range(5, 13)) + (20, 50, 1000)

BASE_COLLISIONS = (
    {
        "id": "area_4",
        "area": 4,
        "base_descent_positions": [2, 5, 9],
        "base_words": ["NNENNEEENE", "NNEENENNNE"],
    },
    {
        "id": "area_5",
        "area": 5,
        "base_descent_positions": [2, 5],
        "base_words": ["NNENNEEENN", "NNEENENNNN"],
    },
    {
        "id": "area_8",
        "area": 8,
        "base_descent_positions": [3, 6],
        "base_words": ["NNNENNEEEE", "NNNEENENNN"],
    },
)

EXPECTED_CENSUS = {
    1: (2, 2, 0, 0, 1),
    2: (6, 6, 0, 0, 1),
    3: (20, 20, 0, 0, 1),
    4: (70, 70, 0, 0, 1),
    5: (252, 249, 3, 6, 2),
    6: (924, 900, 24, 48, 2),
}


class VerificationError(ValueError):
    """A path, signature, suspension, collision, census, or witness failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def odd_positions(first: int, last: int) -> list[int]:
    """Return O(first,last), the odd positions in the inclusive interval."""
    require(type(first) is int and type(last) is int, (first, last))
    require(first % 2 == 1, (first, last, "first is not odd"))
    return list(range(first, last + 1, 2)) if first <= last else []


def path_record(word: str) -> dict:
    actual = coordinates.path_record(word)
    return {
        "word": actual["word"],
        "area": actual["area"],
        "descent_positions": actual["descent_positions"],
    }


def suspension_coordinates(word: str) -> dict:
    """Check NE suspension on a path, including its strict-partition formula."""
    before = path_record(word)
    n = len(word) // 2
    lifted_word = "NE" + word
    after = path_record(lifted_word)
    expected_descents = [1] + [position + 2
                               for position in before["descent_positions"]]
    require(after["area"] == before["area"], (word, before, after))
    require(after["descent_positions"] == expected_descents,
            (word, before, after, expected_descents))
    mu = strict.root_filter_partition(n, word)
    lifted_mu = strict.root_filter_partition(n + 1, lifted_word)
    require(lifted_mu == (2 * n + 1,) + mu, (word, mu, lifted_mu))
    require((n + 1) ** 2 - sum(lifted_mu) == before["area"], word)
    return {
        "word": word,
        "lifted_word": lifted_word,
        "area": before["area"],
        "descent_positions_before": before["descent_positions"],
        "descent_positions_after": after["descent_positions"],
        "strict_partition_prepend_checked": True,
    }


def area_one_a_signature(n: int, j: int) -> list[int]:
    validate_order(n)
    require(type(j) is int and 0 <= j <= n - 2, (n, j))
    return sorted(odd_positions(1, 2 * j - 1) + [2 * j + 2] +
                  odd_positions(2 * j + 5, 2 * n - 1))


def area_one_b_signature(n: int) -> list[int]:
    validate_order(n)
    return odd_positions(1, 2 * n - 3)


def area_one_signature_records(n: int) -> list[dict]:
    """The complete area-one family, with descent-only inverse certificates."""
    validate_order(n)
    rows = []
    for j in range(n - 1):
        word = coordinates.area_one_a_word(n, j)
        signature = area_one_a_signature(n, j)
        actual = path_record(word)
        require((actual["area"], actual["descent_positions"]) == (1, signature),
                (n, j, actual, signature))
        even = [position for position in signature if position % 2 == 0]
        require(even == [2 * j + 2], (n, j, signature))
        rows.append({"family": "A", "index_j": j, **actual})
    word = coordinates.area_one_b_word(n)
    signature = area_one_b_signature(n)
    actual = path_record(word)
    require((actual["area"], actual["descent_positions"]) == (1, signature),
            (n, actual, signature))
    require(not [position for position in signature if position % 2 == 0], n)
    rows.append({"family": "B", "index_j": None, **actual})
    require(len({tuple(row["descent_positions"]) for row in rows}) == n, n)
    return rows


def area_two_signature(n: int, i: int, j: int) -> list[int]:
    """Unified double-corner signature; even descents recover (i,j)."""
    validate_order(n, 2)
    require(type(i) is int and type(j) is int and 0 <= i < j < n, (n, i, j))
    result = set(odd_positions(1, 2 * i - 1))
    result.add(2 * i + 2)
    result.update(odd_positions(2 * i + 5, 2 * j - 1))
    if j < n - 1:
        result.add(2 * j + 2)
    result.update(odd_positions(2 * j + 5, 2 * n - 1))
    return sorted(result)


def inverse_area_two_signature(n: int, signature: list[int]) -> tuple[int, int]:
    validate_order(n, 2)
    require(signature == sorted(set(signature)), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    require(len(even) in (1, 2), (n, signature, even))
    i = (even[0] - 2) // 2
    j = n - 1 if len(even) == 1 else (even[1] - 2) // 2
    require(0 <= i < j < n, (n, signature, i, j))
    require(area_two_signature(n, i, j) == signature, (n, signature, i, j))
    return i, j


def area_two_signature_records(n: int) -> list[dict]:
    validate_order(n, 2)
    rows = []
    for i in range(n - 1):
        for j in range(i + 1, n):
            word = area_two.double_corner_word(n, i, j)
            signature = area_two_signature(n, i, j)
            actual = path_record(word)
            require((actual["area"], actual["descent_positions"]) == (2, signature),
                    (n, i, j, actual, signature))
            require(inverse_area_two_signature(n, signature) == (i, j),
                    (n, i, j, signature))
            rows.append({"family": "double_corner", "index_i": i,
                         "index_j": j, **actual})
    require(len(rows) == math.comb(n, 2), n)
    require(len({tuple(row["descent_positions"]) for row in rows}) == len(rows), n)
    return rows



def area_zero_record(n: int) -> dict:
    """The unique zero-area path Z_n=(NE)^n."""
    validate_order(n)
    actual = path_record("NE" * n)
    expected = odd_positions(1, 2 * n - 1)
    require((actual["area"], actual["descent_positions"]) == (0, expected),
            (n, actual, expected))
    return actual


def low_area_signature_replay(n: int) -> dict:
    """Replay the proved area-zero/one/two formulas at one specified order."""
    validate_order(n)
    zero = [area_zero_record(n)]
    one = area_one_signature_records(n)
    two = area_two_signature_records(n) if n >= 2 else []
    for area, rows in ((0, zero), (1, one), (2, two)):
        require(all(row["area"] == area for row in rows), (n, area))
        require(len({tuple(row["descent_positions"]) for row in rows}) == len(rows),
                (n, area))
    # The finite path census independently confirms that these formulas exhaust
    # areas zero through two at orders one through six.  Exhaustion at arbitrary
    # order comes from the established zero/one/two-area classifications.
    if n <= EXHAUSTIVE_MAX_ORDER:
        actual = [path_record(word) for word in research.enumerate_paths(n)
                  if coordinates.path_record(word)["area"] <= 2]
        expected = sorted(zero + one + two, key=lambda row: row["word"])
        actual_coordinates = sorted(actual, key=lambda row: row["word"])
        expected_coordinates = [
            {key: value for key, value in row.items()
             if key not in {"family", "index_i", "index_j"}}
            for row in expected
        ]
        require(actual_coordinates == expected_coordinates,
                (n, actual_coordinates, expected_coordinates))
    return {
        "order": n,
        "area_zero": zero,
        "area_one": one,
        "area_two_double_corners": two,
        "counts_by_area": [1, n, math.comb(n, 2)],
        "descent_set_injective_within_each_displayed_area": True,
        "finite_formula_replay_not_arbitrary_order_discovery": True,
    }


def census_order(n: int) -> dict:
    """Exhaustively group all paths at order n by (area, full descent set)."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    records = [path_record(word) for word in sorted(research.enumerate_paths(n))]
    require(len(records) == math.comb(2 * n, n), n)
    fibers = defaultdict(list)
    for row in records:
        fibers[(row["area"], tuple(row["descent_positions"]))].append(row["word"])
    collisions = []
    for (area, descents), words in sorted(fibers.items()):
        if len(words) > 1:
            collisions.append({
                "area": area,
                "descent_positions": list(descents),
                "words": words,
                "fiber_size": len(words),
            })
    colliding_paths = sum(row["fiber_size"] for row in collisions)
    maximum = max((len(words) for words in fibers.values()), default=0)
    summary = (len(records), len(fibers), len(collisions), colliding_paths, maximum)
    require(summary == EXPECTED_CENSUS[n], (n, summary, EXPECTED_CENSUS[n]))
    require((not collisions) == (n <= 4), n)
    low_area_counts = [sum(row["area"] == area for row in records)
                       for area in range(3)]
    require(low_area_counts == [1, n, math.comb(n, 2)], (n, low_area_counts))
    return {
        "order": n,
        "paths_checked": len(records),
        "distinct_area_descent_set_keys": len(fibers),
        "collision_class_count": len(collisions),
        "colliding_path_count": colliding_paths,
        "maximum_fiber_size": maximum,
        "globally_injective_at_this_order": not collisions,
        "low_area_path_counts_area_0_1_2": low_area_counts,
        "collision_classes": collisions,
        "exhaustive_for_this_order_only": True,
    }


def expected_suspended_descents(base_descents: list[int], prefix_count: int) -> list[int]:
    require(type(prefix_count) is int and prefix_count >= 0, prefix_count)
    return sorted(odd_positions(1, 2 * prefix_count - 1)
                  + [position + 2 * prefix_count for position in base_descents])


def collision_propagation_record(base: dict, n: int) -> dict:
    """Replay one of the three proved collision families at order n>=5."""
    validate_order(n, 5)
    require(base in BASE_COLLISIONS, base)
    prefix_count = n - 5
    prefix = "NE" * prefix_count
    words = [prefix + word for word in base["base_words"]]
    records = [path_record(word) for word in words]
    expected = expected_suspended_descents(base["base_descent_positions"], prefix_count)
    require(len(set(words)) == 2, (n, base["id"], words))
    for row in records:
        require(row["area"] == base["area"], (n, base["id"], row))
        require(row["descent_positions"] == expected, (n, base["id"], row, expected))
    # For the base order, independently recover the exact exhaustive collision
    # list.  At higher orders no claim of exhaustiveness is made.
    if n == 5:
        census = census_order(5)
        actual = [
            {"area": row["area"], "descent_positions": row["descent_positions"],
             "words": row["words"], "fiber_size": row["fiber_size"]}
            for row in census["collision_classes"]
        ]
        expected_base = []
        for item in BASE_COLLISIONS:
            expected_base.append({
                "area": item["area"],
                "descent_positions": item["base_descent_positions"],
                "words": sorted(item["base_words"]),
                "fiber_size": 2,
            })
        require(actual == sorted(expected_base, key=lambda row: row["area"]),
                (actual, expected_base))
    return {
        "collision_id": base["id"],
        "order": n,
        "prefix_count": prefix_count,
        "area": base["area"],
        "descent_positions": expected,
        "words": words,
        "paths_are_distinct": True,
        "collision_verified": True,
        "higher_order_collision_class_count_not_asserted": n > 5,
    }



def metadata() -> dict:
    return {
        "round": 191,
        "section": 197,
        "date": "2026-12-07",
        "title": "Completeness boundary of the area and full-descent-set key",
        "fixed_key": "K(D)=(area(D),Des(T(D))), where Des is the complete descent-position set",
        "independent_structure_source": (
            "standard-tableau descent positions, NE suspension, and the established "
            "area-zero/one/two strict-diagram classifications"
        ),
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "descent_set_definition": (
            "For the two-row standard tableau read from the path word, i is a descent exactly when i "
            "is in the first row and i+1 is in the second; equivalently positions i,i+1 of the word are NE."
        ),
        "ne_suspension": (
            "For Sigma(D)=NE D in E_(n+1), area(Sigma(D))=area(D) and "
            "Des(Sigma(D))={1} union {d+2:d in Des(D)}.  On strict diagrams, "
            "mu(Sigma(D))=(2n+1,mu(D)); hence area is unchanged."
        ),
        "global_completeness_boundary": (
            "Exhaustive censuses show injectivity precisely at the checked orders one through four, while "
            "order five has exactly three collision classes, each of size two.  Suspending each base collision "
            "k=n-5 times proves noninjectivity for every n>=5.  No exact collision count is asserted above five."
        ),
        "area_zero_and_one_signatures": (
            "Z_n=(NE)^n is the only area-zero path and Des(Z_n)=O(1,2n-1).  The complete area-one family is "
            "A_(n,j)=(NE)^j N^2E^2(NE)^(n-j-2), 0<=j<=n-2, together with B_n=(NE)^(n-1)N^2.  "
            "Des(A_(n,j))=O(1,2j-1) union {2j+2} union O(2j+5,2n-1), and Des(B_n)=O(1,2n-3).  "
            "The unique even descent of A recovers j; B has no even descent.  Thus areas zero and one are "
            "injective for every n."
        ),
        "area_two_signatures": (
            "Let C_(n,i,j), 0<=i<j<n, be the complete double-corner family at area two.  Its descent set is "
            "O(1,2i-1) union {2i+2} union O(2i+5,2j-1) union epsilon_j union O(2j+5,2n-1), where "
            "epsilon_j={2j+2} if j<n-1 and is empty if j=n-1.  The first even descent 2i+2 recovers i; "
            "if it is the only even descent then j=n-1, otherwise the second even descent 2j+2 recovers j.  "
            "Therefore the area-two key fibers are singletons for every n>=2."
        ),
        "first_global_failure_order": 5,
        "order_five_exact_collision_class_count": 3,
        "noninjective_for_every_order_at_least": 5,
        "areas_proved_complete_at_every_order": [0, 1, 2],
        "area_three_arbitrary_order_completeness_claimed": False,
        "finite_census_promoted_to_arbitrary_order_global_theorem": False,
        "partner_excluded": False,
        "partner_constructed": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [census_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    suspensions = [
        suspension_coordinates(word)
        for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)
        for word in sorted(research.enumerate_paths(n))
    ]
    low_area = [low_area_signature_replay(n) for n in FORMULA_REPLAY_ORDERS]
    collisions = [collision_propagation_record(base, n)
                  for n in COLLISION_REPLAY_ORDERS for base in BASE_COLLISIONS]
    require(sum(row["paths_checked"] for row in finite) == 1274, finite)
    require(len(suspensions) == 1274, len(suspensions))
    require([row["collision_class_count"] for row in finite] == [0, 0, 0, 0, 3, 24], finite)
    require(sum(row["counts_by_area"][0] for row in low_area) == 14,
            [row["counts_by_area"] for row in low_area])
    require(sum(row["counts_by_area"][1] for row in low_area) == 148, low_area)
    require(sum(row["counts_by_area"][2] for row in low_area) == 1701, low_area)
    require(len(collisions) == 3 * len(COLLISION_REPLAY_ORDERS) == 33, len(collisions))
    require(all(row["collision_verified"] for row in collisions), collisions)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_global_censuses": finite,
        "suspension_replays": suspensions,
        "closed_form_low_area_replays": low_area,
        "collision_propagation_replays": collisions,
        "summary": {
            "global_injectivity_confirmed_by_exhaustion_at_orders": [1, 2, 3, 4],
            "first_global_failure_order": 5,
            "global_noninjectivity_proved_for_every_order_at_least": 5,
            "order_five_exact_collision_classes": 3,
            "order_five_colliding_paths": 6,
            "order_six_collision_classes_from_exhaustion": 24,
            "higher_order_exact_collision_count_claimed": False,
            "areas_with_arbitrary_order_descent_set_completeness": [0, 1, 2],
            "area_three_arbitrary_order_completeness_claimed": False,
            "completeness_is_a_partner_existence_criterion": False,
            "noncompleteness_is_a_partner_nonexistence_criterion": False,
            "partner_excluded": False,
            "partner_constructed": False,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "paths_checked_per_order_sum": 1274,
            "suspension_records": len(suspensions),
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_area_zero_records": 14,
            "closed_form_area_one_records": 148,
            "closed_form_area_two_records": 1701,
            "collision_base_families": 3,
            "collision_replay_orders": list(COLLISION_REPLAY_ORDERS),
            "collision_propagation_records": len(collisions),
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "finite_global_census": (
                "Orders one through six are exhaustive finite computations.  They prove injectivity only at "
                "orders one through four and the exact collision census only at orders five and six.  They "
                "are not an arbitrary-order enumeration argument."
            ),
            "arbitrary_order_failure": (
                "The three explicit order-five collisions, together with the proved NE-suspension formulas, "
                "give noninjectivity for every n>=5.  Suspension does not prove that these are the only "
                "higher-order collisions."
            ),
            "arbitrary_order_low_areas": (
                "Areas zero, one and two use their established complete classifications and the displayed "
                "descent-set formulas.  Formula replay at the recorded orders is verification, not the proof.  "
                "No arbitrary-order completeness assertion is made for area three or any higher fixed area."
            ),
            "partner_meaning": (
                "A complete key would only make fiberwise labels individually assignable; an incomplete key "
                "only restricts a proof that tries to decode paths from this key.  Neither direction, by itself, "
                "constructs or excludes a natural area partner.  This round proves no partner-exclusion theorem."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, arbitrary-order saved target, complete "
                "target decomposition, or global q,t-symmetry mechanism is constructed.  The original problem "
                "remains unsolved."
            ),
        },
    }


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def verify_witness(path: Path = DEFAULT_WITNESS) -> dict:
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), "noncanonical witness bytes")
    rebuilt = build_analysis()
    require(saved == rebuilt, "field mismatch between saved and rebuilt witness")
    require(raw == canonical_bytes(rebuilt), "byte mismatch after rebuild")
    return saved


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if not __debug__:
        print("optimized mode is refused by the main witness entry point", file=sys.stderr)
        raise SystemExit(2)
    if args.output is not None:
        require(not args.verify, "--output and --verify are mutually exclusive")
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({
            "status": "written", "bytes": args.output.stat().st_size,
            "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
            "summary": result["summary"],
        }, ensure_ascii=False, sort_keys=True, indent=2))
        return
    require(args.verify, "use --verify or an explicit new --output path")
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "ok", "round": 191, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(), "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
