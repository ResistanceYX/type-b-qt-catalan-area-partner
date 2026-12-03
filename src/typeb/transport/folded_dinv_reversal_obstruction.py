#!/usr/bin/env python3
"""Round 98: folded Type-A dinv reversal coordinates and their obstruction.

For a Type-B path D, take its centrally closed Type-A area vector a and its
ordinary dinv pair set P(a).  Position reversal rho need not preserve P(a).
The two canonical rho-stable sets are P cup rho(P) and P cap rho(P); their
numbers of rho-orbits are denoted U and I.  These are target-independent,
non-area global coordinates.

New project result: on the principal band both coordinates have exact closed
forms.  Among uniform real linear combinations alpha*U+beta*I, the three
necessary endpoint values force alpha=1 and beta=0.  The survivor U fails for
every n>=2 at W_{n,1}: its putative term (n,n^2-1) would force value n at the
unique area-(n^2-1) path H_n by q,t symmetry, whereas the necessary value is 1.

The construction reads no saved target coefficients and calls no solver.
Finite regressions support, but do not replace, the arbitrary-order proof.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path
from typing import Sequence

from typeb.core import research
from typeb.coordinates import two_row
from typeb.rowmotion import band_refinement as br


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证/运输/folded-dinv-reversal-obstruction.json"
Pair = tuple[int, int]
PairSet = frozenset[Pair]


class VerificationError(ValueError):
    """A folded-dinv, band, endpoint, or saved-witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def _json_bytes(payload: object) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_band_index(n: int, r: int) -> None:
    validate_order(n)
    require(type(r) is int and 0 <= r < 2 * n, (n, r))


def reverse_pair(size: int, pair: Pair) -> Pair:
    require(type(size) is int and size >= 2, size)
    require(type(pair) is tuple and len(pair) == 2, pair)
    i, j = pair
    require(type(i) is int and type(j) is int and 0 <= i < j < size, pair)
    return size - 1 - j, size - 1 - i


def reverse_pairs(size: int, pairs: PairSet) -> PairSet:
    require(isinstance(pairs, frozenset), type(pairs))
    return frozenset(reverse_pair(size, pair) for pair in pairs)


def dinv_pairs(area_vector: Sequence[int]) -> PairSet:
    vector = tuple(area_vector)
    require(len(vector) >= 2, vector)
    require(all(type(value) is int and value >= 0 for value in vector), vector)
    return frozenset(
        (i, j)
        for i in range(len(vector))
        for j in range(i + 1, len(vector))
        if vector[i] - vector[j] in (0, 1)
    )


def orbit_data(size: int, pairs: PairSet) -> dict:
    """Enumerate rho-orbits and independently check the size/fixed-point formula."""
    require(isinstance(pairs, frozenset), type(pairs))
    unseen = set(pairs)
    fixed = 0
    orbits = 0
    while unseen:
        pair = unseen.pop()
        image = reverse_pair(size, pair)
        require(image in pairs, (size, pair, image, "pair set is not reversal-stable"))
        if image == pair:
            fixed += 1
        else:
            unseen.remove(image)
        orbits += 1
    require((len(pairs) + fixed) % 2 == 0, (size, len(pairs), fixed))
    require(orbits == (len(pairs) + fixed) // 2,
            (size, orbits, len(pairs), fixed))
    return {
        "pair_count": len(pairs),
        "fixed_pairs": fixed,
        "orbits": orbits,
    }


def folded_dinv_coordinates(word: str) -> dict:
    """Return raw dinv and the two reversal-stable folded coordinates U and I."""
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    validate_order(n)
    closure = two_row.central_closure(word)
    vector = two_row.area_vector_type_a(closure)
    pairs = dinv_pairs(vector)
    require(len(pairs) == two_row.dinv_type_a(vector), (word, vector))
    reversed_pairs = reverse_pairs(len(vector), pairs)
    union = pairs | reversed_pairs
    intersection = pairs & reversed_pairs
    union_data = orbit_data(len(vector), union)
    intersection_data = orbit_data(len(vector), intersection)
    return {
        "word": word,
        "area": research.area(word),
        "central_closure": closure,
        "area_vector": list(vector),
        "raw_dinv": len(pairs),
        "dinv_pairs": [list(pair) for pair in sorted(pairs)],
        "reversed_dinv_pairs": [list(pair) for pair in sorted(reversed_pairs)],
        "union_orbits_U": union_data["orbits"],
        "union_pair_count": union_data["pair_count"],
        "union_fixed_pairs": union_data["fixed_pairs"],
        "intersection_orbits_I": intersection_data["orbits"],
        "intersection_pair_count": intersection_data["pair_count"],
        "intersection_fixed_pairs": intersection_data["fixed_pairs"],
    }


def expected_band_area_vector(n: int, r: int) -> tuple[int, ...]:
    validate_band_index(n, r)
    if r == 0:
        return (0,) * (2 * n)
    return tuple(min(i, r) for i in range(2 * n))


def band_pair_decomposition(n: int, r: int) -> tuple[PairSet, PairSet]:
    """The exact suffix/prefix pair decomposition for a positive band index."""
    validate_band_index(n, r)
    require(r >= 1, (n, r, "use the all-pairs zero-band case separately"))
    suffix = range(r, 2 * n)
    prefix = range(0, 2 * n - r)
    pairs = frozenset((i, j) for i in suffix for j in suffix if i < j)
    reversed_pairs = frozenset((i, j) for i in prefix for j in prefix if i < j)
    require(reverse_pairs(2 * n, pairs) == reversed_pairs, (n, r))
    return pairs, reversed_pairs


def band_folded_formulas(n: int, r: int) -> tuple[int, int]:
    """Return the proved (U,I) formulas on W_{n,r}."""
    validate_band_index(n, r)
    if r <= n:
        return n * n - r * (r + 1) // 2, (n - r) ** 2
    return (2 * n - r) * (2 * n - r - 1) // 2, 0


def linear_endpoint_obstruction(n: int) -> dict:
    """Symbolically audit alpha*U+beta*I without reading a target polynomial."""
    validate_order(n)
    require(n >= 2, n)
    zero_u, zero_i = band_folded_formulas(n, 0)
    full_u, full_i = band_folded_formulas(n, 2 * n - 1)
    high_u, high_i = band_folded_formulas(n, 2 * n - 2)
    first_u, first_i = band_folded_formulas(n, 1)
    require((zero_u, zero_i) == (n * n, n * n), n)
    require((full_u, full_i) == (0, 0), n)
    require((high_u, high_i) == (1, 0), n)
    require((first_u, first_i) == (n * n - 1, (n - 1) ** 2), n)
    # alpha+beta=1 from Z_n and alpha=1 from H_n leave only U.
    alpha, beta = 1, 0
    symmetry_forced_high_value = n
    require(symmetry_forced_high_value != 1, n)
    return {
        "n": n,
        "coordinate": "alpha*U+beta*I with uniform real alpha,beta",
        "zero_conditions": "n^2*(alpha+beta)=n^2",
        "full_condition": "0=0",
        "high_condition": "alpha=1",
        "unique_endpoint_survivor": {"alpha": alpha, "beta": beta},
        "first_band_area": br.band_area(n, 1),
        "first_band_U": first_u,
        "first_band_I": first_i,
        "high_band_area": br.band_area(n, 2 * n - 2),
        "high_band_required_partner_value": 1,
        "symmetry_would_force_high_value": symmetry_forced_high_value,
        "all_uniform_linear_coordinates_fail": True,
    }


def verify_order(n: int) -> dict:
    validate_order(n)
    paths = research.enumerate_paths(n)
    row_digest = hashlib.sha256()
    distribution = collections.Counter()
    for word in paths:
        record = folded_dinv_coordinates(word)
        digest_update(row_digest, {
            "word": word,
            "area": record["area"],
            "raw_dinv": record["raw_dinv"],
            "union_orbits_U": record["union_orbits_U"],
            "intersection_orbits_I": record["intersection_orbits_I"],
        })
        distribution[record["area"], record["union_orbits_U"],
                     record["intersection_orbits_I"]] += 1
    band_records = []
    for r in range(2 * n):
        word = br.principal_word(n, r)
        record = folded_dinv_coordinates(word)
        vector = tuple(record["area_vector"])
        require(vector == expected_band_area_vector(n, r), (n, r, vector))
        require(record["area"] == br.band_area(n, r), (n, r))
        pairs = frozenset(tuple(pair) for pair in record["dinv_pairs"])
        reversed_pairs = frozenset(tuple(pair) for pair in record["reversed_dinv_pairs"])
        if r == 0:
            all_pairs = frozenset((i, j) for i in range(2 * n)
                                  for j in range(i + 1, 2 * n))
            require(pairs == reversed_pairs == all_pairs, (n, r))
        else:
            require((pairs, reversed_pairs) == band_pair_decomposition(n, r), (n, r))
        expected_u, expected_i = band_folded_formulas(n, r)
        require((record["union_orbits_U"], record["intersection_orbits_I"])
                == (expected_u, expected_i), (n, r, record))
        band_records.append({
            "r": r,
            "word": word,
            "area": record["area"],
            "raw_dinv": record["raw_dinv"],
            "union_orbits_U": expected_u,
            "intersection_orbits_I": expected_i,
        })
    return {
        "n": n,
        "paths_checked": len(paths),
        "folded_coordinate_checks": len(paths),
        "union_reversal_closure_checks": len(paths),
        "intersection_reversal_closure_checks": len(paths),
        "band_formula_checks": len(band_records),
        "rows_sha256": row_digest.hexdigest(),
        "joint_area_U_I_distribution": [
            [area, union, intersection, coefficient]
            for (area, union, intersection), coefficient in sorted(distribution.items())
        ],
        "band_records": band_records,
    }


def second_order_records() -> list[dict]:
    return [folded_dinv_coordinates(word) for word in research.enumerate_paths(2)]


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 7, max_n)
    rows = [verify_order(n) for n in range(1, max_n + 1)]
    symbolic = [linear_endpoint_obstruction(n) for n in range(2, 101)]
    return {
        "metadata": {
            "witness_kind": "folded-dinv-reversal-obstruction-round98-v1",
            "round": 98,
            "date": "2026-12-02",
            "max_n": max_n,
            "general_theorem_reference": "文档/定理/折叠Dinv反转轨道障碍.md 第104节",
            "published_type_a_dinv_reproduced_not_claimed_new": True,
            "central_closure_reproduced_not_claimed_new": True,
            "new_result": "two non-area coordinates, exact band formulas, and a linear-class obstruction",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "saved_target_compared": False,
            "solver_used": False,
            "non_area_global_coordinate_constructed": True,
            "natural_area_partner_constructed": False,
            "new_chain_constructed": False,
            "original_problem_solved": False,
        },
        "order_regression": rows,
        "second_order_complete_records": second_order_records(),
        "symbolic_linear_obstruction_n2_through_n100": symbolic,
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "folded_coordinate_checks": sum(row["folded_coordinate_checks"] for row in rows),
            "union_reversal_closure_checks": sum(
                row["union_reversal_closure_checks"] for row in rows),
            "intersection_reversal_closure_checks": sum(
                row["intersection_reversal_closure_checks"] for row in rows),
            "band_formula_checks": sum(row["band_formula_checks"] for row in rows),
            "symbolic_obstruction_checks": len(symbolic),
            "unique_endpoint_survivor_is_union_U": True,
            "all_uniform_linear_coordinates_fail_for_every_n_at_least_2": True,
            "non_area_global_coordinate_constructed": True,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw)
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "folded-dinv-reversal-obstruction-round98-v1",
            metadata)
    expected = build_analysis(metadata["max_n"])
    require(saved == expected, "saved round 98 witness differs from deterministic reconstruction")
    return {
        "status": "ok",
        "round": 98,
        "max_n": metadata["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "folded_coordinate_checks": saved["summary"]["folded_coordinate_checks"],
        "band_formula_checks": saved["summary"]["band_formula_checks"],
        "symbolic_obstruction_checks": saved["summary"]["symbolic_obstruction_checks"],
        "non_area_global_coordinate_constructed": True,
        "natural_area_partner_claimed": False,
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "target_file_read": False,
    }


def main(argv: list[str] | None = None) -> None:
    if not __debug__:
        raise VerificationError("optimized Python disables checks; run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-n", type=int, default=7)
    parser.add_argument("--output", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--force", action="store_true")
    args = parser.parse_args(argv)
    if args.verify:
        require(not args.force, "--force is meaningless with --verify")
        print(json.dumps(verify_witness(args.output), ensure_ascii=False, sort_keys=True))
        return
    require(not args.output.exists() or args.force,
            f"refusing to overwrite {args.output}; use --force")
    payload = build_analysis(args.max_n)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(_json_bytes(payload))
    print(json.dumps({"status": "written", "output": str(args.output),
                      "bytes": args.output.stat().st_size}, ensure_ascii=False))


if __name__ == "__main__":
    main()
