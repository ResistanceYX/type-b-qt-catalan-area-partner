#!/usr/bin/env python3
"""Round 97: rowmotion--rowvacuation dihedral area-composite obstruction.

Published input, not claimed as new here: rowvacuation is an involution on root
poset antichains, satisfies Rvac Row = Row^{-1} Rvac, commutes with poset
automorphisms, and has the Type-A interval complement formula.  Its restriction
to centrally symmetric A_(2n-1) antichains is the Type-B/C rowvacuation and
exchanges folded antichain cardinality k with n-k.

New project result: for n>=2, exactly one member of the dihedral group generated
by rowmotion R and rowvacuation V exchanges the zero and full area ideals, but
that member sends H_n=N^(2n-1)E to a path of area n, not area one.  Consequently
no area composite area o Phi with Phi in <R,V> satisfies the three boundary
conditions necessary for the original q,t-Catalan partner problem.

The construction reads no saved target coefficients.  Finite regressions check
an arbitrary-order proof; they are not the proof and construct no partner.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

from typeb.core import research
from typeb.rowmotion import band_refinement as br
from typeb.transport import astb_balanced_area as astb


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证/运输/rowvacuation-dihedral-obstruction.json"
Interval = tuple[int, int]
Cell = tuple[int, int]
Antichain = frozenset[Interval]


class VerificationError(ValueError):
    """A rowvacuation, dihedral, band, or saved-witness check failed."""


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


def validate_type_a_order(size: int) -> None:
    require(type(size) is int and size >= 2, size)


def validate_type_a_antichain(size: int, antichain) -> Antichain:
    """Intervals [i,j] correspond to published Type-A intervals [i,j+1]."""
    validate_type_a_order(size)
    require(isinstance(antichain, frozenset), type(antichain))
    for interval in antichain:
        require(type(interval) is tuple and len(interval) == 2, interval)
        i, j = interval
        require(type(i) is int and type(j) is int and 1 <= i <= j < size, interval)
    for first in antichain:
        for second in antichain:
            if first == second:
                continue
            contained = ((first[0] <= second[0] and first[1] >= second[1])
                         or (second[0] <= first[0] and second[1] >= first[1]))
            require(not contained, ("not an antichain", first, second))
    return antichain


def type_a_rowvacuation(size: int, antichain) -> Antichain:
    """Hopkins--Joseph interval complement formula on A_(size-1)."""
    antichain = validate_type_a_antichain(size, antichain)
    starts = {i for i, _ in antichain}
    ends = {j for _, j in antichain}
    new_starts = sorted(set(range(1, size)) - ends)
    new_ends = sorted(set(range(1, size)) - starts)
    require(len(new_starts) == len(new_ends) == size - 1 - len(antichain),
            (size, antichain, new_starts, new_ends))
    image = frozenset(zip(new_starts, new_ends))
    return validate_type_a_antichain(size, image)


def type_a_toggle_rowvacuation(size: int, antichain) -> Antichain:
    """Independent rank-toggle computation, used for small-order regression."""
    antichain = validate_type_a_antichain(size, antichain)
    poset = frozenset((i, j) for i in range(1, size) for j in range(i, size))
    maximum_rank = size - 2
    current = set(antichain)

    def comparable(first: Interval, second: Interval) -> bool:
        return ((first[0] <= second[0] and first[1] >= second[1])
                or (second[0] <= first[0] and second[1] >= first[1]))

    # Applying the displayed product from left to right is the convention used
    # by the published toggle sequence: tau_r, then tau_r tau_(r-1), and so on.
    for cutoff in range(maximum_rank, -1, -1):
        for rank in range(maximum_rank, cutoff - 1, -1):
            for point in sorted(poset):
                if point[1] - point[0] != rank:
                    continue
                if point in current:
                    current.remove(point)
                elif not any(comparable(point, other) for other in current):
                    current.add(point)
    return validate_type_a_antichain(size, frozenset(current))


def central_reflection(n: int, antichain) -> Antichain:
    validate_order(n)
    antichain = validate_type_a_antichain(2 * n, antichain)
    return frozenset((2 * n - j, 2 * n - i) for i, j in antichain)


def folded_antichain_cardinality(n: int, antichain) -> int:
    antichain = validate_type_a_antichain(2 * n, antichain)
    require(central_reflection(n, antichain) == antichain,
            (n, "not centrally symmetric", antichain))
    fixed = sum(i + j == 2 * n for i, j in antichain)
    require((len(antichain) + fixed) % 2 == 0, (n, antichain))
    return (len(antichain) + fixed) // 2


def type_b_ideal_from_lifted_antichain(n: int, antichain) -> frozenset[Cell]:
    validate_order(n)
    antichain = validate_type_a_antichain(2 * n, antichain)
    require(central_reflection(n, antichain) == antichain, (n, antichain))
    lifted = astb.direct_ideal_from_antichain(2 * n, antichain)
    triangular = research.root_poset_cells(n)
    return frozenset((i - 1, j) for i, j in lifted if (i - 1, j) in triangular)


def maximal_type_b_antichain(word: str) -> frozenset[Cell]:
    n = len(word) // 2
    validate_order(n)
    ideal = research.path_cells(word)
    return frozenset(
        point for point in ideal
        if not any(other != point and other[0] <= point[0] and other[1] >= point[1]
                   for other in ideal)
    )


def type_b_toggle_rowvacuation(word: str, lookup=None) -> str:
    """Independent direct Type-B rank-toggle implementation."""
    n = len(word) // 2
    validate_order(n)
    poset = research.root_poset_cells(n)
    maximum_rank = 2 * n - 2
    current = set(maximal_type_b_antichain(word))

    def comparable(first: Cell, second: Cell) -> bool:
        return ((first[0] <= second[0] and first[1] >= second[1])
                or (second[0] <= first[0] and second[1] >= first[1]))

    for cutoff in range(maximum_rank, -1, -1):
        for rank in range(maximum_rank, cutoff - 1, -1):
            for point in sorted(poset):
                if point[1] - point[0] - 1 != rank:
                    continue
                if point in current:
                    current.remove(point)
                elif not any(comparable(point, other) for other in current):
                    current.add(point)
    image = frozenset(
        point for point in poset
        if any(generator[0] <= point[0] and generator[1] >= point[1]
               for generator in current)
    )
    if lookup is None:
        lookup = {research.path_cells(path): path for path in research.enumerate_paths(n)}
    require(image in lookup, (n, word, "toggle image is not a Type-B ideal"))
    return lookup[image]


def rowvacuation_word(word: str, lookup=None) -> str:
    n = len(word) // 2
    validate_order(n)
    antichain = astb.lifted_antichain(word)
    require(central_reflection(n, antichain) == antichain, (n, word))
    image_antichain = type_a_rowvacuation(2 * n, antichain)
    image = type_b_ideal_from_lifted_antichain(n, image_antichain)
    if lookup is None:
        lookup = {research.path_cells(path): path for path in research.enumerate_paths(n)}
    require(image in lookup, (n, word, image_antichain, image))
    return lookup[image]


def band_area(n: int, r: int) -> int:
    validate_order(n)
    require(type(r) is int and 0 <= r < 2 * n, (n, r))
    return r * n - (r * r) // 4


def dihedral_endpoint_audit(n: int, rowmotion, rowvacuation) -> dict:
    """Apply the proved band formulas and independently enumerate the finite maps."""
    validate_order(n)
    paths = research.enumerate_paths(n)
    zero, full = br.principal_word(n, 0), br.principal_word(n, 2 * n - 1)
    high = br.principal_word(n, 2 * n - 2)
    require((zero, full, high) == ("NE" * n, "N" * (2 * n), "N" * (2 * n - 1) + "E"), n)
    powers = []
    current = {word: word for word in paths}
    for _ in range(2 * n):
        powers.append(current)
        current = {word: rowmotion[current[word]] for word in paths}
    require(current == {word: word for word in paths}, (n, "rowmotion order"))
    survivors = []
    pure_survivors = []
    candidate_at_high = []
    for a in range(2 * n):
        pure = powers[a]
        if pure[zero] == full and pure[full] == zero:
            pure_survivors.append(a)
        composite = {word: powers[a][rowvacuation[word]] for word in paths}
        if composite[zero] == full and composite[full] == zero:
            survivors.append(a)
            candidate_at_high.append({
                "exponent": a,
                "image_of_H": composite[high],
                "area_at_H": research.area(composite[high]),
            })
    if n >= 2:
        require(not pure_survivors, (n, pure_survivors))
        require(survivors == [2 * n - 2], (n, survivors))
        require(candidate_at_high == [{
            "exponent": 2 * n - 2,
            "image_of_H": br.principal_word(n, 1),
            "area_at_H": n,
        }], (n, candidate_at_high))
    return {
        "pure_rotation_endpoint_survivors": pure_survivors,
        "rowvacuation_coset_endpoint_survivors": survivors,
        "unique_endpoint_swapping_exponent": 2 * n - 2 if n >= 2 else None,
        "candidate_at_high": candidate_at_high,
        "required_area_at_H_for_original_partner": 1 if n >= 2 else None,
        "all_dihedral_area_composites_fail_for_n_at_least_2": n >= 2,
    }


def second_order_records() -> list[dict]:
    n = 2
    paths = research.enumerate_paths(n)
    lookup = {research.path_cells(word): word for word in paths}
    rowmotion = astb.rowmotion_map(n)
    rowvacuation = {word: rowvacuation_word(word, lookup) for word in paths}
    records = []
    for word in paths:
        antichain = astb.lifted_antichain(word)
        image_antichain = type_a_rowvacuation(2 * n, antichain)
        image = rowvacuation[word]
        endpoint_candidate = rowmotion[rowmotion[image]]
        records.append({
            "word": word,
            "area": research.area(word),
            "lifted_antichain": [list(interval) for interval in sorted(antichain)],
            "folded_antichain_cardinality": folded_antichain_cardinality(n, antichain),
            "rowvacuation_antichain": [list(interval) for interval in sorted(image_antichain)],
            "rowvacuation_word": image,
            "rowvacuation_area": research.area(image),
            "endpoint_candidate_R2V_word": endpoint_candidate,
            "endpoint_candidate_R2V_area": research.area(endpoint_candidate),
        })
    return records


def verify_order(n: int, toggle_checks: bool = True) -> dict:
    validate_order(n)
    paths = research.enumerate_paths(n)
    lookup = {research.path_cells(word): word for word in paths}
    require(len(lookup) == len(paths), n)
    rowmotion = astb.rowmotion_map(n)
    inverse_rowmotion = {image: word for word, image in rowmotion.items()}
    rowvacuation = {}
    row_digest = hashlib.sha256()
    toggle_checks_performed = 0
    for word in paths:
        antichain = astb.lifted_antichain(word)
        require(central_reflection(n, antichain) == antichain, (n, word))
        image_antichain = type_a_rowvacuation(2 * n, antichain)
        require(central_reflection(n, image_antichain) == image_antichain, (n, word))
        image = rowvacuation_word(word, lookup)
        rowvacuation[word] = image
        rank = folded_antichain_cardinality(n, antichain)
        image_rank = folded_antichain_cardinality(n, image_antichain)
        require(rank + image_rank == n, (n, word, rank, image_rank))
        if toggle_checks and n <= 4:
            require(type_b_toggle_rowvacuation(word, lookup) == image, (n, word, image))
            require(type_a_toggle_rowvacuation(2 * n, antichain) == image_antichain,
                    (n, word, "Type-A toggle mismatch"))
            toggle_checks_performed += 1
        digest_update(row_digest, {
            "word": word,
            "area": research.area(word),
            "antichain": sorted(antichain),
            "folded_rank": rank,
            "rowvacuation_antichain": sorted(image_antichain),
            "rowvacuation_word": image,
            "rowvacuation_area": research.area(image),
            "rowvacuation_folded_rank": image_rank,
        })
    for word in paths:
        image = rowvacuation[word]
        require(rowvacuation[image] == word, (n, word, "not an involution"))
        require(rowvacuation[rowmotion[word]] == inverse_rowmotion[image],
                (n, word, "dihedral relation"))

    # Independent finite regression of the exact band action used in the proof.
    for r in range(2 * n):
        word = br.principal_word(n, r)
        require(research.path_cells(word) == br.band_ideal(n, r), (n, r))
        require(research.area(word) == band_area(n, r) == br.band_area(n, r), (n, r))
        expected_r = 1 if r == 0 else (2 * n - r + 1) % (2 * n)
        require(rowvacuation[word] == br.principal_word(n, expected_r), (n, r))

    expected_group_size = 2 if n == 1 else 4 * n
    signatures = set()
    powers = []
    current = {word: word for word in paths}
    for _ in range(2 * n):
        powers.append(current)
        current = {word: rowmotion[current[word]] for word in paths}
    for a in range(2 * n):
        signatures.add(tuple(powers[a][word] for word in paths))
        signatures.add(tuple(powers[a][rowvacuation[word]] for word in paths))
    require(len(signatures) == expected_group_size, (n, len(signatures), expected_group_size))

    endpoint = dihedral_endpoint_audit(n, rowmotion, rowvacuation)
    return {
        "n": n,
        "paths_checked": len(paths),
        "central_symmetry_checks": len(paths),
        "rowvacuation_involution_checks": len(paths),
        "dihedral_relation_checks": len(paths),
        "folded_narayana_symmetry_checks": len(paths),
        "independent_type_a_toggle_checks": toggle_checks_performed,
        "independent_type_b_toggle_checks": toggle_checks_performed,
        "band_action_checks": 2 * n,
        "distinct_group_elements": len(signatures),
        "group_area_composites_audited": len(signatures),
        "endpoint_audit": endpoint,
        "rows_sha256": row_digest.hexdigest(),
    }


def build_analysis(max_n: int = 7) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 7, max_n)
    rows = [verify_order(n) for n in range(1, max_n + 1)]
    return {
        "metadata": {
            "witness_kind": "rowvacuation-dihedral-obstruction-round97-v1",
            "round": 97,
            "date": "2026-12-02",
            "max_n": max_n,
            "general_theorem_reference": "文档/定理/Rowvacuation二面体面积复合障碍.md 第103节",
            "published_rowvacuation_reproduced_not_claimed_new": True,
            "published_folded_narayana_symmetry_reproduced_not_claimed_new": True,
            "new_result_is_only_dihedral_area_composite_obstruction": True,
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "non_area_global_coordinate_constructed": False,
            "natural_area_partner_constructed": False,
            "new_chain_constructed": False,
            "original_problem_solved": False,
        },
        "order_regression": rows,
        "second_order_complete_records": second_order_records(),
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "rowvacuation_involution_checks": sum(
                row["rowvacuation_involution_checks"] for row in rows),
            "dihedral_relation_checks": sum(row["dihedral_relation_checks"] for row in rows),
            "folded_narayana_symmetry_checks": sum(
                row["folded_narayana_symmetry_checks"] for row in rows),
            "independent_type_a_toggle_checks": sum(
                row["independent_type_a_toggle_checks"] for row in rows),
            "independent_type_b_toggle_checks": sum(
                row["independent_type_b_toggle_checks"] for row in rows),
            "band_action_checks": sum(row["band_action_checks"] for row in rows),
            "group_area_composites_audited": sum(
                row["group_area_composites_audited"] for row in rows),
            "unique_endpoint_survivor_still_fails_at_H_for_every_n_at_least_2": True,
            "non_area_global_coordinate_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw)
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "rowvacuation-dihedral-obstruction-round97-v1",
            metadata)
    expected = build_analysis(metadata["max_n"])
    require(saved == expected, "saved round 97 witness differs from deterministic reconstruction")
    return {
        "status": "ok",
        "round": 97,
        "max_n": metadata["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "rowvacuation_involution_checks": saved["summary"]["rowvacuation_involution_checks"],
        "dihedral_relation_checks": saved["summary"]["dihedral_relation_checks"],
        "folded_narayana_symmetry_checks": saved["summary"]["folded_narayana_symmetry_checks"],
        "group_area_composites_audited": saved["summary"]["group_area_composites_audited"],
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "target_file_read": False,
        "natural_area_partner_claimed": False,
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
