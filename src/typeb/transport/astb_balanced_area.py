#!/usr/bin/env python3
"""Round 94: AST_B reproduction, balanced rotation, and exact area transport.

Evidence boundary
-----------------
The root-ideal/noncrossing-matching bijection is the published
Armstrong--Stump--Thomas construction.  We use Adenbaum's explicit description
AST = Match o hat-RSK o Exc^{-1}, including its Type B restriction.  Neither
the published bijection nor its rotation equivariance is claimed as a new
result of this project.  The implementation, the circular-opener balanced-word
encoding, and the prefix-maximum area formulas are target-independent.

The area formula is a coordinate transport, not a natural area partner.  No
saved q,t target coefficients are read, and no chain decomposition is added.
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.coordinates import two_row
from typeb.rowmotion import central_dynamics as cd


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证/运输/astb-balanced-area.json"
Cell = tuple[int, int]
Interval = tuple[int, int]
Matching = frozenset[tuple[int, int]]


class VerificationError(ValueError):
    """An AST_B, rotation, area, or saved-witness check failed."""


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


def maximal_cells(cells: frozenset[Cell]) -> frozenset[Cell]:
    """Maximal intervals in the root order, without importing another antichain type."""
    return frozenset(
        (i, j) for i, j in cells
        if not any(a <= i and j <= b and (a, b) != (i, j) for a, b in cells)
    )


def lifted_ideal(word: str) -> frozenset[Cell]:
    """Centrally symmetric A_(2n-1) ideal associated with a Type B path."""
    n = len(word) // 2
    validate_order(n)
    two_row.validate_word(n, word)
    return cd.folded_ideal(word)


def lifted_antichain(word: str) -> frozenset[Interval]:
    """Maximal cells after lifting, written as one-indexed inclusive intervals."""
    return frozenset((i + 1, j) for i, j in maximal_cells(lifted_ideal(word)))


def excedance_antichain(pi: tuple[int, ...]) -> frozenset[Interval]:
    return frozenset((i + 1, value - 1) for i, value in enumerate(pi) if value > i + 1)


def is_321_avoiding(pi: tuple[int, ...]) -> bool:
    n = len(pi)
    # A 321 instance has a middle entry which is a strict excedance or a weak
    # deficiency.  The direct definition is retained here for independent clarity.
    return not any(
        pi[i] > pi[j] > pi[k]
        for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)
    )


def reverse_complement(pi: tuple[int, ...]) -> tuple[int, ...]:
    n = len(pi)
    return tuple(n + 1 - pi[n - 1 - i] for i in range(n))


def inverse_permutation(pi: tuple[int, ...]) -> tuple[int, ...]:
    answer = [0] * len(pi)
    for i, value in enumerate(pi, 1):
        answer[value - 1] = i
    return tuple(answer)


def permutation_from_antichain(n: int, antichain: frozenset[Interval]) -> tuple[int, ...]:
    """Invert Exc on A_(n-1): nonexcedance positions and values increase."""
    validate_order(n)
    excedances = {i: j + 1 for i, j in antichain}
    require(len(excedances) == len(antichain), "repeated excedance position")
    require(len(set(excedances.values())) == len(antichain), "repeated excedance value")
    require(all(1 <= i < value <= n for i, value in excedances.items()), antichain)
    positions = [i for i in range(1, n + 1) if i not in excedances]
    values = [i for i in range(1, n + 1) if i not in set(excedances.values())]
    require(len(positions) == len(values), "unbalanced Exc data")
    pi_dict = dict(zip(positions, values)) | excedances
    pi = tuple(pi_dict[i] for i in range(1, n + 1))
    require(sorted(pi) == list(range(1, n + 1)), pi)
    require(is_321_avoiding(pi), pi)
    require(excedance_antichain(pi) == antichain, (pi, antichain))
    return pi


def permutation_from_word(word: str) -> tuple[int, ...]:
    n = len(word) // 2
    pi = permutation_from_antichain(2 * n, lifted_antichain(word))
    # Secondary-diagonal reflection of the permutation array is precisely the
    # vertical reflection symmetry of the lifted antichain.
    require(pi == inverse_permutation(reverse_complement(pi)), (word, pi))
    return pi


def rsk(pi: tuple[int, ...]) -> tuple[list[list[int]], list[list[int]]]:
    """Ordinary Robinson--Schensted row insertion, returning (P,Q)."""
    require(sorted(pi) == list(range(1, len(pi) + 1)), pi)
    P: list[list[int]] = []
    Q: list[list[int]] = []
    for label, value in enumerate(pi, 1):
        row = 0
        incoming = value
        while True:
            if row == len(P):
                P.append([])
                Q.append([])
            position = next((j for j, old in enumerate(P[row]) if old > incoming), None)
            if position is None:
                P[row].append(incoming)
                Q[row].append(label)
                break
            incoming, P[row][position] = P[row][position], incoming
            row += 1
    require([len(row) for row in P] == [len(row) for row in Q], (P, Q))
    require(len(P) <= 2 if is_321_avoiding(pi) else True, (pi, P))
    return P, Q


def hat_rsk_word(pi: tuple[int, ...]) -> str:
    """Adenbaum's Dyck word: top row of P, then reflected top row of Q."""
    P, Q = rsk(pi)
    n = len(pi)
    top_P = set(P[0])
    top_Q = set(Q[0])
    first = "".join("N" if i in top_P else "E" for i in range(1, n + 1))
    second = "".join("N" if i not in top_Q else "E" for i in range(n, 0, -1))
    word = first + second
    require(len(word) == 2 * n and word.count("N") == n, (pi, word))
    height = 0
    for step in word:
        height += 1 if step == "N" else -1
        require(height >= 0, (pi, word))
    require(height == 0, (pi, word))
    return word


def match_dyck(word: str) -> Matching:
    """Match tunnel endpoints by the ordinary Dyck stack rule."""
    stack: list[int] = []
    edges = []
    for i, step in enumerate(word, 1):
        if step == "N":
            stack.append(i)
        else:
            require(step == "E" and stack, word)
            edges.append((stack.pop(), i))
    require(not stack, word)
    return frozenset(edges)


def matching_partner(matching: Matching, vertex: int, size: int) -> int:
    for a, b in matching:
        if a == vertex:
            return b
        if b == vertex:
            return a
    raise VerificationError((matching, vertex, size))


def is_noncrossing(matching: Matching, size: int) -> bool:
    vertices = [x for edge in matching for x in edge]
    if sorted(vertices) != list(range(1, size + 1)):
        return False
    for a, b in matching:
        for c, d in matching:
            if a < c < b < d or c < a < d < b:
                return False
    return True


def rotate_matching(matching: Matching, size: int, amount: int = 1) -> Matching:
    return frozenset(
        tuple(sorted(((a - 1 + amount) % size + 1, (b - 1 + amount) % size + 1)))
        for a, b in matching
    )


def circular_opener_word(matching: Matching, size: int) -> str:
    """Bit 1 iff the partner is clockwise at circular distance 1..size/2-1."""
    require(size % 2 == 0 and is_noncrossing(matching, size), (matching, size))
    require(rotate_matching(matching, size, size // 2) == matching,
            "matching is not centrally symmetric")
    answer = []
    for vertex in range(1, size + 1):
        partner = matching_partner(matching, vertex, size)
        distance = (partner - vertex) % size
        require(distance != size // 2, "a diameter contradicts central noncrossing symmetry")
        answer.append("1" if 0 < distance < size // 2 else "0")
    return "".join(answer)


def balanced_word(word: str) -> str:
    """The balanced half w for which the circular opener word is ww."""
    n = len(word) // 2
    matching = match_dyck(hat_rsk_word(permutation_from_word(word)))
    circular = circular_opener_word(matching, 4 * n)
    first, second = circular[:2 * n], circular[2 * n:]
    require(first == second and first.count("1") == n, (word, circular))
    return first


def rotate_right(word: str) -> str:
    require(bool(word), "empty rotation")
    return word[-1] + word[:-1]


def prefix_maxima(pi: tuple[int, ...]) -> list[int]:
    result = []
    current = 0
    for value in pi:
        current = max(current, value)
        result.append(current)
    return result


def type_a_area_from_prefix_maxima(pi: tuple[int, ...]) -> int:
    """Area of the ideal generated by Exc(pi), for a 321-avoiding permutation."""
    require(is_321_avoiding(pi), pi)
    return sum(max(0, maximum - k)
               for k, maximum in enumerate(prefix_maxima(pi), 1))


def axis_count_from_prefix_maxima(n: int, pi: tuple[int, ...]) -> int:
    validate_order(n)
    require(len(pi) == 2 * n and is_321_avoiding(pi), (n, pi))
    return sum(maximum + a >= 2 * n + 1
               for a, maximum in enumerate(prefix_maxima(pi[:n]), 1))


def area_from_prefix_maxima(n: int, pi: tuple[int, ...]) -> int:
    """Exact Type B area in the Exc^{-1} permutation coordinate."""
    validate_order(n)
    require(len(pi) == 2 * n and is_321_avoiding(pi), (n, pi))
    total = 0
    for a, maximum in enumerate(prefix_maxima(pi[:n]), 1):
        total += max(0, min(2 * n - 2 * a + 1, maximum - a))
    return total


def direct_ideal_from_antichain(n: int, antichain: frozenset[Interval]) -> frozenset[Interval]:
    """Independent interval-by-interval generation used by the Type A regression."""
    return frozenset(
        (a, b) for a in range(1, n) for b in range(a, n)
        if any(a >= i and b <= j for i, j in antichain)
    )


def rowmotion_map(n: int) -> dict[str, str]:
    validate_order(n)
    paths = research.enumerate_paths(n)
    poset = research.root_poset_cells(n)
    below, _ = cd.relation_data(poset)
    lookup = {research.path_cells(word): word for word in paths}
    return {
        word: lookup[cd.rowmotion(research.path_cells(word), poset, below)]
        for word in paths
    }


def detailed_record(word: str) -> dict:
    n = len(word) // 2
    antichain = lifted_antichain(word)
    pi = permutation_from_word(word)
    P, Q = rsk(pi)
    dyck = hat_rsk_word(pi)
    matching = match_dyck(dyck)
    circular = circular_opener_word(matching, 4 * n)
    balanced = circular[:2 * n]
    require(circular == balanced * 2, (word, circular))
    require(balanced == balanced_word(word), word)
    area = research.area(word)
    require(type_a_area_from_prefix_maxima(pi) == len(lifted_ideal(word)), word)
    require(axis_count_from_prefix_maxima(n, pi) == two_row.shape_of(word)[1], word)
    require(area_from_prefix_maxima(n, pi) == area, word)
    require(type_a_area_from_prefix_maxima(pi) == 2 * area - two_row.shape_of(word)[1], word)
    return {
        "word": word,
        "area": area,
        "axis_count": two_row.shape_of(word)[1],
        "lifted_antichain": [list(interval) for interval in sorted(antichain)],
        "permutation": list(pi),
        "rsk_P": P,
        "rsk_Q": Q,
        "dyck_word": dyck,
        "matching": [list(edge) for edge in sorted(matching)],
        "circular_opener_word": circular,
        "balanced_word": balanced,
    }


def verify_type_a_area_formula(max_n: int = 7) -> dict:
    validate_order(max_n)
    require(max_n <= 7, max_n)
    checked = 0
    for n in range(1, max_n + 1):
        catalan = 0
        for values in itertools.permutations(range(1, n + 1)):
            if not is_321_avoiding(values):
                continue
            catalan += 1
            antichain = excedance_antichain(values)
            ideal = direct_ideal_from_antichain(n, antichain)
            require(type_a_area_from_prefix_maxima(values) == len(ideal), values)
        require(catalan == math.comb(2 * n, n) // (n + 1), n)
        checked += catalan
    return {"max_n": max_n, "permutations_checked": checked,
            "all_excedance_generated_ideals_checked": True}


def verify_order(n: int) -> dict:
    validate_order(n)
    paths = research.enumerate_paths(n)
    rowmotion = rowmotion_map(n)
    expected_words = {
        "".join("1" if step == "N" else "0" for step in letters)
        for letters in itertools.product("NE", repeat=2 * n)
        if letters.count("N") == n
    }
    images = {}
    matchings = {}
    row_digest = hashlib.sha256()
    for word in paths:
        record = detailed_record(word)
        balanced = record["balanced_word"]
        images[word] = balanced
        matching = frozenset(tuple(edge) for edge in record["matching"])
        matchings[word] = matching
        require(is_noncrossing(matching, 4 * n), word)
        require(rotate_matching(matching, 4 * n, 2 * n) == matching, word)
        require(area_from_prefix_maxima(n, tuple(record["permutation"])) == record["area"], word)
        digest_update(row_digest, record)
    require(set(images.values()) == expected_words, n)
    require(len(set(matchings.values())) == len(paths), n)
    for word in paths:
        image = rowmotion[word]
        require(images[image] == rotate_right(images[word]), (n, word))
        require(matchings[image] == rotate_matching(matchings[word], 4 * n), (n, word))
    zero = "NE" * n
    zero_balanced = "0" * n + "1" * n
    require(images[zero] == zero_balanced, n)
    current = zero
    for r in range(2 * n):
        expected = zero_balanced
        for _ in range(r):
            expected = rotate_right(expected)
        require(images[current] == expected, (n, r, current))
        current = rowmotion[current]
    require(current == zero, n)
    full = "N" * (2 * n)
    require(images[full] == "0" * (n - 1) + "1" * n + "0", n)
    return {
        "n": n,
        "paths_checked": len(paths),
        "special_permutations_checked": len(paths),
        "rsk_dyck_matchings_checked": len(paths),
        "centrally_symmetric_matchings_checked": len(paths),
        "distinct_balanced_words": len(set(images.values())),
        "balanced_word_set_exact": True,
        "rotation_equivariance_checks": len(paths),
        "rowmotion_rotation_checks": len(paths),
        "area_prefix_maximum_checks": len(paths),
        "lifted_area_identity_checks": len(paths),
        "axis_count_checks": len(paths),
        "principal_orbit_normalized": True,
        "zero_balanced_word": zero_balanced,
        "full_balanced_word": images[full],
        "rows_sha256": row_digest.hexdigest(),
    }


def representative_examples() -> dict:
    return {
        "order_two_complete_records": [detailed_record(word) for word in research.enumerate_paths(2)],
        "order_three_zero_and_full": [detailed_record("NENENE"), detailed_record("NNNNNN")],
    }


def build_analysis(max_n: int = 7, type_a_max_n: int = 7) -> dict:
    validate_order(max_n)
    require(max_n <= 7, max_n)
    rows = [verify_order(n) for n in range(1, max_n + 1)]
    return {
        "metadata": {
            "witness_kind": "astb-balanced-area-round94-v1",
            "round": 94,
            "date": "2026-12-02",
            "max_n": max_n,
            "type_a_area_formula_max_n": type_a_max_n,
            "general_theorem_reference": "文档/定理/ASTB旋转等变与面积运输.md 第100节",
            "published_sources": [
                "Armstrong--Stump--Thomas, A uniform bijection between nonnesting and noncrossing partitions",
                "Adenbaum, Rowmotion on 321-avoiding permutations, Theorems 5.2 and 5.6",
            ],
            "published_astb_reproduced_not_claimed_new": True,
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependencies": ["research.py", "two_row.py", "central_dynamics.py"],
            "general_results": [
                "Exc inverse, RSK, and Match give an explicit implementation of published AST_B.",
                "A centrally symmetric noncrossing matching has no diameter.",
                "Circular opener labels have the form ww with w balanced, and matching rotation is right rotation of w.",
                "The principal rowmotion orbit sends (NE)^n to 0^n1^n and normalizes all its rotations.",
                "For pi=Exc^{-1}(lifted antichain), area(D)=sum_{a=1}^n max(0,min(2n-2a+1,M_a(pi)-a)).",
                "For any 321-avoiding pi in S_N, the Exc-generated Type A ideal area is sum_k max(0,M_k(pi)-k).",
            ],
            "new_chain_constructed": False,
            "natural_area_partner_constructed": False,
            "area_formula_is_only_coordinate_transport": True,
            "original_problem_solved": False,
        },
        "order_regression": rows,
        "type_a_area_formula_regression": verify_type_a_area_formula(type_a_max_n),
        "representative_examples": representative_examples(),
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "balanced_rotation_checks": sum(row["rotation_equivariance_checks"] for row in rows),
            "area_transport_checks": sum(row["area_prefix_maximum_checks"] for row in rows),
            "type_a_permutations_checked": verify_type_a_area_formula(type_a_max_n)["permutations_checked"],
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw)
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "astb-balanced-area-round94-v1", metadata)
    expected = build_analysis(metadata["max_n"], metadata["type_a_area_formula_max_n"])
    require(saved == expected, "saved AST_B witness differs from deterministic reconstruction")
    return {
        "status": "ok",
        "round": 94,
        "max_n": metadata["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "balanced_rotation_checks": saved["summary"]["balanced_rotation_checks"],
        "area_transport_checks": saved["summary"]["area_transport_checks"],
        "type_a_permutations_checked": saved["summary"]["type_a_permutations_checked"],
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
    parser.add_argument("--type-a-max-n", type=int, default=7)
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
    payload = build_analysis(args.max_n, args.type_a_max_n)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(_json_bytes(payload))
    print(json.dumps({"status": "written", "output": str(args.output),
                      "bytes": args.output.stat().st_size}, ensure_ascii=False))


if __name__ == "__main__":
    main()
