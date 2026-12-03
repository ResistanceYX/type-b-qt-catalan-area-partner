#!/usr/bin/env python3
"""Round 96: matching bottoms give excedance records without inverse RSK.

Evidence boundary
-----------------
The bottom characterization of AST/RSK matchings is a published result of
Adenbaum--Elizalde.  The new transport here sorts that bottom set directly into
excedance pairs and applies the round 95 record/truncated-triangle formulas.
Given the matching, neither inverse RSK, inverse Exc, arc lengths, nor full
permutation reconstruction is needed.  Starting from an original Type B path,
the forward AST_B computation is still required.  This is exact coordinate
transport, not a natural area partner, and no saved target is read.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from pathlib import Path

from typeb.core import research
from typeb.transport import astb_balanced_area as astb
from typeb.transport import astb_dihedral_record_audit as records95


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证/运输/astb-bottom-record-transport.json"
Matching = frozenset[tuple[int, int]]


class VerificationError(ValueError):
    """A bottom, excedance, area, inverse-matching, or witness check failed."""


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


def validate_bits(n: int, word: str) -> None:
    validate_order(n)
    require(type(word) is str and len(word) == 2 * n, (n, word))
    require(set(word) <= {"0", "1"} and word.count("1") == n, (n, word))


def validate_bottoms(n: int, bottoms: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    validate_order(n)
    value = tuple(sorted(bottoms))
    require(len(value) == n and len(set(value)) == n, (n, bottoms))
    require(all(1 <= b <= 2 * n for b in value), (n, bottoms))
    return value


def arc_bottoms(n: int, matching: Matching) -> tuple[int, ...]:
    """Bottoms of a noncrossing matching on 1,...,2n, in Adenbaum's convention."""
    validate_order(n)
    require(astb.is_noncrossing(matching, 2 * n), (n, matching))
    answer = []
    for left, right in matching:
        require(1 <= left < right <= 2 * n, (n, left, right))
        answer.append(right if left + right <= 2 * n + 1 else left)
    return tuple(sorted(answer))


def bottom_excedance_data(n: int, bottoms: tuple[int, ...] | list[int]) -> dict:
    """Split bottoms into weak-deficiency positions and excedance values.

    No RSK or permutation reconstruction is used.  The two increasing-list
    validations also reject arbitrary vertex subsets which are not Exc data.
    """
    bottoms = validate_bottoms(n, bottoms)
    values = tuple(b for b in bottoms if b <= n)
    deficiencies = tuple(2 * n + 1 - b for b in reversed(bottoms) if b > n)
    positions = tuple(i for i in range(1, n + 1) if i not in set(deficiencies))
    require(len(positions) == len(values), (n, bottoms, positions, values))
    pairs = tuple(zip(positions, values))
    require(all(i < value for i, value in pairs), (n, bottoms, pairs))
    nonexcedance_values = tuple(i for i in range(1, n + 1) if i not in set(values))
    require(len(deficiencies) == len(nonexcedance_values), (n, bottoms))
    require(all(value <= i for i, value in zip(deficiencies, nonexcedance_values)),
            (n, bottoms, deficiencies, nonexcedance_values))
    return {
        "bottoms": bottoms,
        "excedance_positions": positions,
        "excedance_values": values,
        "weak_deficiency_positions": deficiencies,
        "excedance_pairs": pairs,
    }


def bottom_excedance_pairs(n: int, bottoms: tuple[int, ...] | list[int]) -> tuple[tuple[int, int], ...]:
    return bottom_excedance_data(n, bottoms)["excedance_pairs"]


def records_from_pairs(n: int, pairs: tuple[tuple[int, int], ...]) -> list[int]:
    validate_order(n)
    require(all(1 <= i < value <= n for i, value in pairs), (n, pairs))
    require(all(pairs[j][0] < pairs[j + 1][0] and pairs[j][1] < pairs[j + 1][1]
                for j in range(len(pairs) - 1)), (n, pairs))
    answer, current, index = [], 0, 0
    for position in range(1, n + 1):
        if index < len(pairs) and pairs[index][0] == position:
            current = pairs[index][1]
            index += 1
        answer.append(current)
    require(index == len(pairs), (n, pairs))
    return answer


def type_a_record_area_from_bottoms(n: int, bottoms: tuple[int, ...] | list[int]) -> int:
    pairs = bottom_excedance_pairs(n, bottoms)
    return sum(max(0, value - k) for k, value in enumerate(records_from_pairs(n, pairs), 1))


def type_a_gap_area_from_pairs(n: int, pairs: tuple[tuple[int, int], ...]) -> int:
    """The round 95 truncated triangles, now using only sorted bottom data."""
    records_from_pairs(n, pairs)  # validates positions, values, and strict increase
    total = 0
    for j, (position, value) in enumerate(pairs):
        following = pairs[j + 1][0] if j + 1 < len(pairs) else n + 1
        delta = value - position
        length = min(delta, following - position)
        require(length >= 1, (n, pairs, j, length))
        total += length * (2 * delta - length + 1) // 2
    return total


def type_a_gap_area_from_bottoms(n: int, bottoms: tuple[int, ...] | list[int]) -> int:
    return type_a_gap_area_from_pairs(n, bottom_excedance_pairs(n, bottoms))


def type_b_area_from_bottoms(n: int, bottoms: tuple[int, ...] | list[int]) -> int:
    validate_order(n)
    pairs = bottom_excedance_pairs(2 * n, bottoms)
    values = records_from_pairs(2 * n, pairs)
    return sum(min(2 * n - 2 * a + 1, max(0, values[a - 1] - a))
               for a in range(1, n + 1))


def axis_count_from_bottoms(n: int, bottoms: tuple[int, ...] | list[int]) -> int:
    validate_order(n)
    pairs = bottom_excedance_pairs(2 * n, bottoms)
    values = records_from_pairs(2 * n, pairs)
    return sum(values[a - 1] + a >= 2 * n + 1 for a in range(1, n + 1))


def rotate_right(word: str, amount: int = 1) -> str:
    require(bool(word), "empty rotation")
    amount %= len(word)
    return word[-amount:] + word[:-amount] if amount else word


def dyck_bits(word: str) -> bool:
    height = 0
    for bit in word:
        height += 1 if bit == "1" else -1
        if height < 0:
            return False
    return height == 0


def matching_from_balanced_word(n: int, word: str) -> Matching:
    """Invert Match by every legal Dyck rotation, without inverse RSK/Exc.

    Dyck rotations need not be unique.  All of them must recover the same
    centrally symmetric circular matching, exactly as proved in round 94.
    """
    validate_bits(n, word)
    candidates = set()
    legal_rotations = 0
    for amount in range(4 * n):
        rotated = rotate_right(word * 2, amount)
        if not dyck_bits(rotated):
            continue
        legal_rotations += 1
        dyck_word = "".join("N" if bit == "1" else "E" for bit in rotated)
        local = astb.match_dyck(dyck_word)
        matching = astb.rotate_matching(local, 4 * n, -amount)
        if (astb.rotate_matching(matching, 4 * n, 2 * n) == matching
                and astb.circular_opener_word(matching, 4 * n) == word * 2):
            candidates.add(matching)
    require(legal_rotations >= 1 and len(candidates) == 1,
            (n, word, legal_rotations, len(candidates)))
    return next(iter(candidates))


def bottoms_from_balanced_word(n: int, word: str) -> tuple[int, ...]:
    return arc_bottoms(2 * n, matching_from_balanced_word(n, word))


def type_b_area_from_balanced_word(n: int, word: str) -> int:
    return type_b_area_from_bottoms(n, bottoms_from_balanced_word(n, word))


def verify_type_a(max_n: int = 7) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 7, max_n)
    checked = 0
    digest = hashlib.sha256()
    for n in range(1, max_n + 1):
        catalan = 0
        for pi in itertools.permutations(range(1, n + 1)):
            if not astb.is_321_avoiding(pi):
                continue
            catalan += 1
            matching = astb.match_dyck(astb.hat_rsk_word(pi))
            bottoms = arc_bottoms(n, matching)
            data = bottom_excedance_data(n, bottoms)
            pairs = data["excedance_pairs"]
            require(pairs == records95.excedance_pairs(pi), (n, pi, bottoms, pairs))
            direct = records95.direct_type_a_area(pi)
            record_area = type_a_record_area_from_bottoms(n, bottoms)
            gap_area = type_a_gap_area_from_bottoms(n, bottoms)
            require(direct == record_area == gap_area, (n, pi, direct, record_area, gap_area))
            digest_update(digest, [pi, sorted(matching), bottoms, data, direct])
            checked += 1
        require(catalan == math.comb(2 * n, n) // (n + 1), n)
    return {
        "max_n": max_n,
        "permutations_checked": checked,
        "bottom_excedance_pair_checks": checked,
        "record_area_checks": checked,
        "gap_triangle_checks": checked,
        "rows_sha256": digest.hexdigest(),
    }


def verify_order(n: int) -> dict:
    validate_order(n)
    paths = research.enumerate_paths(n)
    expected_words = {
        "".join(bits) for bits in itertools.product("01", repeat=2 * n)
        if bits.count("1") == n
    }
    seen_words = set()
    digest = hashlib.sha256()
    for word in paths:
        record = astb.detailed_record(word)
        pi = tuple(record["permutation"])
        matching = frozenset(tuple(edge) for edge in record["matching"])
        balanced = record["balanced_word"]
        seen_words.add(balanced)
        inverse = matching_from_balanced_word(n, balanced)
        require(inverse == matching, (n, word, balanced, inverse, matching))
        bottoms = arc_bottoms(2 * n, matching)
        require(bottoms == bottoms_from_balanced_word(n, balanced), (n, word))
        data = bottom_excedance_data(2 * n, bottoms)
        pairs = data["excedance_pairs"]
        require(pairs == records95.excedance_pairs(pi), (n, word, bottoms, pairs))
        direct_type_a = records95.direct_type_a_area(pi)
        require(type_a_record_area_from_bottoms(2 * n, bottoms) == direct_type_a, (n, word))
        require(type_a_gap_area_from_bottoms(2 * n, bottoms) == direct_type_a, (n, word))
        area = type_b_area_from_bottoms(n, bottoms)
        axis = axis_count_from_bottoms(n, bottoms)
        require(area == research.area(word) == record["area"], (n, word, area))
        require(axis == record["axis_count"], (n, word, axis))
        require(direct_type_a == 2 * area - axis, (n, word))
        require(type_b_area_from_balanced_word(n, balanced) == area, (n, word))
        digest_update(digest, [word, balanced, sorted(matching), bottoms, data,
                               area, axis, direct_type_a])
    require(seen_words == expected_words, n)
    return {
        "n": n,
        "paths_checked": len(paths),
        "balanced_words_checked": len(seen_words),
        "inverse_matching_checks_without_inverse_rsk": len(paths),
        "bottom_excedance_pair_checks": len(paths),
        "type_b_bottom_area_checks": len(paths),
        "axis_bottom_checks": len(paths),
        "type_a_identity_checks": len(paths),
        "rows_sha256": digest.hexdigest(),
    }


def second_order_records() -> list[dict]:
    answer = []
    for word in research.enumerate_paths(2):
        record = astb.detailed_record(word)
        matching = frozenset(tuple(edge) for edge in record["matching"])
        bottoms = arc_bottoms(4, matching)
        data = bottom_excedance_data(4, bottoms)
        answer.append({
            "word": word,
            "balanced_word": record["balanced_word"],
            "matching": [list(edge) for edge in sorted(matching)],
            "bottoms": list(bottoms),
            "excedance_positions": list(data["excedance_positions"]),
            "excedance_values": list(data["excedance_values"]),
            "weak_deficiency_positions": list(data["weak_deficiency_positions"]),
            "excedance_pairs": [list(pair) for pair in data["excedance_pairs"]],
            "area": type_b_area_from_bottoms(2, bottoms),
            "axis_count": axis_count_from_bottoms(2, bottoms),
        })
    return answer


def bumped_rows_do_not_list_excedances_certificate() -> dict:
    pi = (2, 3, 4, 1)
    P, Q = astb.rsk(pi)
    matching = astb.match_dyck(astb.hat_rsk_word(pi))
    bottoms = arc_bottoms(4, matching)
    return {
        "permutation": list(pi),
        "actual_excedance_pairs": [list(pair) for pair in records95.excedance_pairs(pi)],
        "P_second_row": P[1],
        "Q_second_row": Q[1],
        "bottoms": list(bottoms),
        "bottom_excedance_pairs": [list(pair) for pair in bottom_excedance_pairs(4, bottoms)],
        "conclusion": "Second rows list bumped data, not all excedances; bottoms retain all sorted Exc data.",
    }


def build_analysis(max_n: int = 7, type_a_max_n: int = 7) -> dict:
    require(type(max_n) is int and 1 <= max_n <= 7, max_n)
    rows = [verify_order(n) for n in range(1, max_n + 1)]
    type_a = verify_type_a(type_a_max_n)
    return {
        "metadata": {
            "witness_kind": "astb-bottom-record-transport-round96-v1",
            "round": 96,
            "date": "2026-12-02",
            "max_n": max_n,
            "type_a_max_n": type_a_max_n,
            "general_theorem_reference": "文档/定理/匹配Bottom与记录面积直读.md 第102节",
            "published_astb_reproduced_not_claimed_new": True,
            "published_bottom_characterization_reproduced_not_claimed_new": True,
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "arc_lengths_used": False,
            "inverse_rsk_used_after_matching": False,
            "inverse_exc_used_after_matching": False,
            "forward_astb_still_required_from_original_path": True,
            "area_formula_is_only_coordinate_transport": True,
            "new_chain_constructed": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
        "order_regression": rows,
        "type_a_bottom_regression": type_a,
        "second_order_complete_records": second_order_records(),
        "bumped_rows_certificate": bumped_rows_do_not_list_excedances_certificate(),
        "summary": {
            "paths_checked": sum(row["paths_checked"] for row in rows),
            "balanced_words_checked": sum(row["balanced_words_checked"] for row in rows),
            "inverse_matching_checks_without_inverse_rsk": sum(
                row["inverse_matching_checks_without_inverse_rsk"] for row in rows),
            "type_b_bottom_area_checks": sum(row["type_b_bottom_area_checks"] for row in rows),
            "type_a_permutations_checked": type_a["permutations_checked"],
            "bottom_only_area_transport_constructed": True,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw)
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "astb-bottom-record-transport-round96-v1", metadata)
    expected = build_analysis(metadata["max_n"], metadata["type_a_max_n"])
    require(saved == expected, "saved round 96 witness differs from deterministic reconstruction")
    return {
        "status": "ok",
        "round": 96,
        "max_n": metadata["max_n"],
        "paths_checked": saved["summary"]["paths_checked"],
        "balanced_words_checked": saved["summary"]["balanced_words_checked"],
        "inverse_matching_checks_without_inverse_rsk": saved["summary"][
            "inverse_matching_checks_without_inverse_rsk"],
        "type_b_bottom_area_checks": saved["summary"]["type_b_bottom_area_checks"],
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
