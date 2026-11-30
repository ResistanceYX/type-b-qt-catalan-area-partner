#!/usr/bin/env python3
"""只读复核 见证/坐标/ndn-slack.json；不导入项目模块、不读取目标、不写文件。

仅用 Python 标准库独立实现路径、area、E 盈余、NDN 根坐标、实际迭代链、
参数闭式和孤立纤维。所有检查显式抛错，python3 -O 不会跳过验证。
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from fractions import Fraction
from pathlib import Path


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def inspect_path(word: object) -> tuple[int, int, frozenset[tuple[int, int]], tuple[int, ...]]:
    require(isinstance(word, str) and word and len(word) % 2 == 0, word)
    n = len(word) // 2
    x = y = area = 0
    cells = set()
    blocks = []
    current_n = 0
    for index, step in enumerate(word):
        require(step in ("N", "E"), (word, index))
        if step == "N":
            current_n += 1
            capacity = y if y < n else 2 * n - y
            require(capacity >= x, (word, index, x, y, capacity))
            for i in range(x, capacity):
                cells.add((i, y))
            area += capacity - x
            y += 1
        else:
            blocks.append(current_n)
            current_n = 0
            x += 1
            require(y >= x, (word, index, x, y))
    blocks.append(current_n)
    require(x + y == 2 * n and y >= x, (word, x, y))
    return n, area, frozenset(cells), tuple(blocks)


def enumerate_paths(n: int) -> list[str]:
    result = []

    def visit(x: int, y: int, prefix: str) -> None:
        if len(prefix) == 2 * n:
            result.append(prefix)
            return
        visit(x, y + 1, prefix + "N")
        if x < y:
            visit(x + 1, y, prefix + "E")

    visit(0, 0, "")
    return result


def local_covers(word: str) -> list[str]:
    result = []
    for i in range(len(word) - 1):
        if word[i:i + 2] == "EN":
            result.append(word[:i] + "NE" + word[i + 2:])
    if word.endswith("E"):
        result.append(word[:-1] + "N")
    return result


def word_from_blocks(a: tuple[int, ...]) -> str:
    return "E".join("N" * value for value in a)


def validate_top(n: int, a: tuple[int, ...]) -> None:
    require(type(n) is int and n >= 2 and len(a) >= 2, (n, a))
    require(all(type(value) is int and value >= 0 for value in a), (n, a))
    e = len(a) - 1
    require(sum(a) == 2 * n - e and a[0] >= 2 and a[-1] >= 1, (n, a))
    for j in range(1, e + 1):
        require(sum(a[:j]) >= j + 1, (n, a, j))
    old = (a[0] - 1,) + a[1:-1] + (a[-1] - 1,)
    require(sum(old) == 2 * (n - 1) - e, (n, a, old))
    inspect_path(word_from_blocks(old))


def endpoints(n: int, a: tuple[int, ...]) -> tuple[str, str]:
    validate_top(n, a)
    old = (a[0] - 1,) + a[1:-1] + (a[-1] - 1,)
    old_word = word_from_blocks(old)
    return "NE" + old_word, "N" + old_word + "N"


def expected_rows(n: int, a: tuple[int, ...]) -> tuple[list[tuple[int, int]], ...]:
    validate_top(n, a)
    prefix = list(itertools.accumulate(a))
    rows = [[(0, j) for j in range(1, a[0])]]
    for row in range(1, len(a)):
        rows.append([(row, j) for j in range(prefix[row - 1], prefix[row])])
    return tuple(rows)


def coordinate_word(a: tuple[int, ...], counts: tuple[int, ...]) -> str:
    e = len(a) - 1
    require(len(counts) == e + 1 and 0 <= counts[0] < a[0], (a, counts))
    require(all(0 <= counts[i] <= a[i] for i in range(1, e + 1)), (a, counts))
    oldblocks = (a[0] - 1,) + a[1:-1]
    x = counts
    if x[e] < a[e]:
        blocks = [1 + x[0]]
        blocks += [oldblocks[i - 1] - x[i - 1] + x[i] for i in range(1, e + 1)]
        blocks += [a[e] - 1 - x[e]]
    else:
        blocks = [1 + x[0]]
        blocks += [oldblocks[i - 1] - x[i - 1] + x[i] for i in range(1, e)]
        blocks += [oldblocks[e - 1] - x[e - 1] + a[e]]
    require(min(blocks) >= 0, (a, counts, blocks))
    return word_from_blocks(tuple(blocks))


def round_robin(a: tuple[int, ...]) -> list[tuple[int, int]]:
    n = (sum(a) + len(a) - 1) // 2
    rows = expected_rows(n, a)
    indices = [0] * len(rows)
    result = []
    while len(result) < sum(map(len, rows)):
        for row in range(len(rows)):
            if indices[row] < len(rows[row]):
                result.append(rows[row][indices[row]])
                indices[row] += 1
    return result


def valid_slack(n: int, e: int, values: tuple[int, ...], ndn: bool = False) -> bool:
    if len(values) != e or any(type(x) is not int or x < 0 for x in values):
        return False
    if e == 0:
        return not ndn
    if any(values[j + 1] < values[j] - 1 for j in range(e - 1)):
        return False
    return values[-1] <= 2 * (n - e) - (2 if ndn else 0)


def slack_of(a: tuple[int, ...], ndn: bool = False) -> tuple[int, ...]:
    n = (sum(a) + len(a) - 1) // 2
    if ndn:
        validate_top(n, a)
    else:
        _, _, _, blocks = inspect_path(word_from_blocks(a))
        require(blocks == a, a)
    e = len(a) - 1
    if e == 0:
        return ()
    prefixes = list(itertools.accumulate(a))[:-1]
    shift = 2 if ndn else 1
    u = tuple(prefixes[j] - (j + shift) for j in range(e))
    require(valid_slack(n, e, u, ndn), (n, a, u))
    return u


def blocks_of(n: int, e: int, u: tuple[int, ...], ndn: bool = False) -> tuple[int, ...]:
    require(valid_slack(n, e, u, ndn), (n, e, u, ndn))
    if e == 0:
        return (2 * n,)
    first = (2 if ndn else 1) + u[0]
    middle = [1 + u[j] - u[j - 1] for j in range(1, e)]
    last = 2 * (n - e) - (1 if ndn else 0) - u[-1]
    return (first, *middle, last)


def slack_area(n: int, e: int, u: tuple[int, ...], ndn: bool = False) -> int:
    require(valid_slack(n, e, u, ndn), (n, e, u, ndn))
    return n * n if e == 0 else (n - e) ** 2 + sum(u) + (e if ndn else 0)


def legal_moves(n: int, e: int, u: tuple[int, ...], ndn: bool = False) -> list:
    require(valid_slack(n, e, u, ndn), (n, e, u, ndn))
    result = []
    for edge in range(e - 1):
        for direction in (1, -1):
            w = list(u)
            w[edge] -= direction
            w[edge + 1] += direction
            w = tuple(w)
            if valid_slack(n, e, w, ndn):
                result.append((edge, direction, w))
    return result


def iterated_blocks(b: tuple[int, ...], steps: int) -> tuple[int, ...]:
    inspect_path(word_from_blocks(b))
    a = list(b)
    a[0] += steps
    a[-1] += steps
    a = tuple(a)
    if steps:
        n0 = (sum(b) + len(b) - 1) // 2
        validate_top(n0 + steps, a)
    return a


def hash_word(digest, word: str) -> None:
    digest.update(word.encode("ascii"))
    digest.update(b"\0")


def interval_words(n: int, a: tuple[int, ...]) -> list[str]:
    order = round_robin(a)
    rows = expected_rows(n, a)
    row_of = {cell: row for row, cells in enumerate(rows) for cell in cells}
    counts = [0] * len(a)
    words = [coordinate_word(a, tuple(counts))]
    for cell in order:
        row = row_of[cell]
        counts[row] += 1
        words.append(coordinate_word(a, tuple(counts)))
    require(words[0] == endpoints(n, a)[0] and words[-1] == endpoints(n, a)[1], (n, a))
    return words


def expected_area_rows(max_n: int) -> list[dict]:
    reports = []
    for n in range(1, max_n + 1):
        paths = enumerate_paths(n)
        digest = hashlib.sha256()
        slides = 0
        for word in paths:
            _, area, _, a = inspect_path(word)
            e = len(a) - 1
            u = slack_of(a)
            require(blocks_of(n, e, u) == a, (n, word, a, u))
            require(slack_area(n, e, u) == area, (n, word, a, u, area))
            digest.update(json.dumps(list(u), separators=(",", ":")).encode("ascii"))
            digest.update(b"\0")
            for edge, direction, w in legal_moves(n, e, u):
                b = list(a)
                b[edge] -= direction
                b[edge + 1] += 2 * direction
                b[edge + 2] -= direction
                b = tuple(b)
                inspect_path(word_from_blocks(b))
                require(slack_of(b) == w, (n, a, edge, direction, b, w))
                slides += 1
            require(inspect_path("NE" + word)[1] == area, (n, word, area))
        reports.append({
            "n": n,
            "paths_checked": len(paths),
            "slack_roundtrips_checked": len(paths),
            "legal_adjacent_slides_checked": slides,
            "NE_prefix_area_preserved": True,
            "slack_sha256": digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    return reports


def expected_ndn_rows(max_n: int) -> list[dict]:
    reports = []
    for n in range(2, max_n + 1):
        digest = hashlib.sha256()
        stable_cases = slides = tops = 0
        for old_word in enumerate_paths(n - 1):
            _, old_area, _, old_a = inspect_path(old_word)
            if len(old_a) == 1:
                continue
            a = (old_a[0] + 1,) + old_a[1:-1] + (old_a[-1] + 1,)
            validate_top(n, a)
            tops += 1
            e = len(a) - 1
            v = slack_of(a, ndn=True)
            require(blocks_of(n, e, v, ndn=True) == a and slack_of(old_a) == v, (n, a, v))
            lower, upper = endpoints(n, a)
            R = 2 * n - e - 1
            require(inspect_path(lower)[1] == old_area, (n, a, lower, old_area))
            require(inspect_path(upper)[1] == old_area + R, (n, a, upper, old_area, R))
            require(slack_area(n, e, v, ndn=True) == old_area + R, (n, a, v))
            weighted = sum(i * a[i] for i in range(1, e + 1))
            for m in range(3):
                for r in range(5):
                    new_test = sum(v) + 2 * r + m == e * R
                    old_test = weighted == 2 * r + m - math.comb(e + 1, 2)
                    require(new_test == old_test, (n, a, v, m, r))
                    stable_cases += 1
            for edge, direction, w in legal_moves(n, e, v, ndn=True):
                b = list(a)
                b[edge] -= direction
                b[edge + 1] += 2 * direction
                b[edge + 2] -= direction
                b = tuple(b)
                validate_top(n, b)
                require(slack_of(b, ndn=True) == w, (n, a, edge, direction, b, w))
                slides += 1
            digest.update(json.dumps([list(a), list(v)], separators=(",", ":")).encode("ascii"))
            digest.update(b"\0")
        reports.append({
            "n": n,
            "NDN_tops_checked": tops,
            "stable_screen_comparisons": stable_cases,
            "legal_adjacent_slides_checked": slides,
            "endpoint_area_identity_checked": True,
            "signature_slack_sha256": digest.hexdigest(),
            "finite_regression_not_general_proof": True,
        })
    return reports


def expected_iteration_rows(base_max_n: int, steps: int) -> list[dict]:
    reports = []
    for n0 in range(1, base_max_n + 1):
        digest = hashlib.sha256()
        bases = chains = states = edges = 0
        for old in enumerate_paths(n0):
            _, m, _, b = inspect_path(old)
            e = len(b) - 1
            if e == 0:
                continue
            bases += 1
            chain = [old]
            r0 = Fraction(n0 * n0 - 2 * m, 2)
            for ell in range(1, steps + 1):
                n = n0 + ell
                a = iterated_blocks(b, ell)
                extension = interval_words(n, a)
                prefixed = ["NE" + word for word in chain[:-1]]
                for previous, current in zip(chain[:-1], prefixed):
                    require(inspect_path(previous)[1] == inspect_path(current)[1],
                            (n0, old, ell, previous, current))
                new_chain = prefixed + extension
                R = 2 * n - e - 1
                require(len(new_chain) == len(chain) + R, (n0, old, ell))
                areas = [inspect_path(word)[1] for word in new_chain]
                require(areas == list(range(m, m + len(new_chain))), (n0, old, ell))
                for lower, upper in zip(new_chain, new_chain[1:]):
                    require(upper in local_covers(lower), (n0, old, ell, lower, upper))
                    require(inspect_path(upper)[1] == inspect_path(lower)[1] + 1,
                            (lower, upper))
                require(inspect_path(new_chain[-1])[3] == a, (n0, old, ell))
                delta = ell * (2 * n0 - e) + ell * ell
                require(len(new_chain) == 1 + delta, (n0, old, ell))
                r = r0 + Fraction(ell * e, 2)
                require(len(new_chain) == n * n + 1 - 2 * r - 2 * m,
                        (n0, old, ell, len(new_chain), r, m))
                for word in new_chain:
                    hash_word(digest, word)
                digest.update(b"CHAIN\0")
                chain = new_chain
                chains += 1
                states += len(chain)
                edges += len(chain) - 1
        reports.append({
            "base_order": n0,
            "singleton_bases_checked": bases,
            "iterated_chains_checked": chains,
            "path_states_checked": states,
            "cover_edges_checked": edges,
            "chain_words_sha256": digest.hexdigest(),
            "official_chain_family_changed": False,
            "finite_regression_not_general_proof": True,
        })
    return reports


def expected_parameter_rows(max_n0: int, max_steps: int) -> list[dict]:
    reports = []
    for n0 in range(2, max_n0 + 1):
        checked = integral = half_integral = 0
        for e in range(1, n0 + 1):
            for m in range(4):
                for twice_r in range(15):
                    r0 = Fraction(twice_r, 2)
                    length = n0 * n0 + 1 - 2 * r0 - 2 * m
                    if length < 1 or length.denominator != 1:
                        continue
                    length = int(length)
                    for steps in range(max_steps + 1):
                        delta = steps * (2 * n0 - e) + steps * steps
                        n = n0 + steps
                        r = r0 + Fraction(steps * e, 2)
                        L = length + delta
                        require(L == n * n + 1 - 2 * r - 2 * m,
                                (n0, e, m, length, r0, steps))
                        integer = ((2 * r0 + steps * e) % 2 == 0)
                        require(integer == (r.denominator == 1), (n0, e, r0, steps, r))
                        checked += 1
                        integral += int(integer)
                        half_integral += int(not integer)
        reports.append({
            "base_order": n0,
            "closed_form_records_checked": checked,
            "integral_r_records": integral,
            "half_integral_r_records": half_integral,
            "integrality_test": "(2*r0+steps*e) mod 2 == 0",
            "chain_existence_requires_integral_r": False,
        })
    return reports


def isolated_family(e: int) -> dict:
    n = e + 1
    isolated = (2, 2, 1) + (0,) * (e - 3)
    other = (0, 2, 2, 1) + (0,) * (e - 4)
    a = blocks_of(n, e, isolated, ndn=True)
    b = blocks_of(n, e, other, ndn=True)
    area = slack_area(n, e, isolated, ndn=True)
    require(area == slack_area(n, e, other, ndn=True) == e + 6, (e, a, b, area))
    require(a != b and not legal_moves(n, e, isolated, ndn=True), (e, a))
    return {
        "n": n,
        "e": e,
        "area": area,
        "isolated_slack": isolated,
        "other_slack": other,
        "isolated_signature": a,
        "other_signature": b,
        "other_legal_moves": len(legal_moves(n, e, other, ndn=True)),
    }


def fiber_components(n: int, e: int, area: int) -> tuple[int, list[int]]:
    vectors = set()
    for old in enumerate_paths(n - 1):
        _, _, _, old_a = inspect_path(old)
        if len(old_a) == 1:
            continue
        a = (old_a[0] + 1,) + old_a[1:-1] + (old_a[-1] + 1,)
        if len(a) != e + 1:
            continue
        v = slack_of(a, ndn=True)
        if slack_area(n, e, v, ndn=True) == area:
            vectors.add(v)
    unseen = set(vectors)
    sizes = []
    while unseen:
        seed = min(unseen)
        unseen.remove(seed)
        queue = [seed]
        component = {seed}
        for v in queue:
            for _, _, w in legal_moves(n, e, v, ndn=True):
                if w in unseen:
                    unseen.remove(w)
                    component.add(w)
                    queue.append(w)
        sizes.append(len(component))
    return len(vectors), sorted(sizes, reverse=True)


def expected_isolated_report(max_e: int, component_max_e: int) -> dict:
    digest = hashlib.sha256()
    for e in range(5, max_e + 1):
        row = isolated_family(e)
        require(row["other_legal_moves"] >= 1, row)
        digest.update(json.dumps([list(row["isolated_signature"]), list(row["other_signature"])],
                                 separators=(",", ":")).encode("ascii"))
        digest.update(b"\0")
    components = []
    for e in range(5, component_max_e + 1):
        size, sizes = fiber_components(e + 1, e, e + 6)
        isolated = isolated_family(e)
        require(size >= 2 and 1 in sizes, (e, size, sizes))
        components.append({
            "e": e,
            "n": e + 1,
            "area": e + 6,
            "fiber_size": size,
            "adjacent_slide_component_sizes": sizes,
            "isolated_signature": list(isolated["isolated_signature"]),
        })
    return {
        "general_family_records_checked": max_e - 4,
        "max_e": max_e,
        "all_have_no_legal_adjacent_transfer_from_isolated_top": True,
        "all_have_a_distinct_same_area_legal_NDN_top": True,
        "family_signatures_sha256": digest.hexdigest(),
        "small_fiber_components": components,
        "does_not_exclude_global_or_cross_E_moves": True,
        "finite_components_not_general_proof": True,
    }


def expected_representatives() -> dict:
    smallest = isolated_family(5)
    old = "NENN"
    _, area, _, b = inspect_path(old)
    require(b == (1, 2) and area == 1, (old, b, area))
    records = [{"steps": 0, "n": 2, "signature": [1, 2], "L": 1, "r": "1", "top_area": 1}]
    for steps in (1, 2):
        n = 2 + steps
        delta = steps * (2 * 2 - 1) + steps * steps
        L = 1 + delta
        r = Fraction(1) + Fraction(steps, 2)
        a = iterated_blocks(b, steps)
        require(inspect_path(word_from_blocks(a))[1] == L, (steps, a, L))
        lengths = [b[0] + steps - 1, b[-1] + steps]
        require(lengths == [len(row) for row in expected_rows(n, a)], (steps, lengths))
        extensions = math.factorial(sum(lengths)) // math.prod(
            math.factorial(size) for size in lengths)
        records.append({
            "steps": steps,
            "n": n,
            "signature": list(a),
            "L": L,
            "r": str(r),
            "top_area": L,
            "root_row_lengths": lengths,
            "linear_extensions": extensions,
        })
    require(records[1]["r"] == "3/2" and records[2]["r"] == "2", records)
    return {
        "smallest_disconnected_fiber": {
            key: (list(value) if isinstance(value, tuple) else value)
            for key, value in smallest.items()
        },
        "odd_E_two_step_example": {
            "base_word": old,
            "base_m": 1,
            "records": records,
            "odd_step_chain_exists_with_half_integer_r": True,
        },
    }


def verify(path: Path) -> dict:
    raw = json.loads(path.read_text(encoding="utf-8"))
    require(isinstance(raw, dict) and isinstance(raw.get("metadata"), dict), path)
    metadata = raw["metadata"]
    require(metadata.get("witness_kind") == "E_slack_iterated_NDN", path)
    require(metadata.get("round") == 29, path)
    require(metadata.get("construction_reads_target_coefficients") is False, path)
    require(metadata.get("solver_used") is False, path)
    require(metadata.get("new_chains_added_to_official_family") == 0, path)
    require(metadata.get("chain_count_or_coverage_changed") is False, path)
    require(metadata.get("iterated_chains_require_integral_r") is False, path)
    require(metadata.get("adjacent_slides_connect_every_area_fiber") is False, path)
    require(metadata.get("isolated_example_excludes_global_or_cross_E_moves") is False, path)
    require(metadata.get("stable_endpoint_test_proves_chain_existence") is False, path)
    require(metadata.get("complete_stable_zone") is False, path)
    require(metadata.get("complete_path_decomposition") is False, path)
    require(metadata.get("natural_area_partner_found") is False, path)
    ranges = metadata.get("ranges", {})
    max_n = ranges.get("area_and_NDN_max_n")
    base_max_n = ranges.get("iteration_base_max_n")
    steps = ranges.get("iteration_steps")
    parameter_max_n0 = ranges.get("parameter_max_n0")
    parameter_steps = ranges.get("parameter_steps")
    isolated_max_e = ranges.get("isolated_max_e")
    component_max_e = ranges.get("component_max_e")
    require(all(type(x) is int for x in (max_n, base_max_n, steps, parameter_max_n0,
                                         parameter_steps, isolated_max_e, component_max_e)), ranges)
    expected = {
        "area_slack_regression": expected_area_rows(max_n),
        "NDN_slack_regression": expected_ndn_rows(max_n),
        "iterated_chain_regression": expected_iteration_rows(base_max_n, steps),
        "parameter_closed_form_regression": expected_parameter_rows(
            parameter_max_n0, parameter_steps),
        "isolated_fiber_regression": expected_isolated_report(isolated_max_e, component_max_e),
        "representative_examples": expected_representatives(),
    }
    for key, value in expected.items():
        require(raw.get(key) == value, f"见证字段与独立重算不一致：{key}")
    return {
        "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "area_paths_checked": sum(row["paths_checked"] for row in expected["area_slack_regression"]),
        "NDN_tops_checked": sum(row["NDN_tops_checked"] for row in expected["NDN_slack_regression"]),
        "stable_screen_comparisons": sum(
            row["stable_screen_comparisons"] for row in expected["NDN_slack_regression"]),
        "iterated_chains_checked": sum(
            row["iterated_chains_checked"] for row in expected["iterated_chain_regression"]),
        "iterated_chain_states_checked": sum(
            row["path_states_checked"] for row in expected["iterated_chain_regression"]),
        "iterated_cover_edges_checked": sum(
            row["cover_edges_checked"] for row in expected["iterated_chain_regression"]),
        "parameter_records_checked": sum(
            row["closed_form_records_checked"] for row in expected["parameter_closed_form_regression"]),
        "isolated_family_records_checked": expected["isolated_fiber_regression"][
            "general_family_records_checked"],
        "new_chains_added_to_official_family": 0,
        "target_polynomial_read": False,
        "project_modules_imported": False,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    if args.sha256 is not None:
        actual = hashlib.sha256(args.witness.read_bytes()).hexdigest()
        require(actual == args.sha256.lower(), (actual, args.sha256))
    print(json.dumps(verify(args.witness), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
