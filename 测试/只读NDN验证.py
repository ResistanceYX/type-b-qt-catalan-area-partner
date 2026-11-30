#!/usr/bin/env python3
"""只读复核 见证/坐标/ndn-coordinates.json；不导入项目模块、不读取目标、不写文件。

仅用 Python 标准库独立实现 Type B 路径、area、根理想、局部覆盖、根行、
根数坐标和全部行交错。所有检查均显式抛错，python3 -O 不会跳过验证。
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


def path_cells(word: str) -> frozenset[tuple[int, int]]:
    return inspect_path(word)[2]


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
    """独立转写成果.md §32.4 的根数坐标，包括末行完成分支。"""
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


def block_order(a: tuple[int, ...], permutation: tuple[int, ...], force_first: bool) -> list:
    n = (sum(a) + len(a) - 1) // 2
    rows = expected_rows(n, a)
    first = (0, 1)
    result = [cell for row in permutation for cell in rows[row]
              if not (force_first and cell == first)]
    return ([first] if force_first else []) + result


def round_robin(a: tuple[int, ...], reverse: bool) -> list:
    n = (sum(a) + len(a) - 1) // 2
    rows = expected_rows(n, a)
    order = list(range(len(rows)))
    if reverse:
        order.reverse()
    indices = [0] * len(rows)
    result = []
    while len(result) < sum(map(len, rows)):
        for row in order:
            if indices[row] < len(rows[row]):
                result.append(rows[row][indices[row]])
                indices[row] += 1
    return result


def deterministic_orders(a: tuple[int, ...]) -> tuple[list, list, list, list]:
    rows = tuple(range(len(a)))
    return (
        block_order(a, rows, False),
        block_order(a, tuple(reversed(rows)), False),
        round_robin(a, False),
        round_robin(a, True),
    )


def all_shuffles(a: tuple[int, ...]):
    n = (sum(a) + len(a) - 1) // 2
    rows = expected_rows(n, a)
    lengths = tuple(map(len, rows))
    counts = [0] * len(rows)
    order = []

    def visit():
        if len(order) == sum(lengths):
            yield list(order)
            return
        for row, size in enumerate(lengths):
            if counts[row] == size:
                continue
            order.append(rows[row][counts[row]])
            counts[row] += 1
            yield from visit()
            counts[row] -= 1
            order.pop()

    yield from visit()


def multinomial(a: tuple[int, ...], first_nn: bool = False) -> int:
    n = (sum(a) + len(a) - 1) // 2
    sizes = [len(row) for row in expected_rows(n, a)]
    total = sum(sizes)
    if first_nn:
        sizes[0] -= 1
        total -= 1
    return math.factorial(total) // math.prod(math.factorial(size) for size in sizes)


def hash_word(digest, word: str) -> None:
    digest.update(word.encode("ascii"))
    digest.update(b"\0")


def replay(n: int, a: tuple[int, ...], order: list, digest=None) -> int:
    lower, upper = endpoints(n, a)
    rows = expected_rows(n, a)
    expected = [cell for row in rows for cell in row]
    require(len(order) == len(expected) and set(order) == set(expected), (n, a, order))
    counts = [0] * len(rows)
    current = lower
    n0, current_area, current_cells, _ = inspect_path(current)
    require(n0 == n and coordinate_word(a, tuple(counts)) == current, (n, a, current))
    states = 1
    if digest is not None:
        hash_word(digest, current)
    for root in order:
        row = root[0]
        require(0 <= row < len(rows) and counts[row] < len(rows[row])
                and rows[row][counts[row]] == root, (n, a, counts, root))
        candidates = []
        for cover in local_covers(current):
            _, cover_area, cover_cells, _ = inspect_path(cover)
            require(cover_area == current_area + 1, (current, cover))
            if cover_cells - current_cells == {root}:
                candidates.append((cover, cover_area, cover_cells))
        require(len(candidates) == 1, (n, a, current, root, candidates))
        current, current_area, current_cells = candidates[0]
        counts[row] += 1
        predicted = coordinate_word(a, tuple(counts))
        require(current == predicted, (n, a, counts, current, predicted))
        states += 1
        if digest is not None:
            hash_word(digest, current)
    require(current == upper and states == 2 * n - (len(a) - 1), (n, a, current, upper, states))
    return states


def tops_through(max_n: int) -> dict[int, list[tuple[int, ...]]]:
    result = {n: [] for n in range(3, max_n + 1)}
    for n in range(3, max_n + 1):
        for old in enumerate_paths(n - 1):
            _, _, _, old_blocks = inspect_path(old)
            if len(old_blocks) == 1:
                continue
            a = (old_blocks[0] + 1,) + old_blocks[1:-1] + (old_blocks[-1] + 1,)
            validate_top(n, a)
            result[n].append(a)
    return result


def verify_area_rows(raw: object, max_n: int) -> dict:
    require(isinstance(raw, list) and len(raw) == max_n, "area_regression 长度错误")
    total = 0
    two_e_total = 0
    for n in range(1, max_n + 1):
        paths = enumerate_paths(n)
        two_e = 0
        for word in paths:
            order, area, _, a = inspect_path(word)
            e = len(a) - 1
            formula = n * n - math.comb(e + 1, 2) - sum(i * a[i] for i in range(1, e + 1))
            require(order == n and area == formula, (n, word, a, area, formula))
            if e == 2:
                two_e += 1
                require(area == n * n - 3 - a[1] - 2 * a[2], (n, word, a, area))
        require(len(paths) == math.comb(2 * n, n), (n, len(paths)))
        expected = {
            "n": n,
            "paths_checked": len(paths),
            "two_E_specializations_checked": two_e,
            "area_formula_matches": True,
            "finite_regression_not_general_proof": True,
        }
        require(raw[n - 1] == expected, (n, raw[n - 1], expected))
        total += len(paths)
        two_e_total += two_e
    return {"paths": total, "two_E": two_e_total}


def verify_ndn_rows(raw: object, tops: dict[int, list[tuple[int, ...]]], max_n: int) -> dict:
    require(isinstance(raw, list) and len(raw) == max_n - 2, "NDN_regression 长度错误")
    total_tops = total_shuffles = total_states = total_roots = 0
    for n in range(3, max_n + 1):
        top_digest = hashlib.sha256()
        row_digest = hashlib.sha256()
        word_digest = hashlib.sha256()
        states = shuffles = roots_checked = 0
        for a in tops[n]:
            lower, upper = endpoints(n, a)
            rows = expected_rows(n, a)
            low_n, _, low_cells, _ = inspect_path(lower)
            high_n, _, high_cells, high_blocks = inspect_path(upper)
            require(low_n == high_n == n and high_blocks == a, (n, a, lower, upper))
            difference = high_cells - low_cells
            require(difference == {cell for row in rows for cell in row}, (n, a, rows))
            require([len(row) for row in rows] == [a[0] - 1] + list(a[1:]), (n, a, rows))
            top_digest.update(json.dumps(list(a), separators=(",", ":")).encode("ascii"))
            top_digest.update(b"\0")
            row_digest.update(json.dumps(rows, separators=(",", ":")).encode("ascii"))
            row_digest.update(b"\0")
            roots_checked += len(difference)
            for order in deterministic_orders(a):
                states += replay(n, a, order, word_digest)
                shuffles += 1
            forced = block_order(a, tuple(range(len(a))), True)
            require(forced[0] == (0, 1) and len(forced) == len(difference), (n, a))
        expected = {
            "n": n,
            "tops_checked": len(tops[n]),
            "roots_checked": roots_checked,
            "deterministic_shuffles_checked": shuffles,
            "root_count_states_checked": states,
            "top_signatures_sha256": top_digest.hexdigest(),
            "root_rows_sha256": row_digest.hexdigest(),
            "coordinate_words_sha256": word_digest.hexdigest(),
            "root_difference_and_local_covers_match": True,
            "root_count_formula_matches": True,
            "finite_regression_not_general_proof": True,
        }
        require(raw[n - 3] == expected, (n, raw[n - 3], expected))
        total_tops += len(tops[n])
        total_shuffles += shuffles
        total_states += states
        total_roots += roots_checked
    if max_n >= 9:
        require(total_tops == 17567, total_tops)
    return {"tops": total_tops, "shuffles": total_shuffles,
            "states": total_states, "roots": total_roots}


def verify_exhaustive_rows(
    raw: object, tops: dict[int, list[tuple[int, ...]]], max_n: int
) -> dict:
    require(isinstance(raw, list) and len(raw) == max_n - 2,
            "exhaustive_shuffle_regression 长度错误")
    total_extensions = total_first = total_states = 0
    for n in range(3, max_n + 1):
        digest = hashlib.sha256()
        extensions = first = states = 0
        for a in tops[n]:
            per_top = per_first = 0
            for order in all_shuffles(a):
                per_top += 1
                if order[0] == (0, 1):
                    per_first += 1
                states += replay(n, a, order, digest)
            require(per_top == multinomial(a), (n, a, per_top, multinomial(a)))
            require(per_first == multinomial(a, True), (n, a, per_first))
            extensions += per_top
            first += per_first
        expected = {
            "n": n,
            "tops_checked": len(tops[n]),
            "linear_extensions_exhausted": extensions,
            "first_NN_linear_extensions_exhausted": first,
            "root_count_states_checked": states,
            "coordinate_words_sha256": digest.hexdigest(),
            "multinomial_counts_match": True,
            "all_interleavings_saturated": True,
            "finite_regression_not_general_proof": True,
        }
        require(raw[n - 3] == expected, (n, raw[n - 3], expected))
        total_extensions += extensions
        total_first += first
        total_states += states
    if max_n == 6:
        require(total_extensions == 124994 and total_states == 1079965,
                (total_extensions, total_states))
    return {"extensions": total_extensions, "first_NN": total_first, "states": total_states}


def verify_parameter_rows(raw: object, max_n: int) -> dict:
    require(isinstance(raw, list) and len(raw) == max_n - 2, "parameter_regression 长度错误")
    even_total = odd_total = 0
    for n in range(3, max_n + 1):
        even = odd = 0
        for e in range(1, n):
            for m in range(5):
                for r in range(9):
                    length = (n - 1) ** 2 + 1 - 2 * r - 2 * m
                    if length < 1:
                        continue
                    new_length = length + 2 * n - e - 1
                    new_r = Fraction(r) + Fraction(e, 2)
                    new_k = Fraction(m + r) + Fraction(e, 2)
                    require(new_length == n * n + 1 - 2 * new_r - 2 * m,
                            (n, e, m, length, r, new_length, new_r))
                    require((new_r.denominator == 1) == (e % 2 == 0), (n, e, new_r))
                    if e % 2:
                        odd += 1
                        require(new_r.denominator == new_k.denominator == 2, (n, e, new_r, new_k))
                    else:
                        even += 1
        expected = {
            "n": n,
            "even_E_steps_checked": even,
            "odd_E_steps_checked": odd,
            "integer_r_exactly_for_even_E": True,
            "scope": "successive fixed-E NDN lifting with unchanged m",
        }
        require(raw[n - 3] == expected, (n, raw[n - 3], expected))
        even_total += even
        odd_total += odd
    return {"even": even_total, "odd": odd_total}


def verify_representatives(raw: object) -> int:
    require(isinstance(raw, list) and len(raw) >= 3, "representative_coordinates 缺失")
    corrected_example = False
    states_checked = 0
    for record in raw:
        require(isinstance(record, dict), record)
        n = record.get("n")
        a = tuple(record.get("signature", []))
        validate_top(n, a)
        lower, upper = endpoints(n, a)
        require(record.get("lower") == lower and record.get("upper") == upper, record)
        rows = expected_rows(n, a)
        require(record.get("root_rows") == [[list(cell) for cell in row] for row in rows], record)
        require(record.get("linear_extensions") == multinomial(a), record)
        require(record.get("first_NN_linear_extensions") == multinomial(a, True), record)
        states = record.get("states")
        require(isinstance(states, list) and states, record)
        for state in states:
            counts = tuple(state.get("counts", []))
            word = coordinate_word(a, counts)
            order, area, _, _ = inspect_path(word)
            require(order == n and state.get("word") == word and state.get("area") == area,
                    (n, a, state, word, area))
            states_checked += 1
            if n == 3 and a == (2, 1, 1) and counts == (1, 0, 0):
                require(word == "NNEENE", state)
                corrected_example = True
    require(corrected_example, "缺少第28轮遗漏 N 块错误的固定回归样例")
    return states_checked


def verify_witness(path: str | Path, expected_sha256: str | None = None) -> dict:
    path = Path(path)
    raw_bytes = path.read_bytes()
    digest = hashlib.sha256(raw_bytes).hexdigest()
    if expected_sha256 is not None:
        require(digest == expected_sha256.lower(), (digest, expected_sha256.lower()))
    raw = json.loads(raw_bytes)
    require(isinstance(raw, dict), "见证顶层不是对象")
    metadata = raw.get("metadata")
    require(isinstance(metadata, dict), "缺 metadata")
    require(metadata.get("witness_kind") == "arbitrary_E_NDN_coordinates"
            and metadata.get("round") == 28
            and metadata.get("updated_on") == "2026-11-29", "见证类型或轮次错误")
    require(metadata.get("construction_reads_target_coefficients") is False
            and metadata.get("solver_used") is False, "构造来源标记错误")
    require(metadata.get("finite_regressions_are_not_general_proofs") is True
            and metadata.get("stable_endpoint_test_proves_chain_existence") is False
            and metadata.get("odd_E_obstruction_excludes_other_recurrences") is False,
            "证据边界标记错误")
    require(metadata.get("new_chains_added") == 0
            and metadata.get("chain_count_or_coverage_changed") is False
            and metadata.get("complete_stable_zone") is False
            and metadata.get("complete_path_decomposition") is False
            and metadata.get("natural_area_partner_found") is False,
            "不得借坐标理论增加链数或宣称解决原问题")
    ranges = metadata.get("ranges")
    require(isinstance(ranges, dict), "缺 ranges")
    area_max = ranges.get("area_max_n")
    ndn_max = ranges.get("NDN_max_n")
    exhaustive_max = ranges.get("exhaustive_max_n")
    parameter_max = ranges.get("parameter_max_n")
    require(type(area_max) is int and type(ndn_max) is int and area_max == ndn_max >= 3,
            ranges)
    require(type(exhaustive_max) is int and 3 <= exhaustive_max <= min(6, ndn_max), ranges)
    require(type(parameter_max) is int and parameter_max >= 3, ranges)

    area = verify_area_rows(raw.get("area_regression"), area_max)
    tops = tops_through(ndn_max)
    ndn = verify_ndn_rows(raw.get("NDN_regression"), tops, ndn_max)
    exhaustive = verify_exhaustive_rows(
        raw.get("exhaustive_shuffle_regression"), tops, exhaustive_max)
    parameters = verify_parameter_rows(raw.get("parameter_regression"), parameter_max)
    representative_states = verify_representatives(raw.get("representative_coordinates"))
    return {
        "sha256": digest,
        "area_paths_checked": area["paths"],
        "two_E_specializations_checked": area["two_E"],
        "NDN_tops_checked": ndn["tops"],
        "NDN_roots_checked": ndn["roots"],
        "deterministic_shuffles_checked": ndn["shuffles"],
        "deterministic_states_checked": ndn["states"],
        "exhaustive_linear_extensions_checked": exhaustive["extensions"],
        "first_NN_linear_extensions_checked": exhaustive["first_NN"],
        "exhaustive_states_checked": exhaustive["states"],
        "even_E_parameter_steps_checked": parameters["even"],
        "odd_E_parameter_steps_checked": parameters["odd"],
        "representative_states_checked": representative_states,
        "new_chains_added": 0,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256", help="可选：同时核对待读文件的 SHA-256")
    args = parser.parse_args()
    print(json.dumps(verify_witness(args.witness, args.sha256), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
