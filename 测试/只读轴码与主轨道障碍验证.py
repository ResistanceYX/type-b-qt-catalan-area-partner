#!/usr/bin/env python3
"""第43轮独立只读验证：轴位置、Lehmer 码、q-阶乘和主轨道障碍。

仅使用 Python 标准库；不导入项目模块，不读取目标，不写文件。
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import itertools
import json
import math
from pathlib import Path


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def digest_update(digest, value):
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def validate_order(n):
    require(type(n) is int and n >= 1, n)


def poset(n):
    validate_order(n)
    return frozenset((i, j) for i in range(n) for j in range(i + 1, 2 * n - i))


def axis(n):
    validate_order(n)
    return frozenset((i, 2 * n - 1 - i) for i in range(n))


def diagonal_size(n, r):
    validate_order(n)
    require(type(r) is int and 0 <= r <= 2 * n - 2, (n, r))
    return n - (r + 1) // 2


def diagonal(n, r):
    validate_order(n)
    require(type(r) is int and 0 <= r <= 2 * n - 2, (n, r))
    difference = r + 1
    count = (2 * n - 1 - difference) // 2 + 1
    cells = tuple((i, i + difference) for i in range(count))
    require(len(cells) == diagonal_size(n, r), (n, r))
    return cells


def scanned_diagonal(n, r):
    return tuple(sorted((i, j) for i, j in poset(n) if j - i == r + 1))


def validate_code(n, code):
    validate_order(n)
    code = tuple(code)
    require(len(code) == n, (n, "code length"))
    for s, value in enumerate(code):
        require(type(value) is int and 0 <= value < n - s, (n, s, value))
    return code


def choice_from_code(n, code):
    code = validate_code(n, code)
    blocks = []
    for r in range(2 * n - 1):
        cells = diagonal(n, r)
        if r % 2:
            blocks.append(cells)
            continue
        axis_members = [cell for cell in cells if cell in axis(n)]
        require(len(axis_members) == 1, (n, r))
        off_axis = tuple(cell for cell in cells if cell not in axis(n))
        position = code[r // 2]
        blocks.append(off_axis[:position] + (axis_members[0],) + off_axis[position:])
    return tuple(blocks)


def code_from_choice(n, choice):
    validate_order(n)
    require(len(choice) == 2 * n - 1, n)
    code = []
    for r, block in enumerate(choice):
        cells = diagonal(n, r)
        require(len(block) == len(cells) and set(block) == set(cells), (n, r))
        positions = [i for i, cell in enumerate(block) if cell in axis(n)]
        require(len(positions) == (0 if r % 2 else 1), (n, r))
        if r % 2 == 0:
            code.append(positions[0])
    return validate_code(n, code)


def jumps_from_choice(n, choice):
    code_from_choice(n, choice)
    jumps = tuple(1 if cell in axis(n) else 2 for block in choice for cell in block)
    require(len(jumps) == n * n and jumps.count(1) == n, n)
    return jumps


def code_from_jumps(n, jumps):
    validate_order(n)
    jumps = tuple(jumps)
    require(len(jumps) == n * n and set(jumps) <= {1, 2}, n)
    code = []
    offset = 0
    for r in range(2 * n - 1):
        size = diagonal_size(n, r)
        block = jumps[offset:offset + size]
        offset += size
        if r % 2:
            require(set(block) == {2}, (n, r, block))
        else:
            require(block.count(1) == 1 and block.count(2) == size - 1, (n, r, block))
            code.append(block.index(1))
    require(offset == n * n, n)
    return validate_code(n, code)


def permutation_from_code(code):
    code = tuple(code)
    n = len(code)
    require(n >= 1, "empty code")
    validate_code(n, code)
    available = list(range(1, n + 1))
    result = []
    for value in code:
        require(value < len(available), (code, value))
        result.append(available.pop(value))
    return tuple(result)


def code_from_permutation(permutation):
    permutation = tuple(permutation)
    n = len(permutation)
    require(n >= 1 and set(permutation) == set(range(1, n + 1)), permutation)
    return validate_code(n, tuple(
        sum(permutation[j] < permutation[i] for j in range(i + 1, n))
        for i in range(n)
    ))


def inversion_count(permutation):
    permutation = tuple(permutation)
    n = len(permutation)
    require(n >= 1 and set(permutation) == set(range(1, n + 1)), permutation)
    return sum(permutation[i] > permutation[j]
               for i in range(n) for j in range(i + 1, n))


def fibre_count(n):
    validate_order(n)
    return math.prod(math.factorial(h) ** 2 for h in range(1, n))


def refinement_count(n):
    validate_order(n)
    return math.factorial(n) * fibre_count(n)


def q_factorial(n):
    validate_order(n)
    coefficients = [1]
    for m in range(1, n + 1):
        updated = [0] * (len(coefficients) + m - 1)
        for exponent, coefficient in enumerate(coefficients):
            for j in range(m):
                updated[exponent + j] += coefficient
        coefficients = updated
    require(sum(coefficients) == math.factorial(n), n)
    return coefficients


def area_of_word(word):
    n = len(word) // 2
    require(len(word) == 2 * n and set(word) <= {"N", "E"}, word)
    x = y = 0
    result = 0
    for step in word:
        if step == "N":
            cap = y if y < n else 2 * n - y
            result += cap - x
            y += 1
        else:
            x += 1
        require(y >= x, word)
    require(x + y == 2 * n, word)
    return result


def companion_obstruction(n):
    validate_order(n)
    require(n >= 9, n)
    q = n - 3
    word = "N" * (2 * n - 4) + "ENEN"
    # 独立重算 companion_top(q,n)=N^(n+q-1) E N E N^(n-q-2)。
    companion_top = "N" * (n + q - 1) + "E" + "N" + "E" + "N" * (n - q - 2)
    require(companion_top == word, n)
    # 独立重算 W_(n,r)=N^(r+1) A_(2n-r-1)，r=2n-5。
    r = 2 * n - 5
    alternating = "".join("E" if i % 2 == 0 else "N" for i in range(2 * n - r - 1))
    require("N" * (r + 1) + alternating == word, n)
    require(area_of_word(word) == n * n - 6, n)
    require(word.count("N") - n == n - 2, n)
    m, length, center = 2, (n - 1) ** 2 + 2 * q - 2, n - q - 1
    require((m, length, center) == (2, n * n - 7, 2), n)
    require(m + length - 1 == n * n - 6, n)
    return {
        "n": n,
        "q": q,
        "current_chain_name": f"K{q}",
        "word": word,
        "principal_band_index": r,
        "area": n * n - 6,
        "axis_count": n - 2,
        "companion_parameters": {"m": m, "L": length, "r": center},
        "every_band_refinement_contains_word": True,
        "fixed_other_current_chains_obstructed": True,
        "reallocation_or_other_chain_families_excluded": False,
    }


def closed_regression(max_n=80):
    require(type(max_n) is int and 1 <= max_n <= 80, max_n)
    previous_fibre = None
    for n in range(1, max_n + 1):
        fibre = fibre_count(n)
        require(math.factorial(n) * fibre == refinement_count(n), n)
        if previous_fibre is not None:
            require(fibre == previous_fibre * math.factorial(n - 1) ** 2, n)
        previous_fibre = fibre
        coefficients = q_factorial(n)
        require(len(coefficients) == n * (n - 1) // 2 + 1, n)
        require(coefficients == coefficients[::-1], n)
        require(coefficients[0] == coefficients[-1] == 1, n)
        first_code = (0,) * n
        last_code = tuple(n - s - 1 for s in range(n))
        first = choice_from_code(n, first_code)
        last = choice_from_code(n, last_code)
        require(code_from_choice(n, first) == first_code, n)
        require(code_from_choice(n, last) == last_code, n)
        require(permutation_from_code(first_code) == tuple(range(1, n + 1)), n)
        require(permutation_from_code(last_code) == tuple(range(n, 0, -1)), n)
        require(inversion_count(permutation_from_code(last_code)) == n * (n - 1) // 2, n)
        require(code_from_jumps(n, jumps_from_choice(n, first)) == first_code, n)
    for n in range(9, max_n + 1):
        companion_obstruction(n)


def permutation_histogram(n):
    counter = collections.Counter()
    checked = 0
    for permutation in itertools.permutations(range(1, n + 1)):
        code = code_from_permutation(permutation)
        require(permutation_from_code(code) == permutation, (n, permutation))
        inversions = inversion_count(permutation)
        require(inversions == sum(code), (n, permutation, code))
        counter[inversions] += 1
        checked += 1
    require(checked == math.factorial(n), n)
    expected = q_factorial(n)
    require([counter[i] for i in range(len(expected))] == expected, n)
    return counter, checked


def is_ideal_after_addition(current, cell, below):
    candidate = current | {cell}
    return cell not in current and below[cell] <= candidate


def exhaustive_regression(n):
    validate_order(n)
    require(n <= 4, n)
    cells = poset(n)
    below = {
        p: frozenset(q for q in cells
                     if q[0] >= p[0] and q[1] <= p[1] and q != p)
        for p in cells
    }
    permutations = [list(itertools.permutations(diagonal(n, r)))
                    for r in range(2 * n - 1)]
    record_digest = hashlib.sha256()
    root_orders = set()
    jump_sequences = set()
    fibres = collections.defaultdict(int)
    chain_inversions = collections.Counter()
    checked = 0
    for choice in itertools.product(*permutations):
        code = code_from_choice(n, choice)
        permutation = permutation_from_code(code)
        require(code_from_permutation(permutation) == code, (n, code))
        inversions = inversion_count(permutation)
        require(inversions == sum(code), (n, code))
        jumps = jumps_from_choice(n, choice)
        require(code_from_jumps(n, jumps) == code, (n, code))
        current = frozenset()
        sizes = [0]
        for cell in (cell for block in choice for cell in block):
            require(is_ideal_after_addition(current, cell, below), (n, cell))
            current = current | {cell}
            sizes.append(len(current))
        require(sizes == list(range(n * n + 1)) and current == cells, n)
        root_order = tuple(cell for block in choice for cell in block)
        require(root_order not in root_orders, n)
        root_orders.add(root_order)
        jump_sequences.add(jumps)
        fibres[code] += 1
        chain_inversions[inversions] += 1
        digest_update(record_digest, {
            "code": list(code),
            "permutation": list(permutation),
            "inversions": inversions,
            "jumps": list(jumps),
        })
        checked += 1
    expected_fibre = fibre_count(n)
    require(set(fibres.values()) == {expected_fibre}, n)
    require(len(fibres) == math.factorial(n), n)
    require(checked == len(root_orders) == refinement_count(n), n)
    require(len(jump_sequences) == math.factorial(n), n)
    expected = q_factorial(n)
    require([chain_inversions[i] for i in range(len(expected))]
            == [expected_fibre * value for value in expected], n)
    return {
        "refinements_checked": checked,
        "distinct_root_orders": len(root_orders),
        "distinct_folded_jump_sequences": len(jump_sequences),
        "code_fibres": [
            {"code": list(code), "count": fibres[code]}
            for code in sorted(fibres)
        ],
        "refinement_inversion_histogram": [chain_inversions[i] for i in range(len(expected))],
        "records_sha256": record_digest.hexdigest(),
        "all_chains_saturated": True,
        "all_code_fibres_have_expected_size": True,
    }


def order_record(n, exhaustive=False):
    validate_order(n)
    for r in range(2 * n - 1):
        require(diagonal(n, r) == scanned_diagonal(n, r), (n, r))
    histogram, permutations_checked = permutation_histogram(n)
    coefficients = q_factorial(n)
    first_code = (0,) * n
    last_code = tuple(n - s - 1 for s in range(n))
    return {
        "n": n,
        "diagonal_sizes": [diagonal_size(n, r) for r in range(2 * n - 1)],
        "axis_code_count": math.factorial(n),
        "code_fibre_multiplicity": fibre_count(n),
        "q_factorial_coefficients": coefficients,
        "permutation_inversion_histogram": [histogram[i] for i in range(len(coefficients))],
        "permutations_checked": permutations_checked,
        "axis_first": {
            "code": list(first_code),
            "permutation": list(permutation_from_code(first_code)),
            "inversions": 0,
        },
        "axis_last": {
            "code": list(last_code),
            "permutation": list(permutation_from_code(last_code)),
            "inversions": n * (n - 1) // 2,
        },
        "exhaustive_refinement_regression": exhaustive_regression(n) if exhaustive else None,
    }


def build(max_n=8):
    require(type(max_n) is int and 1 <= max_n <= 8, max_n)
    closed_regression(80)
    return {
        "metadata": {
            "witness_kind": "axis-lehmer-round43-v1",
            "round": 43,
            "date": "2026-11-30",
            "max_n": max_n,
            "general_theorem_reference": "成果.md §48",
            "construction_reads_target_coefficients": False,
            "target_file_read": False,
            "solver_used": False,
            "project_dependencies": [
                "research.py", "central_dynamics.py", "band_refinement.py",
                "companion_sequence.py",
            ],
            "closed_formulas_checked_through_order": 80,
            "exhaustive_refinement_orders": list(range(1, 5)),
            "permutation_orders": list(range(1, max_n + 1)),
            "companion_top_formula_orders": list(range(9, 81)),
            "actual_companion_chain_tops_are_checked_in_unit_tests": True,
            "lehmer_code_and_permutation_inversion_formula_are_standard": True,
            "new_transport_is_axis_position_to_code": True,
            "code_polynomial_is_path_partition": False,
            "repeated_path_vertices_counted_with_chain_multiplicity": True,
            "fixed_current_family_obstruction_only": True,
            "reallocation_or_other_families_excluded": False,
            "new_chains_added_to_official_family": 0,
            "current_chain_family_changed": False,
            "natural_area_partner_found": False,
            "complete_path_decomposition": False,
        },
        "axis_code_regression": [order_record(n, exhaustive=n <= 4)
                                 for n in range(1, max_n + 1)],
        "companion_obstruction_examples": [companion_obstruction(n) for n in range(9, 17)],
    }


def verify(path):
    saved = json.loads(Path(path).read_text(encoding="utf-8"))
    require(type(saved) is dict and set(saved) == {
        "metadata", "axis_code_regression", "companion_obstruction_examples",
    }, "unexpected top-level fields")
    metadata = saved.get("metadata", {})
    require(metadata.get("witness_kind") == "axis-lehmer-round43-v1", metadata)
    require(saved == build(metadata.get("max_n")),
            "saved witness differs from independent reconstruction")
    rows = saved["axis_code_regression"]
    return {
        "n_records": len(rows),
        "permutations_checked": sum(row["permutations_checked"] for row in rows),
        "refinements_checked": sum(
            row["exhaustive_refinement_regression"]["refinements_checked"]
            for row in rows if row["exhaustive_refinement_regression"] is not None
        ),
        "companion_obstruction_examples": len(saved["companion_obstruction_examples"]),
        "companion_closed_formulas_checked_through_order": 80,
        "project_modules_imported": False,
        "target_file_read": False,
        "new_chains_added_to_official_family": 0,
        "natural_area_partner_claimed": False,
        "complete_decomposition_claimed": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness", type=Path)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    if args.sha256:
        digest = hashlib.sha256(args.witness.read_bytes()).hexdigest()
        require(digest == args.sha256, (digest, args.sha256))
    print(json.dumps(verify(args.witness), ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
