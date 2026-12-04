#!/usr/bin/env python3
"""Standard-library, target-free independent replay of the round-124 witness."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "行运动" / "面积四越区年龄曲率.json"
FORMULA_MAX_ORDER = 100
DIRECT_MAX_ORDER = 12
REGISTERS = ("i", "j", "gap")


class ReplayError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise ReplayError(message)


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 4, n)


def validate_pair(i: int, j: int) -> None:
    require(type(i) is int and type(j) is int and 2 <= i < j, (i, j))


def validate_register(register: str) -> None:
    require(register in REGISTERS, register)


def pair_cells(i: int, j: int) -> frozenset[tuple[int, int]]:
    validate_pair(i, j)
    return frozenset({(0, 1), (1, 2), (i, i + 1), (j, j + 1)})


def birth_prefix(i: int) -> str:
    require(type(i) is int and i >= 2, i)
    if i == 2:
        return "NNENEN"
    return "NNENEEN" + "EN" * (i - 3) + "N"


def birth_word(i: int, j: int) -> str:
    validate_pair(i, j)
    prefix = birth_prefix(i)
    gap = j - i - 1
    if gap == 0:
        return prefix + "EN"
    return prefix + "EEN" + "EN" * (gap - 1) + "N"


def shallow_pair_word(i: int, j: int, age: int) -> str:
    validate_pair(i, j)
    require(type(age) is int and age >= 0, (i, j, age))
    birth = birth_word(i, j)
    if age == 0:
        return birth
    return birth + "EE" + "NE" * (age - 1)


def register_value(register: str, i: int, j: int) -> int:
    validate_register(register)
    validate_pair(i, j)
    if register == "i":
        return i
    if register == "j":
        return j
    return j - i


def stable_pair_count(n: int) -> int:
    validate_order(n)
    return max(n - 5, 0) ** 2 // 4


def overflow_pair_count(n: int) -> int:
    validate_order(n)
    return math.comb(n - 2, 2) - stable_pair_count(n)


def pair_coordinates(n: int, i: int, j: int) -> dict:
    validate_order(n)
    validate_pair(i, j)
    require(j <= n - 1, (n, i, j))
    age = n - j - 1
    margin = i + j - n + 2
    stable = i + j <= n - 2
    overflow = not stable
    require(age >= 0 and overflow == (0 <= age <= i) and
            overflow == (margin >= 1) and margin == i + 1 - age,
            (n, i, j, age, margin, stable))
    return {
        "n": n, "pair_i": i, "pair_j": j, "age": age,
        "overflow_margin": margin, "stable": stable, "overflow": overflow,
    }


def overflow_coordinates(n: int, i: int, j: int) -> dict:
    coordinates = pair_coordinates(n, i, j)
    require(coordinates["overflow"], (n, i, j, "not overflow"))
    return {
        "n": n, "pair_i": i, "pair_j": j, "age": coordinates["age"],
        "overflow_margin": coordinates["overflow_margin"],
        "register_i": i, "register_j": j, "register_gap": j - i,
        "naive_layer": i + j,
    }


def enumerate_paths(n: int) -> list[str]:
    require(type(n) is int and n >= 1, n)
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


def validate_word(n: int, word: str) -> None:
    require(type(n) is int and n >= 1 and isinstance(word, str) and
            len(word) == 2 * n, (n, word))
    x = y = 0
    for step in word:
        require(step in ("N", "E"), (n, word))
        if step == "N":
            require(y < 2 * n, (n, word))
            y += 1
        else:
            require(x < y, (n, word))
            x += 1
    require(x <= 2 * n and y == 2 * n - x, (n, word, x, y))
    require(area(word) == len(path_cells(word)), (n, word))


def area_word(word: str) -> tuple[int, ...]:
    n = len(word) // 2
    x = y = 0
    values = []
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            values.append(capacity - x)
            y += 1
        else:
            require(step == "E", (word, step))
            x += 1
    return tuple(values)


def area(word: str) -> int:
    return sum(area_word(word))


def path_cells(word: str) -> frozenset[tuple[int, int]]:
    n = len(word) // 2
    x = y = 0
    cells = set()
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            for i in range(x, capacity):
                cells.add((i, y))
            y += 1
        else:
            require(step == "E" and x < y, (word, step, x, y))
            x += 1
    require(len(word) == 2 * n, (n, word))
    return frozenset(cells)


def root_triangle(n: int) -> frozenset[tuple[int, int]]:
    return frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                     if i < j and i + j <= 2 * n - 1)


def transformed_triangle(n: int) -> frozenset[tuple[int, int]]:
    return frozenset((a, b) for a in range(n)
                     for b in range(a, 2 * n - 1 - a))


def strict_partition(partition: tuple[int, ...]) -> None:
    require(all(type(part) is int and part > 0 for part in partition), partition)
    require(all(a > b for a, b in zip(partition, partition[1:])), partition)


def shifted_cells(partition: tuple[int, ...]) -> frozenset[tuple[int, int]]:
    strict_partition(partition)
    return frozenset((a, a + c) for a, length in enumerate(partition)
                     for c in range(length))


def word_from_ideal(n: int, ideal: frozenset[tuple[int, int]]) -> str:
    require(ideal <= root_triangle(n), (n, "ideal outside root triangle"))
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        row = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in row), (n, y, row, capacity))
        new_x = min(row) if row else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y,
                    (n, "E step", x, y, previous, new_x))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n and path_cells(result) == ideal,
            (n, result))
    validate_word(n, result)
    return result


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    shifted = shifted_cells(partition)
    require(shifted <= transformed_triangle(n), (n, partition))
    root_filter = frozenset((a, 2 * n - 1 - b) for a, b in shifted)
    require(root_filter <= root_triangle(n), (n, partition))
    ideal = root_triangle(n) - root_filter
    result = word_from_ideal(n, ideal)
    require(area(result) == n * n - sum(partition), (n, partition, result))
    return result


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    validate_word(n, word)
    ideal = path_cells(word)
    require(ideal <= root_triangle(n), (n, word))
    transformed = frozenset((i, 2 * n - 1 - j)
                            for i, j in root_triangle(n) - ideal)
    lengths = []
    a = 0
    while any(i == a for i, _ in transformed):
        row = sorted(j for i, j in transformed if i == a)
        require(row == list(range(a, a + len(row))), (n, word, row))
        lengths.append(len(row))
        a += 1
    result = tuple(lengths)
    require(shifted_cells(result) == transformed, (n, word, result))
    require(sum(result) == n * n - area(word), (n, word, result))
    return result


def cross_pair_target(n: int, i: int, j: int) -> tuple[int, ...]:
    validate_order(n)
    order = n - 1
    validate_pair(i, j)
    require(j <= order, (n, i, j))
    losses = [0] * order
    losses[0] = losses[i - 1] = losses[j - 1] = 1
    staircase = tuple(range(2 * order - 1, 0, -2))
    tail = tuple(part - loss for part, loss in zip(staircase, losses)
                 if part - loss > 0)
    result = (2 * n - 2,) + tail
    strict_partition(result)
    require(sum(result) == n * n - 4, (n, i, j, result))
    return result


def decode_shallow_pair(word: str) -> dict:
    n = len(word) // 2
    validate_word(n, word)
    require(area(word) == 4, (n, word))
    cells = path_cells(word)
    require(len(cells) == 4 and (0, 2) not in cells, (n, word, cells))
    rows = sorted({y for _, y in cells})
    require(len(rows) == 4 and rows[:2] == [1, 2], (n, word, rows))
    h = rows[1] - 1
    i, j = rows[-2] - h, rows[-1] - h
    require(h == 1 and cells == pair_cells(i, j), (n, word, cells, i, j))
    return {
        "kind": "shallow_pair", "pair_i": i, "pair_j": j,
        "layer": i + j, "in_stable_range": i + j <= n - 2,
    }


def overflow_records(n: int, *, direct: bool = False) -> list[dict]:
    validate_order(n)
    records = []
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            coordinates = pair_coordinates(n, i, j)
            if not coordinates["overflow"]:
                continue
            record = overflow_coordinates(n, i, j)
            if direct:
                age = coordinates["age"]
                word = shallow_pair_word(i, j, age)
                partition = cross_pair_target(n, i, j)
                cells = pair_cells(i, j)
                validate_word(n, word)
                require(area(word) == 4 and path_cells(word) == cells and
                        root_filter_partition(n, word) == partition and
                        path_from_partition(n, partition) == word,
                        (n, i, j, word, partition))
                decoded = decode_shallow_pair(word)
                require(decoded["kind"] == "shallow_pair" and
                        (decoded["pair_i"], decoded["pair_j"]) == (i, j) and
                        not decoded["in_stable_range"], (n, i, j, decoded))
                record.update({
                    "path_word": word,
                    "root_filter_partition": list(partition),
                    "area_cells": [list(cell) for cell in sorted(cells)],
                })
            records.append(record)
    require(len(records) == overflow_pair_count(n), (n, len(records)))
    return records


def integer_items(values: Counter[int]) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values)]


def formula_order_certificate(n: int) -> dict:
    records = overflow_records(n)
    register_values = {}
    for register in REGISTERS:
        values = Counter(register_value(register, row["pair_i"], row["pair_j"])
                         for row in records)
        register_values[register] = integer_items(values)
    ages = Counter(row["age"] for row in records)
    return {
        "n": n, "overflow_pair_count": len(records),
        "overflow_count_matches_round121_closed_form": True,
        "ages": integer_items(ages),
        "register_values": register_values,
        "saved_target_read": False,
    }


def direct_order_certificate(n: int) -> dict:
    records = overflow_records(n, direct=True)
    require(all(len(row["path_word"]) == 2 * n for row in records), n)
    return {
        **formula_order_certificate(n),
        "direct_actual_paths_checked": True,
        "path_partition_inverse_checked": True,
        "deep_rank_decoder_checked": True,
        "records": records,
    }


def record_key(row: dict) -> list[int]:
    return [row["n"], row["pair_i"], row["pair_j"]]


def rectangle_certificate(register: str, direct_rows: list[dict]) -> dict:
    validate_register(register)
    groups: dict[tuple[int, int], list[dict]] = defaultdict(list)
    for order in direct_rows:
        for row in order["records"]:
            x = register_value(register, row["pair_i"], row["pair_j"])
            groups[(x, row["age"])].append(row)
    xs = sorted({key[0] for key in groups})
    ages = sorted({key[1] for key in groups})
    rectangle_count = 0
    examples = []
    for x, y in itertools.combinations(xs, 2):
        for a, b in itertools.combinations(ages, 2):
            keys = ((x, a), (x, b), (y, a), (y, b))
            if not all(key in groups for key in keys):
                continue
            sizes = [len(groups[key]) for key in keys]
            rectangle_count += math.prod(sizes)
            if len(examples) < 3:
                chosen = [groups[key][0] for key in keys]
                examples.append({
                    "register_values_xy": [x, y], "ages_ab": [a, b],
                    "records_xa_xb_ya_yb": [record_key(row) for row in chosen],
                    "symbolic_identity": "H(x,a)+H(y,b)=H(x,b)+H(y,a)",
                })
    require(rectangle_count > 0, (register, "no rectangle representative"))
    return {
        "register": register,
        "correction_form": "H(x,a)=f(x)+g(a)",
        "rectangle_identity_proved_by_expansion": True,
        "rectangle_count_in_direct_records": rectangle_count,
        "examples": examples,
        "identity_assigns_no_target_layer": True,
        "saved_target_read": False,
    }


def transition_coordinates(n: int, i: int, j: int) -> dict:
    """Independently decode one adjacent age transition of a fixed row pair."""
    start = overflow_coordinates(n, i, j)
    age = start["age"]
    require(age < i, (n, i, j, "next age leaves the overflow window"))
    following = overflow_coordinates(n + 1, i, j)
    require(following["age"] == age + 1, (n, i, j, following))
    return {
        "n": n, "next_n": n + 1, "pair_i": i, "pair_j": j,
        "age": age, "next_age": age + 1,
        "register_i": i, "register_j": j, "register_gap": j - i,
        "naive_layer": i + j, "suffix": "EE" if age == 0 else "NE",
    }


def transition_records(n: int, direct: bool = False) -> list[dict]:
    validate_order(n)
    records = []
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            coordinates = pair_coordinates(n, i, j)
            if not coordinates["overflow"] or coordinates["age"] >= i:
                continue
            record = transition_coordinates(n, i, j)
            if direct:
                age = record["age"]
                start = shallow_pair_word(i, j, age)
                end = shallow_pair_word(i, j, age + 1)
                validate_word(n, start)
                validate_word(n + 1, end)
                require(end == start + record["suffix"] and
                        area(start) == area(end) == 4 and
                        path_cells(start) == path_cells(end) == pair_cells(i, j),
                        (n, i, j, age, start, end))
                require(decode_shallow_pair(start)["pair_i"] == i and
                        decode_shallow_pair(start)["pair_j"] == j and
                        decode_shallow_pair(end)["pair_i"] == i and
                        decode_shallow_pair(end)["pair_j"] == j,
                        (n, i, j, "transition pair decode"))
                record.update({"start_word": start, "end_word": end})
            records.append(record)
    return records


def integer_items(values: Counter) -> list[list[int]]:
    return [[key, values[key]] for key in sorted(values)]


def transition_order_certificate(n: int, direct: bool = False) -> dict:
    records = transition_records(n, direct)
    by_register = {}
    for register in REGISTERS:
        key = {"i": "register_i", "j": "register_j", "gap": "register_gap"}[register]
        by_register[register] = integer_items(Counter(row[key] for row in records))
    suffixes = Counter(row["suffix"] for row in records)
    result = {
        "n": n, "next_n": n + 1, "transition_count": len(records),
        "by_register": by_register,
        "by_suffix": [[key, suffixes[key]] for key in ("EE", "NE")],
        "direct_actual_suffix_and_area_cells_checked": direct,
        "saved_target_read": False,
    }
    if direct:
        result["records"] = records
    return result


def transition_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "next_n", "transition_count", "by_register", "by_suffix")}


def triple_coordinates(n: int, i: int, j: int) -> dict:
    """Independently decode two adjacent age transitions of one fixed pair."""
    start = overflow_coordinates(n, i, j)
    age = start["age"]
    require(age + 1 < i, (n, i, j, "third age leaves the overflow window"))
    middle = overflow_coordinates(n + 1, i, j)
    end = overflow_coordinates(n + 2, i, j)
    require((middle["age"], end["age"]) == (age + 1, age + 2),
            (n, i, j, middle, end))
    return {
        "n": n, "middle_n": n + 1, "end_n": n + 2,
        "pair_i": i, "pair_j": j,
        "age": age, "middle_age": age + 1, "end_age": age + 2,
        "register_i": i, "register_j": j, "register_gap": j - i,
        "naive_layer": i + j, "suffix": "EENE" if age == 0 else "NENE",
    }


def triple_records(n: int, direct: bool = False) -> list[dict]:
    validate_order(n)
    records = []
    for i in range(2, n - 1):
        for j in range(i + 1, n):
            coordinates = pair_coordinates(n, i, j)
            if not coordinates["overflow"] or coordinates["age"] + 1 >= i:
                continue
            record = triple_coordinates(n, i, j)
            if direct:
                age = record["age"]
                start = shallow_pair_word(i, j, age)
                middle = shallow_pair_word(i, j, age + 1)
                end = shallow_pair_word(i, j, age + 2)
                for order, word in ((n, start), (n + 1, middle), (n + 2, end)):
                    validate_word(order, word)
                require(end == start + record["suffix"] and
                        area(start) == area(middle) == area(end) == 4 and
                        path_cells(start) == path_cells(middle) ==
                        path_cells(end) == pair_cells(i, j),
                        (n, i, j, age, start, middle, end))
                for word in (start, middle, end):
                    decoded = decode_shallow_pair(word)
                    require((decoded["pair_i"], decoded["pair_j"]) == (i, j),
                            (n, i, j, "triple pair decode"))
                record.update({"start_word": start, "middle_word": middle,
                               "end_word": end})
            records.append(record)
    return records


def triple_order_certificate(n: int, direct: bool = False) -> dict:
    records = triple_records(n, direct)
    by_register = {}
    for register in REGISTERS:
        key = {"i": "register_i", "j": "register_j", "gap": "register_gap"}[register]
        by_register[register] = integer_items(Counter(row[key] for row in records))
    suffixes = Counter(row["suffix"] for row in records)
    result = {
        "n": n, "middle_n": n + 1, "end_n": n + 2,
        "triple_count": len(records), "by_register": by_register,
        "by_suffix": [[key, suffixes[key]] for key in ("EENE", "NENE")],
        "direct_actual_suffix_and_area_cells_checked": direct,
        "saved_target_read": False,
    }
    if direct:
        result["records"] = records
    return result


def triple_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "middle_n", "end_n", "triple_count", "by_register", "by_suffix")}


def census_signature(row: dict) -> dict:
    return {key: row[key] for key in
            ("n", "overflow_pair_count", "ages", "register_values")}


def build_analysis() -> dict:
    """Rebuild paths, transitions, and age triples without project imports."""
    formula = [formula_order_certificate(n) for n in range(4, FORMULA_MAX_ORDER + 1)]
    direct = [direct_order_certificate(n) for n in range(4, DIRECT_MAX_ORDER + 1)]
    formula_transitions = [transition_order_certificate(n)
                           for n in range(4, FORMULA_MAX_ORDER)]
    direct_transitions = [transition_order_certificate(n, True)
                          for n in range(4, DIRECT_MAX_ORDER)]
    formula_triples = [triple_order_certificate(n)
                       for n in range(4, FORMULA_MAX_ORDER - 1)]
    direct_triples = [triple_order_certificate(n, True)
                      for n in range(4, DIRECT_MAX_ORDER - 1)]
    for formula_row, direct_row in zip(formula, direct):
        require(census_signature(formula_row) == census_signature(direct_row),
                (direct_row["n"], "formula/direct register census"))
    for formula_row, direct_row in zip(formula_transitions, direct_transitions):
        require(transition_signature(formula_row) == transition_signature(direct_row),
                (direct_row["n"], "formula/direct transition census"))
    for formula_row, direct_row in zip(formula_triples, direct_triples):
        require(triple_signature(formula_row) == triple_signature(direct_row),
                (direct_row["n"], "formula/direct triple census"))
    formula_positions = sum(row["overflow_pair_count"] for row in formula)
    direct_positions = sum(row["overflow_pair_count"] for row in direct)
    formula_transition_count = sum(row["transition_count"] for row in formula_transitions)
    direct_transition_count = sum(row["transition_count"] for row in direct_transitions)
    formula_triple_count = sum(row["triple_count"] for row in formula_triples)
    direct_triple_count = sum(row["triple_count"] for row in direct_triples)
    require((formula_positions, direct_positions) == (84281, 131),
            (formula_positions, direct_positions))
    require((formula_transition_count, direct_transition_count) == (79528, 86),
            (formula_transition_count, direct_transition_count))
    require((formula_triple_count, direct_triple_count) == (74872, 50),
            (formula_triple_count, direct_triple_count))
    direct_suffixes = Counter()
    direct_triple_suffixes = Counter()
    for row in direct_transitions:
        direct_suffixes.update(dict(row["by_suffix"]))
    for row in direct_triples:
        direct_triple_suffixes.update(dict(row["by_suffix"]))
    require(direct_suffixes == Counter({"EE": 36, "NE": 50}), direct_suffixes)
    require(direct_triple_suffixes == Counter({"EENE": 28, "NENE": 22}),
            direct_triple_suffixes)
    return {
        "metadata": {
            "witness_kind": "area-four-overflow-age-curvature-round124-v1",
            "round": 124, "date": "2026-12-04",
            "construction_reads_target_coefficients": False,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False,
            "closed_overflow_paths_age_transitions_and_triples_replayed": True,
            "constant_register_controlled_age_curvature_proved": True,
            "rectangle_defect_slope_curvature_factorization_proved": True,
            "finite_saved_target_falsifications_in_main_witness": False,
            "age_curvature_rule_constructed": False,
            "general_nonlinear_or_nonseparable_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "actual_individual_target_exponents_proved": False,
            "natural_area_partner_constructed": False,
            "C002_proved": False, "Z_n_equals_one_proved": False,
            "original_problem_solved": False,
        },
        "generation": {
            "formula_position_orders": [4, FORMULA_MAX_ORDER],
            "formula_transition_orders": [4, FORMULA_MAX_ORDER - 1],
            "formula_triple_orders": [4, FORMULA_MAX_ORDER - 2],
            "direct_actual_path_orders": [4, DIRECT_MAX_ORDER],
            "direct_actual_transition_orders": [4, DIRECT_MAX_ORDER - 1],
            "direct_actual_triple_orders": [4, DIRECT_MAX_ORDER - 2],
            "main_build_has_no_saved_target_audit": True,
            "finite_path_replay_is_not_the_algebraic_proof": True,
        },
        "definitions": {
            "age": "a=n-j-1",
            "internal_registers": {"i": "i", "j": "j", "gap": "j-i"},
            "age_curvature_rule": "k=i+j-f(x)-a*g(x)-binomial(a,2)*h(x), x in {i,j,j-i}",
            "correction": "H(x,a)=f(x)+a*g(x)+binomial(a,2)*h(x)",
            "fixed_pair_transition": "age a->a+1 with 0<=a<i; exactly i transitions per pair",
            "candidate_layer_increment": "k(a+1)-k(a)=-g(x)-a*h(x)",
            "second_age_difference": "k(a+2)-2*k(a+1)+k(a)=-h(x)",
            "third_age_difference": "k(a+3)-3*k(a+2)+3*k(a+1)-k(a)=0",
            "rectangle_defect": "H(x,a)+H(y,b)-H(x,b)-H(y,a)=(a-b)(g(x)-g(y))+(binomial(a,2)-binomial(b,2))(h(x)-h(y))",
            "actual_suffix": "EE for age 0->1; NE for every later age transition",
            "actual_two_step_suffix": "EENE from age 0; NENE from every positive age",
        },
        "arbitrary_order_theorems": {
            "each_fixed_pair_has_exactly_i_adjacent_overflow_age_transitions": True,
            "every_transition_preserves_the_four_area_cells": True,
            "register_controlled_age_curvature_has_increment_minus_g_minus_a_h": True,
            "register_controlled_age_curvature_has_second_difference_minus_h": True,
            "register_controlled_age_curvature_has_zero_third_difference": True,
            "rectangle_defect_factors_into_slope_and_curvature_differences": True,
            "zero_curvature_is_exactly_the_round123_subclass": True,
            "equal_register_slopes_and_curvatures_give_zero_defect_and_round122_quadratic_additive_subclass": True,
            "actual_target_assignment_follows": False,
        },
        "formula_orders": formula,
        "direct_orders": direct,
        "formula_transition_orders": formula_transitions,
        "direct_transition_orders": direct_transitions,
        "formula_triple_orders": formula_triples,
        "direct_triple_orders": direct_triples,
        "summary": {
            "formula_orders": len(formula),
            "formula_overflow_positions": formula_positions,
            "formula_transition_orders": len(formula_transitions),
            "formula_adjacent_age_transitions": formula_transition_count,
            "formula_triple_orders": len(formula_triples),
            "formula_two_step_age_windows": formula_triple_count,
            "direct_orders": len(direct),
            "direct_overflow_paths": direct_positions,
            "direct_transition_orders": len(direct_transitions),
            "direct_adjacent_age_transitions": direct_transition_count,
            "direct_triple_orders": len(direct_triples),
            "direct_two_step_age_windows": direct_triple_count,
            "direct_EE_transitions": direct_suffixes["EE"],
            "direct_NE_transitions": direct_suffixes["NE"],
            "direct_EENE_windows": direct_triple_suffixes["EENE"],
            "direct_NENE_windows": direct_triple_suffixes["NENE"],
            "constant_second_age_difference_proved": True,
            "rectangle_defect_factorization_proved": True,
            "saved_target_falsifications_in_main_witness": False,
            "general_nonlinear_or_nonseparable_rules_excluded": False,
            "actual_target_assignment_identified": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
        },
    }


def exhaustive_shallow_overflow_check(direct_rows: list[dict]) -> dict:
    """At orders 4--7 enumerate actual paths, not just the closed formulas."""
    checked = 0
    for order in direct_rows:
        n = order["n"]
        if n > 7:
            continue
        expected = {row["path_word"] for row in order["records"]}
        found = set()
        for word in enumerate_paths(n):
            if area(word) != 4:
                continue
            try:
                decoded = decode_shallow_pair(word)
            except ReplayError:
                continue
            if not decoded["in_stable_range"]:
                found.add(word)
        require(found == expected, (n, "exhaustive shallow overflow mismatch"))
        checked += len(found)
    return {"path_orders": [4, 7], "actual_overflow_paths_checked": checked}


def replay(path: Path, expected_hash: str | None = None) -> dict:
    raw_text = path.read_text(encoding="utf-8")
    actual_hash = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()
    if expected_hash is not None:
        require(actual_hash == expected_hash, (actual_hash, expected_hash))
    raw = json.loads(raw_text)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field-level independent replay mismatch")
    rebuilt_text = json.dumps(rebuilt, ensure_ascii=False, sort_keys=True,
                              separators=(",", ":")) + "\n"
    require(raw_text == rebuilt_text, "byte-level independent replay mismatch")
    exhaustive = exhaustive_shallow_overflow_check(rebuilt["direct_orders"])
    return {
        "witness": str(path), "sha256": actual_hash,
        "field_identical": True, "byte_identical": True,
        "formula_overflow_positions": rebuilt["summary"]["formula_overflow_positions"],
        "formula_adjacent_age_transitions": rebuilt["summary"]["formula_adjacent_age_transitions"],
        "formula_two_step_age_windows": rebuilt["summary"]["formula_two_step_age_windows"],
        "direct_overflow_paths": rebuilt["summary"]["direct_overflow_paths"],
        "direct_adjacent_age_transitions": rebuilt["summary"]["direct_adjacent_age_transitions"],
        "direct_two_step_age_windows": rebuilt["summary"]["direct_two_step_age_windows"],
        "direct_EE_transitions": rebuilt["summary"]["direct_EE_transitions"],
        "direct_NE_transitions": rebuilt["summary"]["direct_NE_transitions"],
        "direct_EENE_windows": rebuilt["summary"]["direct_EENE_windows"],
        "direct_NENE_windows": rebuilt["summary"]["direct_NENE_windows"],
        "exhaustive_actual_path_crosscheck": exhaustive,
        "project_module_imported": False, "target_file_read": False,
        "solver_used": False, "writes_files": False,
        "general_nonlinear_or_nonseparable_rules_excluded": False,
        "actual_target_assignment_identified": False,
        "original_problem_solved": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", default=str(DEFAULT_WITNESS))
    parser.add_argument("--sha256")
    args = parser.parse_args()
    try:
        result = replay(Path(args.witness), args.sha256)
    except Exception as exc:
        raise SystemExit(f"replay failed: {exc}") from exc
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
