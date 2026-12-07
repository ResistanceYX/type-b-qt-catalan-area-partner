#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 192 formal witness.

No project module or repository file is imported or read.  Enumeration, area,
tableau descents, strict diagrams, inverse words, run blocks, censuses, and all
JSON fields are independently rebuilt.  Normal and optimized bytes coincide.
"""
from __future__ import annotations

from collections import defaultdict
import itertools
import json
import math
import sys

EXHAUSTIVE_MAX_ORDER = 8
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (20,)
HIGH_ORDER_REPLAY_ORDERS = (50, 1000)
CORNER_RUN_MAX_ORDER = 8
EXPECTED_AREA_THREE_COUNTS = {1: 0, 2: 1, 3: 3, 4: 7, 5: 14, 6: 25, 7: 41, 8: 63}


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def shifted_ballot_words(n: int) -> list[str]:
    """Independently enumerate N-subsets and test every ballot prefix."""
    validate_order(n)
    result = []
    for north_count in range(n, 2 * n + 1):
        for positions in itertools.combinations(range(2 * n), north_count):
            selected = set(positions)
            word = "".join("N" if i in selected else "E" for i in range(2 * n))
            height = 0
            legal = True
            for step in word:
                height += 1 if step == "N" else -1
                if height < 0:
                    legal = False
                    break
            if legal:
                result.append(word)
    result.sort()
    require(len(result) == math.comb(2 * n, n), n)
    return result


def independent_area(word: str) -> int:
    n = len(word) // 2
    x = y = result = 0
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            result += capacity - x
            y += 1
        else:
            x += 1
    return result


def tableau_from_word(word: str):
    return (tuple(i + 1 for i, step in enumerate(word) if step == "N"),
            tuple(i + 1 for i, step in enumerate(word) if step == "E"))


def tableau_descents(rows) -> tuple[int, ...]:
    first, second = (set(row) for row in rows)
    return tuple(i for i in range(1, sum(map(len, rows)))
                 if i in first and i + 1 in second)


def path_record(word: str) -> dict:
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    require(set(word) <= {"N", "E"}, word)
    north = east = 0
    for step in word:
        north += step == "N"
        east += step == "E"
        require(north >= east, word)
    require(north == 2 * n - east and north >= east, word)
    descents = tableau_descents(tableau_from_word(word))
    require(descents == tuple(i + 1 for i in range(len(word) - 1)
                              if word[i:i + 2] == "NE"), word)
    return {"word": word, "area": independent_area(word),
            "descent_positions": list(descents)}


def central_closure(prefix: str) -> str:
    height = 0
    for step in prefix:
        height += 1 if step == "N" else -1
        require(height >= 0, prefix)
    closure = prefix + "".join("E" if step == "N" else "N"
                               for step in reversed(prefix))
    height = 0
    for step in closure:
        height += 1 if step == "N" else -1
        require(height >= 0, closure)
    require(height == 0, closure)
    return closure


def area_vector_type_a(word: str) -> list[int]:
    east = north = 0
    result = []
    for step in word:
        if step == "N":
            result.append(north - east)
            north += 1
        else:
            east += 1
    return result


def validate_partition(partition, strict: bool = False) -> tuple[int, ...]:
    result = tuple(partition)
    require(all(type(value) is int and value > 0 for value in result), result)
    if strict:
        require(all(result[i] > result[i + 1] for i in range(len(result) - 1)), result)
    else:
        require(all(result[i] >= result[i + 1] for i in range(len(result) - 1)), result)
    return result


def conjugate_partition(partition) -> tuple[int, ...]:
    gamma = validate_partition(partition)
    return tuple(sum(row > column for row in gamma)
                 for column in range(gamma[0] if gamma else 0))


def strict_upper_partition(gamma) -> tuple[int, ...]:
    gamma = validate_partition(gamma)
    require(conjugate_partition(gamma) == gamma, gamma)
    return validate_partition((row - r for r, row in enumerate(gamma) if row > r),
                              strict=True)


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    validate_order(n)
    vector = area_vector_type_a(central_closure(word))
    m = len(vector)
    rows = []
    for row in range(m):
        i = m - 1 - row
        require(type(vector[i]) is int and 0 <= vector[i] <= i, vector)
        rows.append(i - vector[i])
    while rows and rows[-1] == 0:
        rows.pop()
    gamma = validate_partition(rows)
    require(conjugate_partition(gamma) == gamma, (word, gamma))
    mu = strict_upper_partition(gamma)
    require(independent_area(word) == n * n - sum(mu), (word, mu))
    shifted = frozenset((r, r + offset) for r, part in enumerate(mu)
                        for offset in range(part))
    recovered = []
    for r, part in enumerate(mu):
        require(all((r, r + offset) in shifted for offset in range(part)), mu)
        recovered.append(part)
    require(tuple(recovered) == mu, mu)
    return mu


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    partition = validate_partition(partition, strict=True)
    shifted = frozenset((row, row + offset) for row, part in enumerate(partition)
                        for offset in range(part))
    triangle = frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                         if i < j and i + j <= 2 * n - 1)
    root_filter = frozenset((i, 2 * n - 1 - j) for i, j in shifted)
    require(root_filter <= triangle, (n, partition))
    ideal = triangle - root_filter
    word = []
    x = y = previous = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        entries = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in entries), (n, y, entries, capacity))
        new_x = min(entries) if entries else capacity
        if new_x < previous:
            while len(word) < 2 * n:
                require(x < y, (n, partition, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous < new_x:
            require(len(word) < 2 * n and x < y, (n, partition, "E"))
            word.append("E")
            x += 1
            previous += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n, (n, partition, result))
    require(root_filter_partition(n, result) == partition, (n, partition, result))
    require(independent_area(result) == n * n - sum(partition), (n, partition, result))
    return result


def odd_positions(first: int, last: int) -> list[int]:
    require(type(first) is int and type(last) is int and first % 2 == 1,
            (first, last))
    return list(range(first, last + 1, 2)) if first <= last else []


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def maximal_runs(rows: tuple[int, ...] | list[int]) -> list[tuple[int, int]]:
    rows = tuple(rows)
    require(all(type(row) is int and row >= 0 for row in rows), rows)
    require(list(rows) == sorted(set(rows)), rows)
    result: list[tuple[int, int]] = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result


def corner_partition(n: int, rows: tuple[int, ...] | list[int]) -> tuple[int, ...]:
    validate_order(n)
    rows = tuple(rows)
    maximal_runs(rows)
    require(all(0 <= row < n for row in rows), (n, rows))
    partition = list(staircase(n))
    for row in rows:
        partition[row] -= 1
    if partition and partition[-1] == 0:
        partition.pop()
    require(all(partition[i] > partition[i + 1]
                for i in range(len(partition) - 1)), (n, rows, partition))
    require(sum(partition) == n * n - len(rows), (n, rows, partition))
    return tuple(partition)


def corner_word(n: int, rows: tuple[int, ...] | list[int]) -> str:
    validate_order(n)
    rows = tuple(rows)
    corner_partition(n, rows)
    if not rows:
        return "NE" * n
    pieces: list[str] = []
    position = 0
    for number, (start, length) in enumerate(maximal_runs(rows)):
        gap = start - position if number == 0 else start - position - 1
        require(gap >= 0, (n, rows, start, position, gap))
        pieces.append("NE" * gap)
        terminal = start + length == n
        pieces.append("NN" + "EN" * (length - 1) + ("" if terminal else "EE"))
        position = start + length
    pieces.append("NE" * max(0, n - 1 - position))
    result = "".join(pieces)
    require(len(result) == 2 * n, (n, rows, result))
    return result


def expected_even_descents(n: int, rows: tuple[int, ...] | list[int]) -> list[int]:
    validate_order(n)
    rows = tuple(rows)
    corner_partition(n, rows)
    return [2 * row + 2 for row in rows if row < n - 1]


def triple_corner_partition(n: int, i: int, j: int, k: int) -> tuple[int, ...]:
    validate_order(n, 3)
    require(all(type(value) is int for value in (i, j, k)) and 0 <= i < j < k < n,
            (n, i, j, k))
    return corner_partition(n, (i, j, k))


def triple_corner_word(n: int, i: int, j: int, k: int) -> str:
    return corner_word(n, (i, j, k))


def adjacent_two_one_partition(n: int, i: int) -> tuple[int, ...]:
    validate_order(n, 2)
    require(type(i) is int and 0 <= i <= n - 2, (n, i))
    partition = list(staircase(n))
    partition[i] -= 2
    partition[i + 1] -= 1
    if partition[-1] == 0:
        partition.pop()
    require(all(partition[row] > partition[row + 1]
                for row in range(len(partition) - 1)), (n, i, partition))
    require(sum(partition) == n * n - 3, (n, i, partition))
    return tuple(partition)


def adjacent_two_one_word(n: int, i: int) -> str:
    validate_order(n, 2)
    require(type(i) is int and 0 <= i <= n - 2, (n, i))
    if i == n - 2:
        return "NE" * (n - 2) + "NNNE"
    return "NE" * i + "NNNEEE" + "NE" * (n - i - 3)


def adjacent_two_one_signature(n: int, i: int) -> list[int]:
    validate_order(n, 2)
    require(type(i) is int and 0 <= i <= n - 2, (n, i))
    return sorted(odd_positions(1, 2 * i - 1) + [2 * i + 3] +
                  odd_positions(2 * i + 7, 2 * n - 1))


def first_missing_odd(n: int, signature: list[int]) -> int:
    validate_order(n)
    universe = set(odd_positions(1, 2 * n - 1))
    missing = sorted(universe - set(signature))
    require(missing, (n, signature, "no missing odd position"))
    return missing[0]


def inverse_area_three_signature(n: int, signature: list[int]) -> tuple[str, tuple[int, ...]]:
    validate_order(n, 2)
    require(type(signature) is list and
            all(type(position) is int for position in signature), (n, signature))
    require(signature == sorted(set(signature)), (n, signature))
    require(all(1 <= position < 2 * n for position in signature), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    if even:
        require(len(even) in (2, 3), (n, signature, even))
        rows = [(position - 2) // 2 for position in even]
        if len(rows) == 2:
            rows.append(n - 1)
        require(len(rows) == 3 and 0 <= rows[0] < rows[1] < rows[2] < n,
                (n, signature, rows))
        i, j, k = rows
        expected = path_record(triple_corner_word(n, i, j, k))["descent_positions"]
        require(signature == expected, (n, signature, rows, expected))
        return "triple_corner", (i, j, k)
    position = first_missing_odd(n, signature)
    require(position % 2 == 1 and (position - 1) % 2 == 0, (n, signature, position))
    i = (position - 1) // 2
    require(0 <= i <= n - 2, (n, signature, i))
    expected = adjacent_two_one_signature(n, i)
    require(signature == expected, (n, signature, i, expected))
    return "adjacent_two_one", (i,)


def triple_corner_record(n: int, i: int, j: int, k: int,
                         check_strict_inverse: bool = True) -> dict:
    partition = triple_corner_partition(n, i, j, k)
    word = triple_corner_word(n, i, j, k)
    actual = path_record(word)
    even = expected_even_descents(n, (i, j, k))
    require(actual["area"] == 3, (n, i, j, k, actual))
    require([d for d in actual["descent_positions"] if d % 2 == 0] == even,
            (n, i, j, k, actual, even))
    require(inverse_area_three_signature(n, actual["descent_positions"]) ==
            ("triple_corner", (i, j, k)), (n, i, j, k, actual))
    if check_strict_inverse:
        require(path_from_partition(n, partition) == word, (n, partition, word))
        require(root_filter_partition(n, word) == partition, (n, partition, word))
    return {
        "family": "triple_corner", "index_i": i, "index_j": j, "index_k": k,
        "terminal_corner": k == n - 1, "strict_partition": list(partition),
        "even_descent_positions": even, "first_missing_odd_position": None,
        "strict_inverse_checked": check_strict_inverse, **actual,
    }


def adjacent_two_one_record(n: int, i: int,
                            check_strict_inverse: bool = True) -> dict:
    partition = adjacent_two_one_partition(n, i)
    word = adjacent_two_one_word(n, i)
    actual = path_record(word)
    signature = adjacent_two_one_signature(n, i)
    require((actual["area"], actual["descent_positions"]) == (3, signature),
            (n, i, actual, signature))
    require(not [d for d in signature if d % 2 == 0], (n, i, signature))
    first_gap = first_missing_odd(n, signature)
    require(first_gap == 2 * i + 1, (n, i, signature, first_gap))
    require(inverse_area_three_signature(n, signature) ==
            ("adjacent_two_one", (i,)), (n, i, signature))
    if check_strict_inverse:
        require(path_from_partition(n, partition) == word, (n, partition, word))
        require(root_filter_partition(n, word) == partition, (n, partition, word))
    return {
        "family": "adjacent_two_one", "index_i": i,
        "strict_partition": list(partition), "even_descent_positions": [],
        "first_missing_odd_position": first_gap,
        "strict_inverse_checked": check_strict_inverse, **actual,
    }


def area_three_records(n: int, check_strict_inverse: bool = True) -> list[dict]:
    validate_order(n)
    records = [triple_corner_record(n, i, j, k, check_strict_inverse)
               for i, j, k in itertools.combinations(range(n), 3)]
    records.extend(adjacent_two_one_record(n, i, check_strict_inverse)
                   for i in range(n - 1))
    expected_count = math.comb(n, 3) + n - 1
    require(len(records) == expected_count, (n, len(records), expected_count))
    require(len({row["word"] for row in records}) == expected_count, n)
    require(len({tuple(row["descent_positions"]) for row in records}) == expected_count,
            (n, "area-three descent collision"))
    return sorted(records, key=lambda row: row["word"])


def coordinate_record(row: dict) -> dict:
    return {key: row[key] for key in
            ("word", "area", "descent_positions", "strict_partition")}


def corner_run_record(n: int, rows: tuple[int, ...]) -> dict:
    partition = corner_partition(n, rows)
    word = corner_word(n, rows)
    actual = path_record(word)
    even = expected_even_descents(n, rows)
    require(path_from_partition(n, partition) == word, (n, rows, partition, word))
    require(root_filter_partition(n, word) == partition, (n, rows, partition, word))
    require(actual["area"] == len(rows), (n, rows, actual))
    require([d for d in actual["descent_positions"] if d % 2 == 0] == even,
            (n, rows, actual, even))
    return {
        "order": n, "deleted_corner_rows": list(rows),
        "maximal_runs": [list(run) for run in maximal_runs(rows)],
        "strict_partition": list(partition), "even_descent_positions": even,
        **actual,
    }


def corner_run_replays() -> list[dict]:
    return [corner_run_record(n, rows)
            for n in range(1, CORNER_RUN_MAX_ORDER + 1)
            for size in range(n + 1)
            for rows in itertools.combinations(range(n), size)]


def formula_replay(n: int) -> dict:
    records = area_three_records(n)
    triple_count = math.comb(n, 3)
    require(sum(row["family"] == "triple_corner" for row in records) == triple_count, n)
    require(sum(row["family"] == "adjacent_two_one" for row in records) == n - 1, n)
    return {
        "order": n, "triple_corner_count": triple_count,
        "adjacent_two_one_count": n - 1,
        "area_three_path_count": len(records), "area_three_key_count": len(records),
        "collision_class_count": 0, "records": records,
        "closed_form_replay_not_the_arbitrary_order_proof": True,
    }


def census_order(n: int) -> dict:
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    paths = [path_record(word) for word in shifted_ballot_words(n)]
    require(len(paths) == math.comb(2 * n, n), n)
    actual = [row for row in paths if row["area"] == 3]
    for row in actual:
        row["strict_partition"] = list(root_filter_partition(n, row["word"]))
    expected = area_three_records(n)
    require([coordinate_record(row) for row in actual] ==
            [coordinate_record(row) for row in expected], (n, actual, expected))
    fibers: dict[tuple[int, ...], list[str]] = defaultdict(list)
    for row in actual:
        fibers[tuple(row["descent_positions"])].append(row["word"])
    collisions = [
        {"descent_positions": list(signature), "words": words, "fiber_size": len(words)}
        for signature, words in sorted(fibers.items()) if len(words) > 1
    ]
    require(len(actual) == EXPECTED_AREA_THREE_COUNTS[n] ==
            math.comb(n, 3) + n - 1, (n, len(actual)))
    require(not collisions and len(fibers) == len(actual), (n, collisions))
    return {
        "order": n, "all_paths_checked": len(paths),
        "area_three_path_count": len(actual), "area_three_key_count": len(fibers),
        "area_three_collision_class_count": len(collisions),
        "area_three_collision_classes": collisions,
        "area_three_records": actual,
        "matches_complete_closed_form_classification": True,
        "exhaustive_for_this_order_only": True,
    }


def high_order_boundary_replay(n: int) -> dict:
    validate_order(n, 3)
    triples = sorted({(0, 1, 2), (0, 1, n - 1), (0, n - 2, n - 1),
                      (n - 3, n - 2, n - 1)})
    adjacent = sorted({0, n // 2, n - 2})
    records = [triple_corner_record(n, *rows, check_strict_inverse=False)
               for rows in triples]
    records.extend(adjacent_two_one_record(n, i, check_strict_inverse=False)
                   for i in adjacent)
    require(len(records) == len(triples) + len(adjacent), n)
    require(all(row["area"] == 3 and not row["strict_inverse_checked"]
                for row in records), n)
    require(len({tuple(row["descent_positions"]) for row in records}) == len(records), n)
    return {
        "order": n, "arithmetic_area_three_count": math.comb(n, 3) + n - 1,
        "representatives": records, "full_fiber_enumerated": False,
        "strict_partition_bijection_replayed_at_this_order": False,
    }


def metadata() -> dict:
    return {
        "round": 192, "section": 198, "date": "2026-12-07",
        "title": "Arbitrary-order completeness of area-three full descent signatures",
        "fixed_key": "K(D)=(area(D),Des(T(D))) restricted to area(D)=3",
        "independent_structure_source": (
            "maximal-run strict-diagram word blocks, parity of NE positions, and the "
            "first missing odd descent; independently replayed using only the standard library"
        ),
        "target_file_read": False, "saved_target_compared": False,
        "solver_used": False, "third_party_full_text_added_to_repository": False,
        "github_uploaded": False, "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "complete_strict_diagram_classification": (
            "Write beta_i=delta_(n,i)-mu_i with sum(beta_i)=3.  A composition (3) on one row "
            "violates strictness or positivity.  Among two-row compositions only (2,1) on "
            "adjacent rows i,i+1 is legal; (1,2) and separated rows fail strictness.  Three "
            "unit losses on distinct rows are always legal.  Hence there are exactly "
            "C(n,3) triple-corner diagrams and n-1 adjacent (2,1) diagrams."
        ),
        "area_three_path_count": "C(n,3)+n-1 for every n>=1",
        "general_corner_run_lemma": (
            "For any nonempty set S of singly deleted corner rows, split S into maximal runs "
            "(a,r).  A nonterminal run has core NN(EN)^(r-1)EE; a terminal run has core "
            "NN(EN)^(r-1).  Prefix and separating gaps consist of NE blocks, with the first "
            "gap a-pos and each later gap a-pos-1.  All non-even contributions are connectors; "
            "the even descent set is exactly {2r+2:r in S and r<n-1}.  The terminal row n-1 "
            "contributes no even descent.  The empty set gives (NE)^n."
        ),
        "triple_corner_inverse": (
            "For 0<=i<j<k<n, the even descents are 2i+2,2j+2 and, when k<n-1, 2k+2.  "
            "Three even descents recover all three rows.  Exactly two recover i,j and force "
            "k=n-1 because this is the triple-corner family.  Full signature equality rejects "
            "all other inputs."
        ),
        "adjacent_two_one_inverse": (
            "R_(n,i)=(NE)^i NNNEEE (NE)^(n-i-3) for 0<=i<=n-3 and "
            "R_(n,n-2)=(NE)^(n-2)NNNE.  Its descent set is O(1,2i-1) union {2i+3} union "
            "O(2i+7,2n-1).  It has no even descent, so it is separated from every triple-corner "
            "path, and its first missing position in O(1,2n-1) is 2i+1, recovering i."
        ),
        "completeness_conclusion": (
            "For every n, the restriction of (area,Des) to area three is injective; indeed the "
            "displayed inverse recovers the family and all parameters from Des alone.  Together "
            "with Round 191, areas zero, one, two and three are complete at arbitrary order."
        ),
        "areas_proved_complete_at_every_order": [0, 1, 2, 3],
        "global_key_injective_claimed": False,
        "global_noninjectivity_from_round_191_unchanged": True,
        "area_four_or_higher_completeness_claimed": False,
        "finite_replay_promoted_to_arbitrary_order_proof": False,
        "partner_excluded": False, "partner_constructed": False,
        "saved_target_used": False, "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [census_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    formulas = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    runs = corner_run_replays()
    high = [high_order_boundary_replay(n) for n in HIGH_ORDER_REPLAY_ORDERS]
    require(sum(row["all_paths_checked"] for row in finite) == 17576, finite)
    require(sum(row["area_three_path_count"] for row in finite) == 154, finite)
    require([row["area_three_path_count"] for row in finite] ==
            [EXPECTED_AREA_THREE_COUNTS[n] for n in range(1, 9)], finite)
    require(sum(row["area_three_path_count"] for row in formulas) == 1940, formulas)
    require(len(runs) == sum(2 ** n for n in range(1, CORNER_RUN_MAX_ORDER + 1)) == 510,
            len(runs))
    require(sum(len(row["representatives"]) for row in high) == 14, high)
    require([row["arithmetic_area_three_count"] for row in high] ==
            [19649, 166167999], high)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_area_three_censuses": finite,
        "closed_form_area_three_replays": formulas,
        "general_corner_run_replays": runs,
        "high_order_boundary_replays": high,
        "summary": {
            "areas_with_arbitrary_order_descent_set_completeness": [0, 1, 2, 3],
            "area_three_count_formula": "C(n,3)+n-1",
            "global_key_injective_claimed": False,
            "global_noninjectivity_for_every_n_at_least_five_unchanged": True,
            "area_three_completeness_is_partner_existence_proof": False,
            "area_three_completeness_is_partner_nonexistence_proof": False,
            "partner_constructed": False, "partner_excluded": False,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "all_paths_checked_per_order_sum": 17576,
            "finite_area_three_records": 154,
            "finite_area_three_collision_classes": 0,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_area_three_records": 1940,
            "general_corner_run_records_including_empty_sets": len(runs),
            "high_order_replay_orders": list(HIGH_ORDER_REPLAY_ORDERS),
            "high_order_explicit_representatives": 14,
            "high_order_full_fibers_enumerated": False,
            "saved_target_coefficients_used": False, "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order_proof": (
                "Completeness follows from the complete loss-composition classification and "
                "the two explicit inverse rules.  It does not depend on a finite census, saved "
                "target coefficients, or an enumeration of all paths at a generic order."
            ),
            "finite_census": (
                "Orders one through eight enumerate 17576 paths in total and 154 area-three "
                "paths.  These computations confirm exhaustion and injectivity only at those "
                "orders; they are not the arbitrary-order proof."
            ),
            "closed_form_and_high_order_replay": (
                "The 1940 closed-form records and fourteen high-order representatives replay "
                "the proved formulas.  The orders 50 and 1000 use explicit representatives "
                "only and never enumerate their full area-three fibers."
            ),
            "global_boundary": (
                "Round 191's collisions at areas four, five and eight still propagate to every "
                "n>=5.  This round says nothing about exhaustive higher-order collision counts "
                "and proves no completeness assertion for area four or above."
            ),
            "partner_meaning": (
                "Area-three completeness permits separate labels on these paths but supplies no "
                "natural cross-area label, target equality, or global q,t-symmetry mechanism.  "
                "It neither constructs nor excludes a natural area partner."
            ),
            "original_problem": (
                "No natural area partner, actual individual second exponent, arbitrary-order "
                "saved target, or complete target decomposition is obtained.  The original "
                "problem remains unsolved."
            ),
        },
    }


if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
