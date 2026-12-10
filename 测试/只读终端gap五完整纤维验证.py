#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 222 formal witness.

No project module or repository file is imported or read.  Paths, Type-B area,
NE descents, strict diagrams and inverses, primitive components, complete fixed-
area fibers, formulas and high-order representatives are rebuilt independently.
Normal and optimized runs emit identical bytes.
"""
from __future__ import annotations

import collections
import itertools
import json
import math
import sys

ROUND = 222
SECTION = 228
COMPONENT_CENSUS_ORDERS = tuple(range(1, 9))
FULL_FIBER_CENSUS_CELLS = tuple(
    (n, area) for n in range(5, 12) for area in range(4, 10) if n >= area + 1)
FORMULA_REPLAY_ORDERS = tuple(range(1, 26)) + (50, 1000)
REPRESENTATIVE_ORDERS = (12, 20, 50, 1000)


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


def independent_area(word: str) -> int:
    n = len(word) // 2
    x = y = result = 0
    for step in word:
        if step == "N":
            result += (y if y < n else 2 * n - y) - x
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


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and 0 <= r <= n else 0


def maximal_runs(rows) -> list[tuple[int, int]]:
    rows = tuple(rows)
    require(list(rows) == sorted(set(rows)) and
            all(type(row) is int and row >= 0 for row in rows), rows)
    result = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result


def corner_word(n: int, support: tuple[int, ...]) -> str:
    validate_order(n)
    require(type(support) is tuple and support and
            list(support) == sorted(set(support)) and
            all(type(row) is int and 0 <= row < n for row in support), support)
    pieces = []
    position = 0
    for number, (start, length) in enumerate(maximal_runs(support)):
        gap = start - position if number == 0 else start - position - 1
        require(gap >= 0, (n, support, start, position, gap))
        pieces.append("NE" * gap)
        terminal = start + length == n
        pieces.append("NN" + "EN" * (length - 1) + ("" if terminal else "EE"))
        position = start + length
    pieces.append("NE" * max(0, n - 1 - position))
    result = "".join(pieces)
    require(len(result) == 2 * n, (n, support, result))
    return result


def replace_en_with_ne(word: str, heavy_row: int) -> str:
    position = 2 * heavy_row + 2
    require(type(heavy_row) is int and 0 <= position <= len(word) - 2 and
            word[position:position + 2] == "EN", (heavy_row, word, position))
    return word[:position] + "NE" + word[position + 2:]


def ordinary_base(n: int, ordinary) -> set[int]:
    ordinary = set(ordinary)
    require(all(type(row) is int and 0 <= row < n for row in ordinary), (n, ordinary))
    return ordinary | {row + 1 for row in ordinary if row < n - 1}


def ordinary_even(ordinary) -> set[int]:
    return {2 * row + 2 for row in ordinary}


def block_token(n: int, start: int) -> set[int]:
    require(type(start) is int and 0 <= start <= n - 2, (n, start))
    return {start} | ({start + 2} if start + 2 < n else set())


def signature_from_components(n: int, zero: set[int], even: set[int]) -> tuple[int, ...]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    require(all(type(position) is int and 1 <= position < 2 * n and
                position % 2 == 0 for position in even), even)
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(odd | even))


def validate_ordinary(n: int, ordinary) -> tuple[int, ...]:
    validate_order(n, 5)
    require(type(ordinary) is tuple and ordinary, (n, ordinary))
    require(list(ordinary) == sorted(set(ordinary)) and
            all(type(row) is int and 0 <= row < n for row in ordinary), (n, ordinary))
    require(ordinary[-1] == n - 5, (n, ordinary, "max O must be n-5"))
    return ordinary


def general_h_losses(n: int, heavy: int, ordinary) -> dict[int, int]:
    ordinary = validate_ordinary(n, ordinary)
    require(heavy in (n - 4, n - 2), (n, heavy, ordinary))
    require(not {heavy, heavy + 1} & set(ordinary), (n, heavy, ordinary))
    return {heavy: 2, heavy + 1: 1, **{row: 1 for row in ordinary}}


def partition_from_losses(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    validate_order(n)
    require(all(type(row) is int and 0 <= row < n and type(loss) is int and loss >= 0
                for row, loss in losses.items()), (n, losses))
    beta = tuple(losses.get(row, 0) for row in range(n))
    partition = [value - beta[row] for row, value in enumerate(staircase(n))]
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition) and
            all(partition[i] > partition[i + 1] for i in range(len(partition) - 1)),
            (n, losses, partition))
    require(sum(partition) == n * n - sum(beta), (n, losses, partition))
    return tuple(partition)


def general_h_word(n: int, heavy: int, ordinary) -> str:
    losses = general_h_losses(n, heavy, ordinary)
    partition_from_losses(n, losses)
    return replace_en_with_ne(corner_word(n, tuple(sorted(losses))), heavy)


def member_record(n: int, heavy: int, ordinary, check_strict_inverse: bool) -> dict:
    ordinary = validate_ordinary(n, ordinary)
    losses = general_h_losses(n, heavy, ordinary)
    partition = partition_from_losses(n, losses)
    word = general_h_word(n, heavy, ordinary)
    actual = path_record(word)
    area = len(ordinary) + 3
    require(actual["area"] == area, (n, heavy, ordinary, actual))
    if check_strict_inverse:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word,
                (n, heavy, ordinary, partition, word))
    return {"heavy_start": heavy, "ordinary_rows": list(ordinary), "word": word,
            "area": area, "descent_positions": list(actual["descent_positions"]),
            "strict_partition": list(partition),
            "loss_vector": [losses.get(row, 0) for row in range(n)],
            "strict_inverse_checked": check_strict_inverse}


def terminal_pair(n: int, ordinary, check_strict_inverse: bool = True) -> dict:
    ordinary = validate_ordinary(n, ordinary)
    members = [member_record(n, heavy, ordinary, check_strict_inverse)
               for heavy in (n - 4, n - 2)]
    require(len({row["word"] for row in members}) == 2, (n, ordinary))
    signatures = {tuple(row["descent_positions"]) for row in members}
    require(len(signatures) == 1, (n, ordinary, signatures))
    base = ordinary_base(n, ordinary)
    zero = base | {n - 2}
    even = ordinary_even(ordinary)
    expected = signature_from_components(n, zero, even)
    require(next(iter(signatures)) == expected, (n, ordinary, signatures, expected))
    require(block_token(n, n - 4) == {n - 4, n - 2} and
            block_token(n, n - 2) == {n - 2}, n)
    return {"order": n, "ordinary_rows": list(ordinary), "ordinary_count": len(ordinary),
            "area": len(ordinary) + 3, "zero_rows": sorted(zero),
            "even_descents": sorted(even), "signature": list(expected),
            "members": members, "complete_actual_fiber_size": 2,
            "third_actual_member_excluded": True}


def ballot_words(n: int):
    validate_order(n)

    def visit(x: int, y: int, prefix: str):
        if len(prefix) == 2 * n:
            yield prefix
            return
        yield from visit(x, y + 1, prefix + "N")
        if x < y:
            yield from visit(x + 1, y, prefix + "E")

    yield from visit(0, 0, "")


def even_descents(word: str) -> tuple[int, ...]:
    return tuple(i + 1 for i in range(len(word) - 1)
                 if word[i:i + 2] == "NE" and (i + 1) % 2 == 0)


def ordinary_component_word(m: int, terminal: bool) -> str:
    require(type(m) is int and m >= 1 and type(terminal) is bool, (m, terminal))
    return "NN" + "EN" * (m - 1) + ("" if terminal else "EE")


def component_decomposition(word: str, check_strict_support: bool = False) -> dict:
    actual = path_record(word)
    n = len(word) // 2
    x = y = 0
    contributions = []
    for step in word:
        if step == "N":
            contributions.append(min(y, 2 * n - y) - x)
            y += 1
        else:
            contributions.append(0)
            x += 1
    records = []
    neutral = 0
    position = 0
    while position < len(word):
        if word[position:position + 2] == "NE":
            neutral += 1
            position += 2
            continue
        start = position
        height = 0
        while position < len(word):
            height += 1 if word[position] == "N" else -1
            position += 1
            if height == 0:
                break
        terminal = height > 0
        require(not terminal or position == len(word), (word, start, position, height))
        component = word[start:position]
        m = (position - start) // 2 - (0 if terminal else 1)
        require(m >= 1 and component.startswith("NN"), (word, start, component, m))
        north = component.count("N")
        east = component.count("E")
        if terminal:
            require(north + east == 2 * m and east <= m - 1, (word, component, m))
        else:
            require(north == east == m + 1, (word, component, m))
        descents = tuple(i + 1 for i in range(len(component) - 1)
                         if component[i:i + 2] == "NE")
        even = sum(position % 2 == 0 for position in descents)
        ordinary = component == ordinary_component_word(m, terminal)
        area = sum(contributions[start:position])
        require(area >= m and (area == m) == ordinary, (word, component, area, m))
        require(ordinary or even <= m - 2, (word, component, even, m))
        if ordinary:
            require(even == m - int(terminal), (word, component, even, m))
        records.append({"start": start, "stop": position, "word": component,
                        "terminal": terminal, "m": m, "north": north, "east": east,
                        "even_descents": even, "ordinary": ordinary, "area": area})
    require(sum(row["even_descents"] for row in records) == len(even_descents(word)),
            (word, records))
    require(sum(row["area"] for row in records) == actual["area"], (word, records))
    result = {"neutral_factors": neutral, "components": records,
              "area": actual["area"], "even_descent_count": len(even_descents(word))}
    if check_strict_support:
        partition = root_filter_partition(n, word)
        require(path_from_partition(n, partition) == word, (n, word, partition))
        beta = tuple(staircase(n)[row] - (partition[row] if row < len(partition) else 0)
                     for row in range(n))
        runs = maximal_runs(tuple(row for row, loss in enumerate(beta) if loss))
        require(len(runs) == len(records), (word, beta, runs, records))
        for (start, length), record in zip(runs, records):
            require(record["start"] == 2 * start and record["m"] == length and
                    record["terminal"] == (start + length == n) and
                    record["area"] == sum(beta[start:start + length]),
                    (word, beta, start, length, record))
        result["loss_vector"] = beta
        result["strict_partition"] = partition
    return result


def even_gap_certificate(word: str) -> dict:
    decomposition = component_decomposition(word, True)
    components = decomposition["components"]
    beta = decomposition["loss_vector"]
    area = decomposition["area"]
    even = decomposition["even_descent_count"]
    M = sum(row["m"] for row in components)
    K = area - M
    deficit = area - even
    heavy = any(loss >= 2 for loss in beta)
    require((K == 0) == (not heavy), (word, beta, K))
    if not heavy:
        require(deficit in (0, 1), (word, beta, deficit))
    else:
        require(deficit >= 3, (word, beta, deficit))
    equality_h = False
    if heavy and deficit == 3:
        heavy_rows = [(row, loss) for row, loss in enumerate(beta) if loss >= 2]
        require(len(heavy_rows) == 1 and heavy_rows[0][1] == 2 and
                set(beta) <= {0, 1, 2}, (word, beta))
        heavy = heavy_rows[0][0]
        require(heavy + 1 < len(beta) and beta[heavy + 1] == 1, (word, beta))
        require(heavy == len(beta) - 2 or beta[-1] == 0, (word, beta))
        equality_h = True
    return {"deficit": deficit, "extra_loss": K, "heavy": any(loss >= 2 for loss in beta),
            "equality_h": equality_h, "component_count": len(components),
            "ordinary_component_count": sum(row["ordinary"] for row in components),
            "terminal_height": (word.count("N") - word.count("E"))}


def fitted_partitions_at_area(n: int, area: int):
    validate_order(n)
    require(type(area) is int and 0 <= area <= n * n, (n, area))
    stairs = staircase(n)
    losses = [0] * n

    def visit(row: int, previous: int | None, remaining: int):
        if (n - row) ** 2 == remaining:
            partition = tuple(stairs[i] - losses[i] for i in range(row))
            if (all(value > 0 for value in partition) and
                    all(partition[i] > partition[i + 1]
                        for i in range(len(partition) - 1))):
                require(sum(partition) == n * n - area, (n, area, partition))
                yield partition
        if row == n:
            return
        current = stairs[row]
        low = max(0, 0 if previous is None else current - previous + 1)
        high = min(remaining, current - 1)
        for loss in range(low, high + 1):
            losses[row] = loss
            yield from visit(row + 1, current - loss, remaining - loss)
        losses[row] = 0

    yield from visit(0, None, area)


def complete_signature_census(n: int, area: int) -> dict[tuple[int, ...], list[str]]:
    result = collections.defaultdict(list)
    count = 0
    for partition in fitted_partitions_at_area(n, area):
        word = path_from_partition(n, partition)
        actual = path_record(word)
        require(actual["area"] == area and root_filter_partition(n, word) == partition,
                (n, area, partition, actual))
        result[tuple(actual["descent_positions"])].append(word)
        count += 1
    require(count == sum(map(len, result.values())), (n, area, count))
    return dict(result)


def key_count(n: int, area: int) -> int:
    require(type(n) is int and type(area) is int and n >= 1 and area >= 0, (n, area))
    return safe_binomial(n - 5, area - 4)


def total_key_count(n: int) -> int:
    validate_order(n)
    return 2 ** (n - 5) if n >= 5 else 0


def component_census(n: int) -> dict:
    histogram = collections.Counter()
    paths = components = ordinary = heavy = equality_h = 0
    neutral = maximum_terminal_height = 0
    for word in ballot_words(n):
        certificate = even_gap_certificate(word)
        decomposition = component_decomposition(word, False)
        paths += 1
        components += certificate["component_count"]
        ordinary += certificate["ordinary_component_count"]
        neutral += decomposition["neutral_factors"]
        heavy += int(certificate["heavy"])
        equality_h += int(certificate["equality_h"])
        maximum_terminal_height = max(maximum_terminal_height,
                                      certificate["terminal_height"])
        histogram[certificate["deficit"]] += 1
    require(paths == math.comb(2 * n, n), (n, paths))
    return {"order": n, "actual_path_count": paths,
            "primitive_component_count": components,
            "ordinary_component_count": ordinary, "neutral_factor_count": neutral,
            "heavy_loss_path_count": heavy, "equality_h_path_count": equality_h,
            "maximum_terminal_height": maximum_terminal_height,
            "area_minus_even_descent_histogram": [[key, histogram[key]]
                                                   for key in sorted(histogram)],
            "all_strict_partition_inverses_checked": True,
            "component_area_and_peak_lemma_violations": 0,
            "loss_run_correspondence_violations": 0,
            "finite_evidence_not_the_arbitrary_order_proof": True}


def full_fiber_replay(n: int, area: int) -> dict:
    require((n, area) in FULL_FIBER_CENSUS_CELLS, (n, area))
    census = complete_signature_census(n, area)
    ordinary_count = area - 3
    verified = 0
    actual_words = 0
    for prefix in itertools.combinations(range(n - 5), ordinary_count - 1):
        ordinary = prefix + (n - 5,)
        pair = terminal_pair(n, ordinary, True)
        fiber = census.get(tuple(pair["signature"]), [])
        require(len(fiber) == 2 and
                set(fiber) == {row["word"] for row in pair["members"]},
                (n, area, ordinary, pair["signature"], fiber))
        verified += 1
        actual_words += len(fiber)
    require(verified == key_count(n, area), (n, area, verified, key_count(n, area)))
    return {"order": n, "area": area,
            "complete_fixed_area_actual_path_count": sum(map(len, census.values())),
            "complete_fixed_area_signature_count": len(census),
            "terminal_gap_five_complete_binary_fibers": verified,
            "actual_words_in_these_fibers": actual_words,
            "third_or_additional_actual_members": 0,
            "complete_fixed_area_path_census_performed": True,
            "all_pair_strict_inverses_checked": True,
            "finite_evidence_not_the_arbitrary_order_proof": True}


def formula_replay(n: int) -> dict:
    validate_order(n)
    coefficients = {area: key_count(n, area) for area in range(4, 13)}
    require(sum(key_count(n, area) for area in range(4, n + 1)) == total_key_count(n), n)
    for area in range(4, 13):
        expected = safe_binomial(n - 5, area - 4)
        require(coefficients[area] == expected, (n, area))
    return {"order": n, "key_counts_by_area": {str(area): value
                                               for area, value in coefficients.items()},
            "total_complete_binary_key_count": total_key_count(n),
            "total_actual_path_count_in_these_fibers": 2 * total_key_count(n),
            "total_actual_key_deficit": total_key_count(n),
            "area_generating_polynomial": "x^4(1+x)^(n-5) for n>=5; zero for n<5",
            "area_seven_terminal_gap_five_count": key_count(n, 7),
            "area_seven_old_constructed_subfamily_count": safe_binomial(n - 8, 3),
            "area_seven_untouched_terminal_gap_five_residual":
                key_count(n, 7) - safe_binomial(n - 8, 3)}


def representative_ordinary(n: int) -> list[tuple[int, ...]]:
    validate_order(n, 12)
    return [(n - 5,), (0, n - 5), (0, 1, n - 5), (0, 2, 4, n - 5)]


def representative_replay(n: int) -> dict:
    require(n in REPRESENTATIVE_ORDERS, n)
    check_inverse = n <= 50
    records = [terminal_pair(n, ordinary, check_inverse)
               for ordinary in representative_ordinary(n)]
    require(len({tuple(row["signature"]) for row in records}) ==
            len({(row["area"], tuple(row["signature"])) for row in records}), n)
    return {"order": n, "selected_fiber_count": len(records),
            "strict_inverse_checked_for_every_member": check_inverse,
            "complete_finite_census_performed": False,
            "records": records}


def arbitrary_order_theorem() -> dict:
    return {
        "ordinary_parameters": "O=P union {n-5}, P any (r-1)-subset of {0,...,n-6}, r>=1",
        "orders": "n>=r+4, equivalently n>=5 and 1<=r<=n-4",
        "area": "r+3",
        "complete_members": ["H(n-4;O)", "H(n-2;O)"],
        "common_zero_rows": "B(O) union {n-2}",
        "common_even_descents": "{2o+2:o in O}",
        "full_fiber_proof": "the primitive-component area/peak gap forces every same-key path to be H with no terminal ordinary row; E recovers O and membership of n-2 in C_2(h) leaves exactly h=n-4,n-2",
        "key_count_at_area_a": "binomial(n-5,a-4), with safe vanishing",
        "area_generating_polynomial": "x^4(1+x)^(n-5) for n>=5",
        "all_area_total": "2^(n-5) complete binary keys and the same actual key deficit",
        "area_seven_specialization": "binomial(n-5,3), exactly Section 226 HH terminal gap 5",
        "different_ordinary_sets_have_different_keys": True,
        "natural_area_partner_constructed": False,
        "actual_individual_second_exponent_found": False,
        "original_problem_solved": False,
    }


def build_analysis() -> dict:
    component_rows = [component_census(n) for n in COMPONENT_CENSUS_ORDERS]
    fiber_rows = [full_fiber_replay(n, area) for n, area in FULL_FIBER_CENSUS_CELLS]
    formula_rows = [formula_replay(n) for n in FORMULA_REPLAY_ORDERS]
    representative_rows = [representative_replay(n) for n in REPRESENTATIVE_ORDERS]
    return {
        "metadata": {"round": ROUND, "section": SECTION,
                     "title": "arbitrary-area complete terminal-gap-five fibers",
                     "target_file_read": False, "saved_target_compared": False,
                     "solver_used": False, "old_formal_witnesses_modified": False,
                     "github_uploaded": False, "update_package_created": False,
                     "full_repository_tests_run": False, "next_round_started": False},
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_primitive_component_census": component_rows,
        "finite_complete_fixed_area_fiber_census": fiber_rows,
        "formula_replays": formula_rows,
        "higher_order_representatives": representative_rows,
        "evidence_summary": {
            "full_ballot_orders": list(COMPONENT_CENSUS_ORDERS),
            "full_ballot_path_count": sum(row["actual_path_count"] for row in component_rows),
            "primitive_component_count": sum(row["primitive_component_count"]
                                             for row in component_rows),
            "fixed_area_census_cell_count": len(fiber_rows),
            "complete_binary_fibers_verified": sum(
                row["terminal_gap_five_complete_binary_fibers"] for row in fiber_rows),
            "additional_actual_members_found": sum(
                row["third_or_additional_actual_members"] for row in fiber_rows),
            "formula_order_count": len(formula_rows),
            "representative_order_count": len(representative_rows),
            "finite_census_is_not_used_as_the_arbitrary_order_proof": True},
        "scope_boundary": "a reusable exact family of complete binary actual fibers, not an arbitrary-area census, a union with all old families, a natural area partner, an actual individual second exponent, or a solution of the original problem",
    }


def main() -> None:
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
