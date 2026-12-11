#!/usr/bin/env python3
"""Independent standard-library replay for Branch 01 Round 001.

No project module or repository file is imported or read.  Ballot paths, Type-B
area, descents, strict diagrams, primitive components, loss thresholds, H-fibers,
collision rules, and sharp families are rebuilt locally.  Normal and optimized
runs emit the same canonical bytes.  Finite censuses are not the general proof.
"""
from __future__ import annotations

import collections
import itertools
import json
import math
import sys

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

BRANCH = "01"
ROUND = 1
DATE = "2026-12-11"
BASE_COMMIT = "eee958eed7ef3f7eaac50a209b41e2283861bed5"
FULL_CENSUS_ORDERS = tuple(range(1, 11))
H_CENSUS_ORDERS = tuple(range(2, 14))
SHARP_AREAS = tuple(range(3, 15)) + (33, 103)
def validate_ordinary(n: int, ordinary, gap_three: bool = True) -> tuple[int, ...]:
    validate_order(n, 2)
    require(type(ordinary) is tuple, (n, ordinary))
    require(list(ordinary) == sorted(set(ordinary)) and
            all(type(row) is int and 0 <= row < n for row in ordinary),
            (n, ordinary))
    if gap_three:
        require(n - 1 not in ordinary, (n, ordinary, "ordinary terminal run"))
    return ordinary

def ordinary_base(n: int, ordinary) -> set[int]:
    ordinary = validate_ordinary(n, ordinary, False)
    return set(ordinary) | {row + 1 for row in ordinary if row < n - 1}

def ordinary_even(n: int, ordinary) -> set[int]:
    ordinary = validate_ordinary(n, ordinary, False)
    return {2 * row + 2 for row in ordinary if row < n - 1}

def block_token(n: int, heavy: int) -> set[int]:
    validate_order(n, 2)
    require(type(heavy) is int and 0 <= heavy <= n - 2, (n, heavy))
    return {heavy} | ({heavy + 2} if heavy + 2 < n else set())

def signature_from_components(n: int, zero: set[int], even: set[int]) -> tuple[int, ...]:
    validate_order(n, 2)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    require(all(type(position) is int and 2 <= position < 2 * n and
                position % 2 == 0 for position in even), even)
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(odd | even))

def h_losses(n: int, heavy: int, ordinary, gap_three: bool = True) -> dict[int, int]:
    ordinary = validate_ordinary(n, ordinary, gap_three)
    require(type(heavy) is int and 0 <= heavy <= n - 2 and
            not {heavy, heavy + 1} & set(ordinary), (n, heavy, ordinary))
    return {heavy: 2, heavy + 1: 1, **{row: 1 for row in ordinary}}

def partition_from_losses(n: int, losses: dict[int, int]) -> tuple[int, ...]:
    validate_order(n, 2)
    require(all(type(row) is int and 0 <= row < n and
                type(loss) is int and loss >= 0 for row, loss in losses.items()),
            (n, losses))
    beta = tuple(losses.get(row, 0) for row in range(n))
    partition = [value - beta[row] for row, value in enumerate(staircase(n))]
    while partition and partition[-1] == 0:
        partition.pop()
    require(all(value > 0 for value in partition) and
            all(partition[i] > partition[i + 1]
                for i in range(len(partition) - 1)), (n, losses, partition))
    require(sum(partition) == n * n - sum(beta), (n, losses, partition))
    return tuple(partition)

def h_components(n: int, heavy: int, ordinary) -> tuple[set[int], set[int]]:
    h_losses(n, heavy, ordinary)
    return ordinary_base(n, ordinary) | block_token(n, heavy), ordinary_even(n, ordinary)

def h_signature(n: int, heavy: int, ordinary) -> tuple[int, ...]:
    zero, even = h_components(n, heavy, ordinary)
    return signature_from_components(n, zero, even)

def h_word(n: int, heavy: int, ordinary) -> str:
    losses = h_losses(n, heavy, ordinary)
    partition_from_losses(n, losses)
    return replace_en_with_ne(corner_word(n, tuple(sorted(losses))), heavy)

def h_member(n: int, heavy: int, ordinary, check_inverse: bool = False) -> dict:
    ordinary = validate_ordinary(n, ordinary)
    losses = h_losses(n, heavy, ordinary)
    partition = partition_from_losses(n, losses)
    word = h_word(n, heavy, ordinary)
    actual = path_record(word)
    zero, even = h_components(n, heavy, ordinary)
    signature = signature_from_components(n, zero, even)
    require(actual["area"] == len(ordinary) + 3 and
            tuple(actual["descent_positions"]) == signature,
            (n, heavy, ordinary, actual, signature))
    even_count = sum(position % 2 == 0 for position in actual["descent_positions"])
    require(actual["area"] - even_count == 3, (n, heavy, ordinary, actual))
    if check_inverse:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word,
                (n, heavy, ordinary, partition, word))
    return {"heavy_start": heavy, "ordinary_rows": list(ordinary), "word": word,
            "area": actual["area"], "zero_rows": sorted(zero),
            "even_descents": sorted(even), "signature": list(signature),
            "strict_partition": list(partition),
            "loss_vector": [losses.get(row, 0) for row in range(n)],
            "strict_inverse_checked": check_inverse}

def h_readings(n: int):
    """Every legal gap-three H-reading; n-1 cannot be an ordinary row."""
    validate_order(n, 2)
    for heavy in range(n - 1):
        available = [row for row in range(n - 1) if row not in (heavy, heavy + 1)]
        for size in range(len(available) + 1):
            for ordinary in itertools.combinations(available, size):
                yield heavy, ordinary

def ledger_certificate(word: str, check_strict_support: bool = True) -> dict:
    """Replay a-e >= X+2r+tau and its exact componentwise equality condition."""
    decomposition = component_decomposition(word, check_strict_support)
    components = decomposition["components"]
    area = decomposition["area"]
    even = decomposition["even_descent_count"]
    extra_by_component = [row["area"] - row["m"] for row in components]
    require(all(value >= 0 and (value == 0) == row["ordinary"]
                for value, row in zip(extra_by_component, components)), word)
    extra = sum(extra_by_component)
    nonordinary = sum(not row["ordinary"] for row in components)
    tau = int(bool(components) and components[-1]["terminal"] and
              components[-1]["ordinary"])
    lower_bound = extra + 2 * nonordinary + tau
    gap = area - even
    saturated = all(row["ordinary"] or row["even_descents"] == row["m"] - 2
                    for row in components)
    require(gap >= lower_bound and (gap == lower_bound) == saturated,
            (word, gap, lower_bound, components))
    result = {"area": area, "even_descents": even, "gap": gap,
              "extra_loss_X": extra, "nonordinary_component_count_r": nonordinary,
              "ordinary_terminal_tau": tau, "ledger_lower_bound": lower_bound,
              "ledger_slack": gap - lower_bound,
              "all_nonordinary_components_peak_saturated": saturated,
              "component_excesses": extra_by_component}
    if check_strict_support:
        result["loss_vector"] = list(decomposition["loss_vector"])
    return result

def threshold_north_replay(word: str, losses) -> int:
    """Check x=d_y before reflection, where d_y=min{i<y:i+beta_i>=y}."""
    n = len(word) // 2
    beta = tuple(losses)
    require(len(beta) == n, (word, beta))
    x = y = checked = 0
    for step in word:
        if step == "N":
            if y <= n:
                candidates = [row for row in range(y) if row + beta[row] >= y]
                threshold = min(candidates) if candidates else y
                require(x == threshold, (word, y, x, threshold, beta))
                checked += 1
            y += 1
        else:
            x += 1
    return checked

def h_reading_from_losses(n: int, losses) -> tuple[int, tuple[int, ...]]:
    validate_order(n, 2)
    beta = tuple(losses)
    require(len(beta) == n and all(type(value) is int and value >= 0 for value in beta),
            (n, beta))
    heavy_rows = [row for row, value in enumerate(beta) if value >= 2]
    require(len(heavy_rows) == 1 and beta[heavy_rows[0]] == 2 and
            set(beta) <= {0, 1, 2}, (n, beta))
    heavy = heavy_rows[0]
    require(heavy + 1 < n and beta[heavy + 1] == 1, (n, beta))
    ordinary = tuple(row for row, value in enumerate(beta)
                     if value == 1 and row != heavy + 1)
    require(n - 1 not in ordinary, (n, beta, "ordinary terminal run"))
    require(all(beta[row] == value for row, value in
                h_losses(n, heavy, ordinary).items()), (n, beta))
    return heavy, ordinary

def decode_gap_three_h(word: str, check_inverse: bool = False) -> tuple[int, tuple[int, ...]]:
    n = len(word) // 2
    certificate = ledger_certificate(word, True)
    require(certificate["gap"] == 3 and certificate["extra_loss_X"] == 1 and
            certificate["nonordinary_component_count_r"] == 1 and
            certificate["ordinary_terminal_tau"] == 0 and
            certificate["ledger_slack"] == 0, (word, certificate))
    reading = h_reading_from_losses(n, certificate["loss_vector"])
    require(h_word(n, *reading) == word, (word, reading))
    if check_inverse:
        partition = root_filter_partition(n, word)
        require(path_from_partition(n, partition) == word, (word, partition))
    return reading

def internal_starts(n: int, ordinary) -> tuple[int, ...]:
    """Starts with C_2(h) contained in B(O), written without token enumeration."""
    ordinary = validate_ordinary(n, ordinary)
    rows = set(ordinary)
    result = []
    for heavy in range(n - 1):
        if {heavy, heavy + 1} & rows:
            continue
        if heavy == n - 2:
            if n - 3 in rows:
                result.append(heavy)
        elif heavy - 1 in rows and heavy + 2 in rows:
            result.append(heavy)
    return tuple(result)

def nonterminal_bridge(n: int, ordinary, new_row: int) -> tuple[int, ...]:
    ordinary = validate_ordinary(n, ordinary)
    rows = set(ordinary)
    if 3 <= new_row <= n - 4 and {new_row - 3, new_row + 2} <= rows and \
            not {new_row - 2, new_row - 1, new_row, new_row + 1} & rows:
        return new_row - 2, new_row
    return ()

def terminal_bridge(n: int, ordinary, new_row: int) -> tuple[int, ...]:
    ordinary = validate_ordinary(n, ordinary)
    rows = set(ordinary)
    if new_row == n - 2 and n >= 5 and n - 5 in rows and \
            not {n - 4, n - 3, n - 2, n - 1} & rows:
        return n - 4, n - 2
    return ()

def collision_starts(n: int, heavy: int, ordinary) -> tuple[str, tuple[int, ...]]:
    """Closed-form solution of B(O) union C_2(k)=B(O) union C_2(h)."""
    ordinary = validate_ordinary(n, ordinary)
    h_losses(n, heavy, ordinary)
    base_rows = ordinary_base(n, ordinary)
    target = base_rows | block_token(n, heavy)
    if block_token(n, heavy) <= base_rows:
        starts = internal_starts(n, ordinary)
        kind = "internal"
    else:
        new_rows = target - base_rows
        require(len(new_rows) in (1, 2), (n, heavy, ordinary, new_rows))
        starts = (heavy,)
        kind = "external_singleton"
        if len(new_rows) == 1:
            new_row = next(iter(new_rows))
            pair = nonterminal_bridge(n, ordinary, new_row)
            if pair:
                starts, kind = pair, "external_nonterminal_bridge"
            else:
                pair = terminal_bridge(n, ordinary, new_row)
                if pair:
                    starts, kind = pair, "external_terminal_bridge"
    require(starts and list(starts) == sorted(set(starts)), (n, heavy, ordinary, starts))
    # Independent set-equation replay, including possible illegal intermediate starts.
    expected = tuple(candidate for candidate in range(n - 1)
                     if not {candidate, candidate + 1} & set(ordinary) and
                     base_rows | block_token(n, candidate) == target)
    require(starts == expected, (n, heavy, ordinary, starts, expected))
    return kind, starts

def complete_h_fiber(n: int, heavy: int, ordinary,
                     check_inverse: bool = False) -> dict:
    ordinary = validate_ordinary(n, ordinary)
    kind, starts = collision_starts(n, heavy, ordinary)
    members = [h_member(n, start, ordinary, check_inverse) for start in starts]
    signatures = {tuple(row["signature"]) for row in members}
    words = {row["word"] for row in members}
    require(len(signatures) == 1 and len(words) == len(starts),
            (n, heavy, ordinary, signatures, words))
    return {"order": n, "area": len(ordinary) + 3,
            "ordinary_rows": list(ordinary), "class_kind": kind,
            "heavy_starts": list(starts), "complete_actual_fiber_size": len(starts),
            "signature": list(next(iter(signatures))), "members": members,
            "complete_actual_fiber": True}

def actual_gap_three_census(n: int) -> dict:
    """Complete actual-path census at one order, used only as finite evidence."""
    validate_order(n, 1)
    groups = collections.defaultdict(list)
    path_count = 0
    for word in ballot_words(n):
        actual = path_record(word)
        ledger = ledger_certificate(word, False)
        path_count += 1
        even = sum(position % 2 == 0 for position in actual["descent_positions"])
        require(ledger["even_descents"] == even and ledger["area"] == actual["area"],
                (n, word, actual, ledger))
        if actual["area"] - even == 3:
            groups[(actual["area"], tuple(actual["descent_positions"]))].append(word)
    require(path_count == math.comb(2 * n, n), (n, path_count))
    multiplicity = collections.Counter()
    kinds = collections.Counter()
    checked_words = threshold_steps = 0
    for (area, _signature), words in sorted(groups.items()):
        reading = decode_gap_three_h(words[0], True)
        fiber = complete_h_fiber(n, *reading, check_inverse=True)
        require(set(words) == {row["word"] for row in fiber["members"]} and
                area == fiber["area"], (n, area, reading, words, fiber))
        for word in words:
            certificate = ledger_certificate(word, True)
            require(certificate["gap"] == 3 and certificate["ledger_slack"] == 0,
                    (n, word, certificate))
            threshold_steps += threshold_north_replay(word, certificate["loss_vector"])
        multiplicity[len(words)] += 1
        kinds[fiber["class_kind"]] += 1
        checked_words += len(words)
    return {"order": n, "actual_path_count": path_count,
            "refined_ledger_checked_on_every_path": True,
            "refined_ledger_or_equality_violations": 0,
            "gap_three_key_count": len(groups), "gap_three_path_count": checked_words,
            "gap_three_threshold_north_step_count": threshold_steps,
            "fiber_multiplicity_histogram": [[key, multiplicity[key]]
                                               for key in sorted(multiplicity)],
            "class_kind_histogram": [[key, kinds[key]] for key in sorted(kinds)],
            "complete_actual_fibers_matched": len(groups),
            "unexpected_or_missing_actual_members": 0,
            "all_gap_three_strict_inverses_checked": True}

def h_reading_census(n: int) -> dict:
    validate_order(n, 2)
    groups = collections.defaultdict(list)
    readings = 0
    for heavy, ordinary in h_readings(n):
        groups[(len(ordinary) + 3, h_signature(n, heavy, ordinary))].append((heavy, ordinary))
        readings += 1
    multiplicity = collections.Counter()
    kinds = collections.Counter()
    for key, readings_in_fiber in groups.items():
        heavy, ordinary = readings_in_fiber[0]
        kind, starts = collision_starts(n, heavy, ordinary)
        require(len(readings_in_fiber) == len(starts) and
                {row[0] for row in readings_in_fiber} == set(starts) and
                all(row[1] == ordinary for row in readings_in_fiber),
                (n, key, readings_in_fiber, starts))
        multiplicity[len(starts)] += 1
        kinds[kind] += 1
    return {"order": n, "legal_gap_three_h_reading_count": readings,
            "distinct_h_key_count": len(groups),
            "fiber_multiplicity_histogram": [[key, multiplicity[key]]
                                               for key in sorted(multiplicity)],
            "class_kind_histogram": [[key, kinds[key]] for key in sorted(kinds)],
            "all_h_classes_match_closed_form": True}

def maximum_gap_three_fiber_size(area: int) -> int:
    require(type(area) is int and area >= 0, area)
    if area < 3:
        return 0
    if area == 3:
        return 1
    if area == 4:
        return 2
    return area - 3

def sharp_area_fiber(area: int, check_inverse: bool = False) -> dict:
    require(type(area) is int and area >= 3, area)
    if area == 3:
        n, heavy, ordinary = 2, 0, ()
    elif area == 4:
        n, heavy, ordinary = 5, 3, (0,)
    else:
        size = area - 3
        n = 3 * size
        ordinary = tuple(range(0, n, 3))
        heavy = 1
    fiber = complete_h_fiber(n, heavy, ordinary, check_inverse)
    require(fiber["complete_actual_fiber_size"] == maximum_gap_three_fiber_size(area),
            (area, fiber))
    if area >= 5:
        require(fiber["heavy_starts"] == list(range(1, n, 3)) and
                fiber["class_kind"] == "internal", (area, fiber))
    return {"area": area, "order": fiber["order"],
            "ordinary_rows": fiber["ordinary_rows"],
            "heavy_starts": fiber["heavy_starts"], "class_kind": fiber["class_kind"],
            "sharp_maximum_fiber_size": fiber["complete_actual_fiber_size"],
            "complete_actual_fiber": True,
            "strict_inverse_checked_for_every_member": check_inverse,
            "signature": fiber["signature"]}

def arbitrary_order_theorems() -> dict:
    return {
        "refined_component_ledger": {
            "formula": "a-e >= X+2r+tau",
            "definitions": "x_j=a_j-m_j; X=sum x_j; r=# nonordinary components; tau=1 exactly for an ordinary terminal component",
            "equality": "equality iff every nonordinary component has exactly m_j-2 even-position peaks",
        },
        "gap_three_loss_classification": {
            "formula": "X=1, r=1, tau=0",
            "losses": "one beta_h=2, beta_(h+1)=1, all other positive losses are single 1s, and n-1 is not an ordinary row",
            "actual_shape": "exactly the H-readings H(n,h;O) with n-1 notin O",
        },
        "complete_h_fiber": {
            "formula": "{H(n,k;O): k legal and B(O) union C_2(k)=B(O) union C_2(h)}",
            "ordinary_recovery": "E(O)={2o+2:o in O} is injective because n-1 notin O",
            "internal": "C_2(h) subset B(O); all and only internal starts form the fiber",
            "external": "singleton except a nonterminal bridge or a terminal bridge, each of size exactly two",
        },
        "internal_start_rule": {
            "nonterminal": "0<=h<=n-3; h-1 and h+2 belong to O; h and h+1 do not",
            "terminal": "h=n-2; n-3 belongs to O; n-2 and n-1 do not",
        },
        "external_bridge_rules": {
            "nonterminal": "3<=u<=n-4; {u-3,u+2} subset O; {u-2,u-1,u,u+1} disjoint from O; starts {u-2,u}",
            "terminal": "n>=5; n-5 in O; {n-4,n-3,n-2,n-1} disjoint from O; starts {n-4,n-2}",
        },
        "sharp_multiplicity": {
            "upper_bound": "at area a>=3, a gap-three full fiber has at most max(2,a-3) members, with area-three singleton",
            "exact_maximum": "1 for a=3; 2 for a=4; a-3 for a>=5",
            "sharp_family": "for r>=2, n=3r, O={0,3,...,3r-3}, starts {1,4,...,3r-2}; area r+3 and complete fiber size r",
            "unbounded": True,
            "area_seven_recovered": "maximum four, attained at n=12 by O={0,3,6,9}",
            "area_eight_example": "maximum five, attained at n=15 by O={0,3,6,9,12}; not an area-eight census",
        },
    }

def selected_examples() -> dict:
    triple = complete_h_fiber(9, 1, (0, 3, 6), True)
    nonterminal = complete_h_fiber(7, 1, (0, 5), True)
    terminal = complete_h_fiber(5, 3, (0,), True)
    quintuple = complete_h_fiber(15, 1, (0, 3, 6, 9, 12), True)
    require(triple["complete_actual_fiber_size"] == 3 and
            triple["heavy_starts"] == [1, 4, 7] and
            triple["class_kind"] == "internal", triple)
    require(nonterminal["heavy_starts"] == [1, 3] and
            nonterminal["class_kind"] == "external_nonterminal_bridge", nonterminal)
    require(terminal["heavy_starts"] == [1, 3] and
            terminal["class_kind"] == "external_terminal_bridge", terminal)
    require(quintuple["complete_actual_fiber_size"] == 5 and
            quintuple["heavy_starts"] == [1, 4, 7, 10, 13], quintuple)
    return {"minimal_internal_triple_nine_area_six": triple,
            "minimal_gap_three_nonterminal_bridge": nonterminal,
            "round222_terminal_pair_as_external_bridge": terminal,
            "area_eight_complete_quintuple_at_order_fifteen": quintuple}

def build_analysis() -> dict:
    actual_rows = [actual_gap_three_census(n) for n in FULL_CENSUS_ORDERS]
    h_rows = [h_reading_census(n) for n in H_CENSUS_ORDERS]
    sharp_rows = [sharp_area_fiber(area, area <= 14) for area in SHARP_AREAS]
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "refined primitive-component ledger and complete gap-three H-fibers",
            "public_base_commit": BASE_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "next_round_started": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "finite_complete_actual_gap_three_census": actual_rows,
        "finite_all_h_reading_classification": h_rows,
        "sharp_area_replays": sharp_rows,
        "selected_examples": selected_examples(),
        "evidence_summary": {
            "full_ballot_orders": list(FULL_CENSUS_ORDERS),
            "full_ballot_path_count": sum(row["actual_path_count"] for row in actual_rows),
            "complete_gap_three_key_count": sum(row["gap_three_key_count"] for row in actual_rows),
            "complete_gap_three_path_count": sum(row["gap_three_path_count"] for row in actual_rows),
            "refined_ledger_or_equality_violations": sum(
                row["refined_ledger_or_equality_violations"] for row in actual_rows),
            "gap_three_threshold_north_step_count": sum(
                row["gap_three_threshold_north_step_count"] for row in actual_rows),
            "unexpected_or_missing_actual_members": sum(
                row["unexpected_or_missing_actual_members"] for row in actual_rows),
            "all_h_reading_orders": list(H_CENSUS_ORDERS),
            "all_h_reading_count": sum(row["legal_gap_three_h_reading_count"] for row in h_rows),
            "all_h_key_count": sum(row["distinct_h_key_count"] for row in h_rows),
            "sharp_area_count": len(sharp_rows),
            "largest_explicit_complete_fiber_size": max(
                row["sharp_maximum_fiber_size"] for row in sharp_rows),
            "finite_census_is_not_used_as_the_arbitrary_order_proof": True,
        },
        "scope_boundary": "all actual gap-three fibers and their sharp area-by-area maximum multiplicities; not an arbitrary-gap classification, not an area-eight panoramic census, not a natural area partner, and not a solution of the original problem",
    }

if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
