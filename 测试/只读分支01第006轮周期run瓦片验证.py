#!/usr/bin/env python3
"""Independent standard-library replay for Branch 01 Round 006.

No project module or repository file is imported or read.  Local run signatures,
the finite periodic tile table, H/Q residual constructions, complete periodic
R-groups, and high-rank representatives are rebuilt independently.  Small-order
H words are also checked by central-closure Type-A root filters and by corner
words with local EN/NE edits.  Normal and optimized runs emit identical
canonical bytes.  Finite audits are evidence, not the arbitrary-rank proof.
"""

import collections
import functools
import hashlib
import itertools
import json
import math
import sys
from types import SimpleNamespace


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")



def independent_area(word: str) -> int:
    n = len(word) // 2
    x = y = result = 0
    for step in word:
        if step == "N":
            result += min(y, 2 * n - y) - x
            y += 1
        else:
            x += 1
    return result


def central_closure(prefix: str) -> str:
    height = 0
    for step in prefix:
        height += 1 if step == "N" else -1
        require(height >= 0, prefix)
    return prefix + "".join("E" if step == "N" else "N"
                            for step in reversed(prefix))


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


def conjugate_partition(partition) -> tuple[int, ...]:
    partition = tuple(partition)
    require(all(type(value) is int and value > 0 for value in partition) and
            all(partition[index] >= partition[index + 1]
                for index in range(len(partition) - 1)), partition)
    return tuple(sum(row > column for row in partition)
                 for column in range(partition[0] if partition else 0))


def root_filter_partition(n: int, word: str) -> tuple[int, ...]:
    vector = area_vector_type_a(central_closure(word))
    m = len(vector)
    rows = []
    for row in range(m):
        index = m - 1 - row
        require(0 <= vector[index] <= index, (word, vector, index))
        rows.append(index - vector[index])
    while rows and rows[-1] == 0:
        rows.pop()
    gamma = tuple(rows)
    require(conjugate_partition(gamma) == gamma, (word, gamma))
    partition = tuple(row - index for index, row in enumerate(gamma) if row > index)
    require(all(partition[index] > partition[index + 1]
                for index in range(len(partition) - 1)), (word, partition))
    require(independent_area(word) == n * n - sum(partition), (word, partition))
    return partition


def path_from_partition(n: int, partition) -> str:
    partition = tuple(partition)
    require(all(type(value) is int and value > 0 for value in partition) and
            all(partition[index] > partition[index + 1]
                for index in range(len(partition) - 1)), partition)
    shifted = frozenset((row, row + offset) for row, part in enumerate(partition)
                        for offset in range(part))
    triangle = frozenset((i, j) for i in range(2 * n) for j in range(2 * n)
                         if i < j and i + j <= 2 * n - 1)
    transformed = frozenset((i, 2 * n - 1 - j) for i, j in shifted)
    require(transformed <= triangle, (n, partition))
    ideal = triangle - transformed
    word = []
    x = y = previous_x = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        entries = [i for i, j in ideal if j == y]
        require(all(0 <= i < capacity for i in entries), (n, y, entries))
        new_x = min(entries) if entries else capacity
        if new_x < previous_x:
            while len(word) < 2 * n:
                require(x < y, (n, partition, "terminal E"))
                word.append("E")
                x += 1
            break
        while previous_x < new_x:
            require(x < y, (n, partition, "E"))
            word.append("E")
            x += 1
            previous_x += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(root_filter_partition(n, result) == partition and
            independent_area(result) == n * n - sum(partition), (n, partition, result))
    return result


def maximal_runs(rows) -> list[tuple[int, int]]:
    result = []
    for row in rows:
        if result and row == result[-1][0] + result[-1][1]:
            result[-1] = (result[-1][0], result[-1][1] + 1)
        else:
            result.append((row, 1))
    return result


def corner_word(n: int, support) -> str:
    support = tuple(support)
    require(support and list(support) == sorted(set(support)) and
            all(0 <= row < n for row in support), (n, support))
    pieces = []
    position = 0
    for number, (start, length) in enumerate(maximal_runs(support)):
        gap = start - position if number == 0 else start - position - 1
        require(gap >= 0, (n, support, gap))
        pieces.append("NE" * gap)
        terminal = start + length == n
        pieces.append("NN" + "EN" * (length - 1) + ("" if terminal else "EE"))
        position = start + length
    pieces.append("NE" * max(0, n - 1 - position))
    result = "".join(pieces)
    require(len(result) == 2 * n and independent_area(result) == len(support),
            (n, support, result))
    return result


def replace_en_with_ne(word: str, heavy_row: int) -> str:
    position = 2 * heavy_row + 2
    require(word[position:position + 2] == "EN", (word, heavy_row, position))
    return word[:position] + "NE" + word[position + 2:]


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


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


def descent_signature(word: str) -> tuple[int, ...]:
    require(type(word) is str and len(word) % 2 == 0 and
            set(word) <= {"N", "E"}, word)
    return tuple(index + 1 for index in range(len(word) - 1)
                 if word[index:index + 2] == "NE")


def even_rows_from_signature(n: int, signature) -> tuple[int, ...]:
    validate_order(n)
    signature = tuple(signature)
    require(list(signature) == sorted(set(signature)) and
            all(type(position) is int and 1 <= position <= 2 * n - 1
                for position in signature), (n, signature))
    rows = tuple(position // 2 - 1 for position in signature if position % 2 == 0)
    require(all(0 <= row <= n - 2 for row in rows), (n, signature, rows))
    return rows


def zero_rows_from_signature(n: int, signature) -> set[int]:
    signature = tuple(signature)
    even_rows_from_signature(n, signature)
    return {row for row in range(n) if 2 * row + 1 not in signature}


def signature_from_zero_even(n: int, zero: set[int], even_rows) -> tuple[int, ...]:
    validate_order(n)
    rows = tuple(even_rows)
    require(list(rows) == sorted(set(rows)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in rows), rows)
    require(all(type(row) is int and 0 <= row < n for row in zero), zero)
    even = {2 * row + 2 for row in rows}
    odd = set(range(1, 2 * n, 2)) - {2 * row + 1 for row in zero}
    return tuple(sorted(even | odd))


def validate_beta(n: int, beta) -> tuple[int, ...]:
    validate_order(n)
    beta = tuple(beta)
    require(len(beta) == n and
            all(type(value) is int and value >= 0 for value in beta), (n, beta))
    return beta


def fitted_partition_from_beta(n: int, beta):
    """Return the fitted strict partition, or None for an illegal loss vector."""
    beta = validate_beta(n, beta)
    partition = [2 * n - 1 - 2 * row - beta[row] for row in range(n)]
    while partition and partition[-1] == 0:
        partition.pop()
    if any(value <= 0 for value in partition):
        return None
    if any(partition[row] <= partition[row + 1]
           for row in range(len(partition) - 1)):
        return None
    return tuple(partition)


def word_from_losses(n: int, beta) -> str:
    """Linear threshold inverse; no quadratic root-poset object is constructed."""
    beta = validate_beta(n, beta)
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (n, beta, "nonfitted loss vector"))
    word = []
    x = y = previous_x = 0
    while len(word) < 2 * n:
        capacity = min(y, 2 * n - y)
        new_x = next((row for row in range(min(capacity, n))
                      if row + beta[row] >= y), capacity)
        if new_x < previous_x:
            while len(word) < 2 * n:
                require(x < y, (n, beta, "invalid terminal E run"))
                word.append("E")
                x += 1
            break
        while previous_x < new_x:
            require(x < y, (n, beta, "invalid E step"))
            word.append("E")
            x += 1
            previous_x += 1
        if len(word) == 2 * n:
            break
        word.append("N")
        y += 1
    result = "".join(word)
    require(len(result) == 2 * n, (n, beta, result))
    return result


def losses_from_word(word: str) -> tuple[int, ...]:
    """Recover beta by a difference array over ideal-cell column intervals."""
    n = len(word) // 2
    validate_order(n)
    require(set(word) <= {"N", "E"}, word)
    difference = [0] * (n + 1)
    x = y = 0
    for step in word:
        if step == "N":
            capacity = min(y, 2 * n - y)
            require(0 <= x <= capacity <= n, (word, x, y, capacity))
            difference[x] += 1
            difference[capacity] -= 1
            y += 1
        else:
            x += 1
    beta = []
    value = 0
    for row in range(n):
        value += difference[row]
        beta.append(value)
    require(all(loss >= 0 for loss in beta), (word, beta))
    return tuple(beta)


def area_from_losses(beta) -> int:
    require(all(type(value) is int and value >= 0 for value in beta), beta)
    return sum(beta)


def positive_loss_runs(beta) -> list[tuple[int, tuple[int, ...], bool]]:
    beta = tuple(beta)
    require(beta and all(type(value) is int and value >= 0 for value in beta), beta)
    rows = [row for row, value in enumerate(beta) if value]
    result = []
    start = 0
    while start < len(rows):
        stop = start + 1
        while stop < len(rows) and rows[stop] == rows[stop - 1] + 1:
            stop += 1
        first, last = rows[start], rows[stop - 1] + 1
        result.append((first, beta[first:last], last == len(beta)))
        start = stop
    return result


def reduce_run(run, terminal: bool) -> tuple[int, ...]:
    run = tuple(run)
    require(run and all(type(value) is int and value > 0 for value in run) and
            type(terminal) is bool, (run, terminal))
    if all(value == 1 for value in run):
        return (1,)
    heavy = [row for row, value in enumerate(run) if value >= 2]
    first, last = heavy[0], heavy[-1]
    out = [run[first]]
    previous_heavy = first
    for row in heavy[1:]:
        if row > previous_heavy + 1:
            out.append(1)
        out.append(run[row])
        previous_heavy = row
    trailing = len(run) - last - 1
    require(trailing >= 1, (run, terminal))
    out.extend([1] * (min(trailing, 2) if terminal else 1))
    return tuple(out)


def validate_canonical_core(core, terminal: bool) -> tuple[int, ...]:
    core = tuple(core)
    require(core and all(type(value) is int and value > 0 for value in core) and
            type(terminal) is bool, (core, terminal))
    if core == (1,):
        return core
    heavy = [row for row, value in enumerate(core) if value >= 2]
    require(heavy and heavy[0] == 0, (core, "leading ordinary row"))
    for left, right in zip(heavy, heavy[1:]):
        require(right in (left + 1, left + 2) and
                (right == left + 1 or core[left + 1] == 1),
                (core, "uncompressed internal block"))
    trailing = len(core) - heavy[-1] - 1
    require(trailing >= 1 and all(value == 1 for value in core[heavy[-1] + 1:]) and
            ((not terminal and trailing == 1) or (terminal and trailing in (1, 2))) and
            reduce_run(core, terminal) == core, (core, terminal))
    return core


@functools.lru_cache(None)
def atomic_core_record(core, terminal: bool) -> dict:
    core = validate_canonical_core(core, terminal)
    n = len(core) + int(not terminal)
    require(n >= 2, (core, terminal))
    beta = core + ((0,) if not terminal else ())
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (core, terminal))
    word = word_from_losses(n, beta)
    signature = descent_signature(word)
    area = sum(core)
    even = sum(position % 2 == 0 for position in signature)
    return {"losses": list(core), "terminal": terminal, "order": n, "word": word,
            "strict_partition": list(partition), "area": area,
            "even_descents": even, "gap": area - even,
            "heavy_count": sum(value >= 2 for value in core),
            "extra_loss": sum(value - 1 for value in core)}


def skeleton_label(signature) -> str:
    cores_part, tau = signature
    pieces = [("T" if terminal else "N") + "(" + ",".join(map(str, core)) + ")"
              for core, terminal in cores_part]
    return "+".join(pieces) + ("+tau" if tau else "")


def fast_skeleton(word: str) -> dict:
    """Canonical skeleton from losses, with no legacy root-filter call."""
    n = len(word) // 2
    beta = losses_from_word(word)
    signature = descent_signature(word)
    even = sum(position % 2 == 0 for position in signature)
    area = sum(beta)
    gap = area - even
    records = []
    free = tau = 0
    for start, run, terminal in positive_loss_runs(beta):
        core = reduce_run(run, terminal)
        free += len(run) - len(core)
        if core == (1,):
            if terminal:
                tau = 1
            else:
                free += 1
            continue
        record = atomic_core_record(core, terminal)
        require(record["gap"] >= 3, (word, start, run, record))
        records.append(record)
    core_area = sum(record["area"] for record in records) + tau
    core_gap = sum(record["gap"] for record in records) + tau
    require(area == core_area + free and gap == core_gap and
            len(records) <= gap // 3 and
            all(not record["terminal"] or record is records[-1] for record in records) and
            (not tau or all(not record["terminal"] for record in records)),
            (word, beta, area, gap, records, free, tau))
    signature_value = (tuple((tuple(record["losses"]), record["terminal"])
                             for record in records), tau)
    return {"nonordinary_cores": records, "ordinary_terminal_tau": tau,
            "free_ordinary_rows": free, "core_area": core_area, "core_gap": core_gap,
            "actual_area": area, "actual_gap": gap, "loss_vector": list(beta),
            "label": skeleton_label(signature_value)}


def histogram_rows(counter) -> list[list[int]]:
    return [[int(key), int(counter[key])] for key in sorted(counter)]


@functools.lru_cache(None)
def positive_compositions(total: int, count: int) -> tuple[tuple[int, ...], ...]:
    require(type(total) is int and type(count) is int and total >= 0 and count >= 0,
            (total, count))
    if count == 0:
        return ((),) if total == 0 else ()
    if total < count:
        return ()
    result = []
    for cuts in itertools.combinations(range(1, total), count - 1):
        points = (0,) + cuts + (total,)
        result.append(tuple(points[index + 1] - points[index] for index in range(count)))
    return tuple(result)


@functools.lru_cache(None)
def residual_vectors(n: int, gap: int) -> tuple[tuple[int, ...], ...]:
    validate_order(n)
    require(type(gap) is int and gap >= 0, gap)
    if gap == 0:
        return ((0,) * n,)
    result = []
    for count in range(1, min(n, gap) + 1):
        for support in itertools.combinations(range(n), count):
            for composition in positive_compositions(gap, count):
                gamma = [0] * n
                for row, value in zip(support, composition):
                    gamma[row] = value
                result.append(tuple(gamma))
    require(len(result) == math.comb(n + gap - 1, gap), (n, gap, len(result)))
    return tuple(result)


def residual_beta(n: int, even_rows, gamma) -> tuple[int, ...]:
    rows = even_rows_from_signature(n, [2 * row + 2 for row in even_rows])
    gamma = validate_beta(n, gamma)
    row_set = set(rows)
    return tuple(int(row in row_set) + gamma[row] for row in range(n))


def ordinary_closure(n: int, even_rows) -> set[int]:
    rows = tuple(even_rows)
    even_rows_from_signature(n, [2 * row + 2 for row in rows])
    return set(rows) | {row + 1 for row in rows if row + 1 < n}


def h_token(n: int, heavy: int) -> set[int]:
    require(type(heavy) is int and 0 <= heavy <= n - 2, (n, heavy))
    return {heavy} | ({heavy + 2} if heavy + 2 < n else set())


def contact_parameters(n: int, heavy_starts, even_rows):
    """Two H heavy blocks, allowed either to touch in one run or to separate."""
    validate_order(n, 4)
    heavy = tuple(heavy_starts)
    rows = even_rows_from_signature(n, [2 * row + 2 for row in even_rows])
    require(len(heavy) == 2 and list(heavy) == sorted(set(heavy)) and
            all(type(row) is int and 0 <= row <= n - 2 for row in heavy) and
            heavy[1] - heavy[0] >= 2, (n, heavy, "not two legal H heavy blocks"))
    forbidden = {row for heavy_row in heavy for row in (heavy_row, heavy_row + 1)}
    require(not set(rows) & forbidden, (n, heavy, rows, "core-adjacent even row"))
    return heavy, rows


def contact_losses(n: int, heavy_starts, even_rows) -> dict[int, int]:
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    losses = {row: 1 for row in rows}
    for heavy_row in heavy:
        losses.update({heavy_row: 2, heavy_row + 1: 1})
    beta = tuple(losses.get(row, 0) for row in range(n))
    require(fitted_partition_from_beta(n, beta) is not None, (n, heavy, rows, beta))
    return losses


def contact_record(n: int, heavy_starts, even_rows) -> dict:
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    closure = ordinary_closure(n, rows)
    tokens = [h_token(n, heavy_row) for heavy_row in heavy]
    zero = closure | tokens[0] | tokens[1]
    signature = signature_from_zero_even(n, zero, rows)
    return {"order": n, "heavy_starts": list(heavy), "even_rows": list(rows),
            "ordinary_closure": sorted(closure),
            "core_tokens": [sorted(token) for token in tokens],
            "zero_rows": sorted(zero), "area": len(rows) + 6,
            "even_descent_count": len(rows), "gap": 6,
            "signature": list(signature)}


def contact_word_by_edits(n: int, heavy_starts, even_rows) -> str:
    losses = contact_losses(n, heavy_starts, even_rows)
    word = corner_word(n, tuple(sorted(losses)))
    for heavy_row in heavy_starts:
        word = replace_en_with_ne(word, heavy_row)
    return word


def contact_member(n: int, heavy_starts, even_rows,
                   check_legacy_root: bool = False,
                   check_skeleton: bool = True) -> dict:
    heavy, rows = contact_parameters(n, heavy_starts, even_rows)
    expected = contact_record(n, heavy, rows)
    losses = contact_losses(n, heavy, rows)
    beta = tuple(losses.get(row, 0) for row in range(n))
    partition = fitted_partition_from_beta(n, beta)
    word = word_from_losses(n, beta)
    signature = descent_signature(word)
    require(sum(beta) == expected["area"] and signature == tuple(expected["signature"]) and
            losses_from_word(word) == beta and
            word == contact_word_by_edits(n, heavy, rows),
            (n, heavy, rows, word, signature, expected))
    if check_skeleton:
        skeleton = fast_skeleton(word)
        require(skeleton["actual_gap"] == 6 and skeleton["label"] in CONTACT_LABELS,
                (n, heavy, rows, word, skeleton["label"]))
    if check_legacy_root:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word,
                (n, heavy, rows, word, partition))
    return {"order": n, "heavy_starts": list(heavy), "even_rows": list(rows),
            "word": word, "area": expected["area"], "zero_rows": expected["zero_rows"],
            "signature": list(signature), "loss_vector": list(beta),
            "strict_partition": list(partition), "legacy_root_checked": check_legacy_root}



BRANCH = "01"
ROUND = 6
DATE = "2026-12-11"
PUBLIC_BASE_COMMIT = "eee958eed7ef3f7eaac50a209b41e2283861bed5"
PREVIOUS_ROUND_COMMIT = "8a5771540b7c74af9d8fa5efda41f765411bebcf"
RUN_DECOMPOSITION_ORDERS = tuple(range(1, 9))
FULL_PERIODIC_GROUP_RANKS = tuple(range(3, 11))
FORMULA_REPLAY_RANKS = (3, 4, 5, 6, 7, 8, 10, 25, 100, 1000)
PERIODIC_GAP = 6
MAX_RUN_LENGTH = 10
MAX_LOSS_VALUE = 7
CONTACT_LABELS = frozenset({
    "N(2,1,2,1)", "T(2,1,2,1)", "N(2,1)+N(2,1)", "N(2,1)+T(2,1)"})


def periodic_parameters(rank: int) -> tuple[int, tuple[int, ...], set[int]]:
    require(type(rank) is int and rank >= 3, rank)
    n = 3 * rank
    rows = tuple(range(0, n, 3))
    closure = set(rows) | {row + 1 for row in rows}
    return n, rows, closure


def run_local_signature(start: int, run, terminal: bool) -> dict:
    """Shift the primitive-component signature by 2*start character positions."""
    require(type(start) is int and start >= 0 and type(terminal) is bool,
            (start, terminal))
    run = tuple(run)
    require(run and all(type(value) is int and value > 0 for value in run), run)
    order = len(run) + int(not terminal)
    beta = run + ((0,) if not terminal else ())
    word = word_from_losses(order, beta)
    signature = descent_signature(word)
    even = {start + position // 2 - 1 for position in signature if position % 2 == 0}
    zero = {start + row for row in range(order) if 2 * row + 1 not in signature}
    return {"start": start, "run": list(run), "terminal": terminal,
            "local_order": order, "local_losses": list(beta), "local_word": word,
            "local_signature": list(signature),
            "even_rows": sorted(even), "zero_rows": sorted(zero)}


def run_signature_decomposition(word: str) -> dict:
    """Rebuild R and Z solely from disjoint run-local primitive words."""
    n = len(word) // 2
    validate_order(n)
    beta = losses_from_word(word)
    signature = descent_signature(word)
    expected_even = set(even_rows_from_signature(n, signature))
    expected_zero = zero_rows_from_signature(n, signature)
    even = set()
    zero = set()
    records = []
    covered = set()
    for start, run, terminal in positive_loss_runs(beta):
        record = run_local_signature(start, run, terminal)
        segment = set(range(start, start + record["local_order"]))
        require(not covered & segment, (word, start, record, covered))
        covered |= segment
        even |= set(record["even_rows"])
        zero |= set(record["zero_rows"])
        records.append(record)
    require(even == expected_even and zero == expected_zero,
            (word, beta, even, expected_even, zero, expected_zero))
    require(signature_from_zero_even(n, zero, sorted(even)) == signature,
            (word, "shifted signature reconstruction"))
    return {"order": n, "word": word, "loss_vector": list(beta),
            "even_rows": sorted(even), "zero_rows": sorted(zero),
            "covered_rows": sorted(covered), "runs": records}


def run_decomposition_census(n: int) -> dict:
    validate_order(n)
    count = run_count = 0
    for word in ballot_words(n):
        record = run_signature_decomposition(word)
        count += 1
        run_count += len(record["runs"])
    require(count == math.comb(2 * n, n), (n, count))
    return {"order": n, "actual_path_count": count,
            "run_local_signature_reconstructions": count,
            "positive_loss_run_count": run_count,
            "even_or_zero_row_mismatches": 0,
            "all_shifted_local_signatures_matched": True}


def periodic_tile_table() -> dict:
    """Exhaust the arbitrary-rank finite run problem inside the proved bounds."""
    tiles = []
    tested = fitted = 0
    for phase in range(3):
        for length in range(1, MAX_RUN_LENGTH + 1):
            for terminal in (False, True):
                if terminal and (phase + length - 1) % 3 != 2:
                    continue
                if not terminal and (phase + length) % 3 == 0:
                    continue
                base = tuple(int((phase + row) % 3 == 0) for row in range(length))
                for mass in range(PERIODIC_GAP + 1):
                    for gamma in residual_vectors(length, mass):
                        if any(base[row] == 0 and gamma[row] == 0
                               for row in range(length)):
                            continue
                        beta = tuple(base[row] + gamma[row] for row in range(length))
                        require(max(beta) <= MAX_LOSS_VALUE, (phase, beta))
                        tested += 1
                        local_order = length + int(not terminal)
                        local_beta = beta + ((0,) if not terminal else ())
                        if fitted_partition_from_beta(local_order, local_beta) is None:
                            continue
                        fitted += 1
                        record = run_local_signature(0, beta, terminal)
                        even = set(record["even_rows"])
                        mandatory = {row for row, value in enumerate(base) if value}
                        if even != mandatory:
                            continue
                        zero = set(record["zero_rows"])
                        closure = even | {row + 1 for row in even}
                        tiles.append({
                            "phase": phase, "run": list(beta), "terminal": terminal,
                            "mass": mass, "gamma": list(gamma),
                            "even_rows": sorted(even), "zero_rows": sorted(zero),
                            "external_zero_rows": sorted(zero - closure),
                            "start_legal": phase != 1,
                            "exact_target_tile": zero == closure,
                            "local_word": record["local_word"],
                            "local_order": local_order,
                        })
    expected_all = {
        (0, (1,), False), (0, (1, 2, 1), True), (0, (1, 3, 1), True),
        (0, (1, 2, 1, 1), False), (0, (1, 2, 1, 1, 2, 1), True),
        (0, (1, 2, 1, 1, 2, 1, 1), False),
        (1, (2, 1), True), (1, (3, 1), True), (1, (2, 1, 1), False),
        (1, (2, 1, 1, 2, 1), True), (1, (2, 1, 1, 2, 1, 1), False),
        (2, (1,), True), (2, (3, 2, 1), False), (2, (3, 2, 1, 1), True),
    }
    actual_all = {(row["phase"], tuple(row["run"]), row["terminal"]) for row in tiles}
    require(actual_all == expected_all and len(tiles) == 14, (actual_all, expected_all))
    legal = [row for row in tiles if row["start_legal"]]
    exact = [row for row in legal if row["exact_target_tile"]]
    require(len(legal) == 9 and len(exact) == 5, (len(legal), len(exact)))
    positive_masses = sorted({row["mass"] for row in legal if row["mass"]})
    mass_combinations = []
    for count in range(1, PERIODIC_GAP + 1):
        for parts in itertools.combinations_with_replacement(positive_masses, count):
            if sum(parts) == PERIODIC_GAP and parts.count(1) <= 1:
                mass_combinations.append(list(parts))
    mass_combinations.sort(key=lambda parts: (max(parts), parts))
    require(mass_combinations == [[3, 3], [1, 5], [6]], mass_combinations)
    return {"proved_bounds": {"maximum_even_rows_per_run": 4,
                               "maximum_non_even_positive_rows_per_run": 6,
                               "maximum_positive_run_length": 10,
                               "maximum_loss_value": 7},
            "tested_candidate_count": tested, "fitted_local_candidate_count": fitted,
            "all_even_preserving_tiles": tiles,
            "start_legal_tile_count": len(legal),
            "start_legal_tile_shapes": [[row["phase"], row["run"], row["terminal"],
                                          row["mass"], row["external_zero_rows"]]
                                         for row in legal],
            "exact_target_tile_count": len(exact),
            "exact_target_tile_shapes": [[row["phase"], row["run"], row["terminal"],
                                           row["mass"]] for row in exact],
            "positive_tile_masses": positive_masses,
            "mass_six_assemblies_with_at_most_one_terminal_tau": mass_combinations,
            "phase_one_start_rows_excluded_by_preceding_periodic_even_row": True,
            "only_H_pair_or_Q_plus_terminal_assemblies": True}


def h_residual(rank: int, heavy_starts) -> tuple[int, ...]:
    n, rows, _ = periodic_parameters(rank)
    heavy = tuple(heavy_starts)
    candidates = tuple(range(1, n, 3))
    require(len(heavy) == 2 and list(heavy) == sorted(set(heavy)) and
            all(row in candidates for row in heavy), (rank, heavy))
    gamma = [0] * n
    for row in heavy:
        gamma[row] = 2
        gamma[row + 1] = 1
    require(sum(gamma) == 6 and not set(rows) & {row for h in heavy for row in (h, h + 1)},
            (rank, heavy))
    return tuple(gamma)


def q_residual(rank: int, heavy: int) -> tuple[int, ...]:
    n, _, _ = periodic_parameters(rank)
    require(heavy in range(2, n - 2, 3), (rank, heavy))
    gamma = [0] * n
    gamma[heavy] = 3
    gamma[heavy + 1] = 1
    gamma[heavy + 2] = 1
    gamma[n - 1] = 1
    require(sum(gamma) == 6, (rank, heavy, gamma))
    return tuple(gamma)


def predicted_periodic_readings(rank: int):
    n, _, _ = periodic_parameters(rank)
    for pair in itertools.combinations(range(1, n, 3), 2):
        yield "H", pair, h_residual(rank, pair)
    for heavy in range(2, n - 2, 3):
        yield "Q", heavy, q_residual(rank, heavy)


def periodic_member(rank: int, kind: str, parameters,
                    check_legacy_root: bool = False) -> dict:
    n, rows, closure = periodic_parameters(rank)
    if kind == "H":
        pair = tuple(parameters)
        gamma = h_residual(rank, pair)
        expected_zero = set(closure)
    else:
        require(kind == "Q", (rank, kind, parameters))
        heavy = parameters
        gamma = q_residual(rank, heavy)
        expected_zero = set(closure) | {heavy, heavy + 3, n - 1}
    beta = residual_beta(n, rows, gamma)
    partition = fitted_partition_from_beta(n, beta)
    require(partition is not None, (rank, kind, parameters, beta))
    word = word_from_losses(n, beta)
    signature = descent_signature(word)
    require(even_rows_from_signature(n, signature) == rows and
            zero_rows_from_signature(n, signature) == expected_zero and
            losses_from_word(word) == beta and sum(beta) == rank + 6,
            (rank, kind, parameters, word, signature))
    skeleton = fast_skeleton(word)
    require(skeleton["actual_gap"] == 6, (rank, kind, parameters, skeleton))
    if kind == "H":
        contact = contact_member(n, pair, rows, check_legacy_root, True)
        require(contact["word"] == word and skeleton["label"] in CONTACT_LABELS,
                (rank, pair, word, contact, skeleton))
    else:
        expected_label = "T(3,2,1,1)" if parameters == n - 4 else "N(3,2,1)+tau"
        require(skeleton["label"] == expected_label,
                (rank, parameters, skeleton["label"], expected_label))
    if check_legacy_root:
        require(root_filter_partition(n, word) == partition and
                path_from_partition(n, partition) == word,
                (rank, kind, parameters, "legacy root inverse"))
    return {"rank": rank, "order": n, "kind": kind,
            "parameters": list(pair) if kind == "H" else parameters,
            "residual_losses": list(gamma), "loss_vector": list(beta),
            "word": word, "area": rank + 6, "even_rows": list(rows),
            "zero_rows": sorted(expected_zero), "signature": list(signature),
            "skeleton": skeleton["label"], "strict_partition": list(partition),
            "legacy_root_checked": check_legacy_root}


def periodic_r_group(rank: int, include_words: bool = False,
                     check_legacy_root: bool = False) -> dict:
    n, rows, closure = periodic_parameters(rank)
    members = [periodic_member(rank, kind, parameters, check_legacy_root)
               for kind, parameters, _ in predicted_periodic_readings(rank)]
    expected_size = math.comb(rank, 2) + rank - 1
    require(len(members) == expected_size and
            len({member["word"] for member in members}) == expected_size and
            len({tuple(member["residual_losses"]) for member in members}) == expected_size,
            (rank, len(members), expected_size))
    groups = collections.defaultdict(list)
    for member in members:
        groups[(member["area"], tuple(member["signature"]))].append(member)
    h_signatures = {tuple(member["signature"]) for member in members if member["kind"] == "H"}
    q_members = [member for member in members if member["kind"] == "Q"]
    require(len(h_signatures) == 1 and len(groups) == rank and
            len(q_members) == rank - 1 and
            len({tuple(member["signature"]) for member in q_members}) == rank - 1 and
            all(tuple(member["signature"]) not in h_signatures for member in q_members),
            (rank, h_signatures, groups))
    target_signature = next(iter(h_signatures))
    target = groups[(rank + 6, target_signature)]
    require(len(target) == math.comb(rank, 2) and
            all(member["kind"] == "H" for member in target) and
            all(len(groups[(member["area"], tuple(member["signature"]))]) == 1
                for member in q_members), (rank, target, q_members))
    key_rows = []
    for (area, signature), group in sorted(groups.items()):
        kinds = collections.Counter(member["kind"] for member in group)
        row = {"area": area, "signature": list(signature), "fiber_size": len(group),
               "kind_histogram": [[kind, kinds[kind]] for kind in sorted(kinds)],
               "is_periodic_target_key": tuple(signature) == target_signature}
        if include_words:
            row["words"] = [member["word"] for member in group]
            row["skeletons"] = [member["skeleton"] for member in group]
        key_rows.append(row)
    return {"rank": rank, "order": n, "area": rank + 6,
            "even_rows": list(rows), "ordinary_closure": sorted(closure),
            "predicted_and_constructed_word_count": expected_size,
            "complete_actual_key_count": len(groups),
            "target_signature": list(target_signature),
            "target_complete_unrestricted_fiber_size": len(target),
            "target_formula": "binomial(rank,2)",
            "exceptional_Q_singleton_key_count": rank - 1,
            "all_exceptional_Q_keys_avoid_target": True,
            "key_rows": key_rows,
            "arbitrary_rank_tile_classification_applies": True}


def actual_periodic_group_audit(rank: int) -> dict:
    """Finite full residual audit, separate from the arbitrary-rank tile proof."""
    n, rows, closure = periodic_parameters(rank)
    predicted = {gamma: (kind, parameters)
                 for kind, parameters, gamma in predicted_periodic_readings(rank)}
    expected = periodic_r_group(rank, False, False)
    fitted = 0
    actual = {}
    for gamma in residual_vectors(n, 6):
        beta = residual_beta(n, rows, gamma)
        if fitted_partition_from_beta(n, beta) is None:
            continue
        fitted += 1
        word = word_from_losses(n, beta)
        signature = descent_signature(word)
        if even_rows_from_signature(n, signature) != rows:
            continue
        require(gamma in predicted, (rank, gamma, word, signature, "unexpected residual"))
        actual[gamma] = (word, signature)
    require(set(actual) == set(predicted), (rank, set(actual) ^ set(predicted)))
    groups = collections.defaultdict(list)
    for gamma, (word, signature) in actual.items():
        kind, parameters = predicted[gamma]
        member = periodic_member(rank, kind, parameters, False)
        require(member["word"] == word and tuple(member["signature"]) == signature,
                (rank, kind, parameters, member, word, signature))
        groups[tuple(signature)].append(member)
    target_signature = tuple(expected["target_signature"])
    require(len(groups) == rank and len(groups[target_signature]) == math.comb(rank, 2) and
            sum(len(group) for group in groups.values()) == len(predicted) and
            all(member["kind"] == "H" for member in groups[target_signature]),
            (rank, groups, expected))
    return {"rank": rank, "order": n,
            "residual_candidate_count": len(residual_vectors(n, 6)),
            "fitted_residual_candidate_count": fitted,
            "even_rows_preserving_word_count": len(actual),
            "predicted_even_rows_preserving_word_count": len(predicted),
            "complete_actual_key_count": len(groups),
            "target_complete_unrestricted_fiber_size": len(groups[target_signature]),
            "exceptional_Q_singleton_key_count": rank - 1,
            "unexpected_or_missing_residual_members": 0,
            "whole_periodic_R_group_matched": True,
            "finite_audit_not_used_as_arbitrary_rank_proof": True}


def periodic_formula_replay(rank: int) -> dict:
    n, _, _ = periodic_parameters(rank)
    h_member = periodic_member(rank, "H", (1, 4), False)
    q_member = periodic_member(rank, "Q", 2, False)
    require(h_member["signature"] != q_member["signature"] and
            set(h_member["zero_rows"]) != set(q_member["zero_rows"]),
            (rank, h_member, q_member))
    return {"rank": rank, "order": n, "area": rank + 6,
            "H_candidate_start_count": rank,
            "H_pair_count": math.comb(rank, 2),
            "Q_singleton_key_count": rank - 1,
            "whole_R_group_word_count": math.comb(rank, 2) + rank - 1,
            "whole_R_group_key_count": rank,
            "target_complete_unrestricted_fiber_size": math.comb(rank, 2),
            "complete_group_readings_enumerated": rank in FULL_PERIODIC_GROUP_RANKS,
            "representative_check_level": "linear_loss_area_signature_skeleton_checked",
            "H_representative_word_sha256": hashlib.sha256(h_member["word"].encode()).hexdigest(),
            "Q_representative_word_sha256": hashlib.sha256(q_member["word"].encode()).hexdigest(),
            "Q_representative_has_extra_zero_rows": True,
            "arbitrary_rank_unrestricted_target_uniqueness": True}


def selected_examples() -> dict:
    rank3 = periodic_r_group(3, True, True)
    rank6 = periodic_r_group(6, False, False)
    require(rank3["predicted_and_constructed_word_count"] == 5 and
            rank3["complete_actual_key_count"] == 3 and
            rank3["target_complete_unrestricted_fiber_size"] == 3 and
            rank6["target_complete_unrestricted_fiber_size"] == 15,
            (rank3, rank6))
    return {"rank_three_complete_R_group_with_words": rank3,
            "rank_six_complete_R_group_summary": rank6,
            "rank_three_is_smallest_nontrivial_periodic_group": True}


def arbitrary_order_theorems() -> list[dict]:
    return [
        {"id": "B01-T034", "name": "run-local shifted signature calculus",
         "statement": "Each positive-loss run has a local primitive word, terminal type and start row. Global R and Z are exactly the disjoint unions of its shifted local even and zero rows; neutral rows outside run segments contribute neither."},
        {"id": "B01-T035", "name": "periodic run bound and nine-tile theorem",
         "statement": "For R={0,3,...,3r-3} and residual mass six, a run with m mandatory even rows has 2(m-1)<=6, hence length<=10 and values<=7. Exhausting the resulting local signatures gives fourteen even-preserving tiles, nine after the start-phase exclusion, and only mass assemblies 3+3, 1+5, or 6 with at most one terminal tau."},
        {"id": "B01-T036", "name": "complete periodic R-group",
         "statement": "For every r>=3, the entire R-group consists of C(r,2) H-pair words sharing Z=B(R), plus one Q word for each h=2,5,...,3r-4 with Z=B(R) union {h,h+3,n-1}. Thus it has C(r,2)+(r-1) words in exactly r keys; every Q key is a singleton."},
        {"id": "B01-T037", "name": "arbitrary-rank unrestricted periodic uniqueness",
         "statement": "The unrestricted actual fiber of the period-three target key is exactly the contact four-skeleton family and has C(r,2) members for every r>=3. The Q words preserve R but their additional zero rows exclude them from this key."},
    ]


def build_analysis() -> dict:
    tile_table = periodic_tile_table()
    decomposition = [run_decomposition_census(n) for n in RUN_DECOMPOSITION_ORDERS]
    full_groups = [actual_periodic_group_audit(rank) for rank in FULL_PERIODIC_GROUP_RANKS]
    formula = [periodic_formula_replay(rank) for rank in FORMULA_REPLAY_RANKS]
    return {
        "metadata": {
            "branch": BRANCH, "round": ROUND, "date": DATE,
            "title": "periodic run tiles and arbitrary-rank unrestricted uniqueness",
            "public_base_commit": PUBLIC_BASE_COMMIT,
            "previous_round_commit": PREVIOUS_ROUND_COMMIT,
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "root_readme_modified": False, "main_registry_modified": False,
            "full_repository_tests_run": False, "cloud_operations_performed": False,
            "next_round_started": False,
            "run_local_signature_calculus_classified": True,
            "periodic_run_tile_classification_proved": True,
            "whole_periodic_R_group_classified": True,
            "arbitrary_rank_unrestricted_periodic_contact_only": True,
            "all_gap_six_cross_order_maximum_classified": False,
            "arbitrary_gap_closed_form_multiplicities_classified": False,
            "original_problem_solved": False,
        },
        "arbitrary_order_theorems": arbitrary_order_theorems(),
        "periodic_tile_classification": tile_table,
        "finite_run_decomposition_census": decomposition,
        "finite_complete_periodic_R_group_audits": full_groups,
        "periodic_formula_replays": formula,
        "selected_examples": selected_examples(),
        "evidence_summary": {
            "run_decomposition_orders": list(RUN_DECOMPOSITION_ORDERS),
            "run_decomposition_path_count": sum(row["actual_path_count"] for row in decomposition),
            "run_local_signature_reconstructions": sum(row["run_local_signature_reconstructions"]
                                                        for row in decomposition),
            "even_or_zero_row_mismatches": sum(row["even_or_zero_row_mismatches"]
                                                for row in decomposition),
            "all_even_preserving_tile_count": len(tile_table["all_even_preserving_tiles"]),
            "start_legal_tile_count": tile_table["start_legal_tile_count"],
            "exact_target_tile_count": tile_table["exact_target_tile_count"],
            "full_periodic_group_ranks": list(FULL_PERIODIC_GROUP_RANKS),
            "full_periodic_group_fitted_candidate_count": sum(
                row["fitted_residual_candidate_count"] for row in full_groups),
            "full_periodic_group_even_rows_preserving_words": sum(
                row["even_rows_preserving_word_count"] for row in full_groups),
            "full_periodic_group_actual_keys": sum(row["complete_actual_key_count"]
                                                    for row in full_groups),
            "unexpected_or_missing_residual_members": sum(
                row["unexpected_or_missing_residual_members"] for row in full_groups),
            "finite_unrestricted_target_sizes": [row["target_complete_unrestricted_fiber_size"]
                                                   for row in full_groups],
            "formula_replay_ranks": list(FORMULA_REPLAY_RANKS),
            "finite_audits_are_not_the_arbitrary_rank_proof": True,
        },
        "scope_boundary": "the arbitrary-rank theorem classifies every actual word with the period-three even-row system and proves unrestricted uniqueness of the target key. It does not classify arbitrary R-systems, does not give the all-gap-six cross-order maximum or arbitrary-gap closed-form multiplicities, and does not construct a natural area partner or solve the original problem",
    }



def main() -> None:
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
