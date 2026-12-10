"""Read-only standard-library replay of the Round 206 formal witness.

No project module or repository file is imported or read.  The seven source words,
strict partitions, local swaps, every reachable generalized padding, all actual
word-level edge replays, symbolic separation tables and improved bounds are rebuilt
independently.  Normal and optimized runs emit identical canonical bytes.
"""
from __future__ import annotations
import collections
import functools
import hashlib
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

def validate_order_at_least(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))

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
    validate_order_at_least(n)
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
    for r, part in enumerate(mu):
        require(all((r, r + offset) in shifted for offset in range(part)), mu)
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
    validate_order_at_least(n)
    return tuple(range(2 * n - 1, 0, -2))

def strict_losses(n: int, word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    partition = root_filter_partition(n, word)
    delta = staircase(n)
    losses = tuple(delta[row] - (partition[row] if row < len(partition) else 0)
                   for row in range(n))
    require(sum(losses) == independent_area(word), (n, word, partition, losses))
    return partition, losses

def augmented_loss_word(n: int, word: str, row: int) -> tuple[str | None, str]:
    partition, _ = strict_losses(n, word)
    require(0 <= row < n, (n, row))
    if row >= len(partition) or partition[row] == 0:
        return None, "empty_staircase_part"
    candidate = list(partition)
    candidate[row] -= 1
    if candidate[row] < 0:
        return None, "negative_part"
    while candidate and candidate[-1] == 0:
        candidate.pop()
    if not candidate:
        return None, "empty_partition"
    if any(value <= 0 for value in candidate):
        return None, "internal_zero_part"
    if any(candidate[i] <= candidate[i + 1] for i in range(len(candidate) - 1)):
        return None, "strict_decrease"
    try:
        target = path_from_partition(n, tuple(candidate))
    except VerificationError as error:
        return None, "strict_inverse_" + str(error.args[0])
    require(independent_area(target) == independent_area(word) + 1,
            (n, word, row, target))
    return target, "legal"

WORD_REPLAY_ORDERS = tuple(range(14, 21))
SIGNATURE_REPLAY_MAX_K = 12
HIGH_ORDER_CASES = (
    (50, (10, 11, 12, 13, 20, 25)),
    (1000, (10, 11, 12, 13, 25, 100)),
)
BASE_SOURCE_WORDS = (
    ("pair_03_06", "sk15", "NENENNENNEENENNEEENENENENN"),
    ("pair_03_08", "sk17", "NENENNENNEENEENENNNEEENENN"),
    ("pair_03_10", "satellite_singleton", "NENENNENNEENEENENENENNNEEN"),
    ("pair_06_08", "sk17", "NENENNEENENNENNEENNEEENENN"),
    ("pair_06_10", "sk17", "NENENNEENENNENNEEENENNNEEN"),
    ("pair_08_10", "sk17", "NENENNEENENNEENENNNEENNEEN"),
    ("terminal_triple_08_09_10", "sk15", "NENENNEENENNEENENNNENENEEE"),
)
EXPECTED_KEY_SIZES = {"sk15": 2, "sk17": 4, "satellite_singleton": 1}
EXPECTED_BASE_SIGNATURES = {
    "sk15": (1, 3, 6, 9, 12, 15, 19, 21, 23),
    "sk17": (1, 3, 6, 9, 12, 15, 19, 23),
    "satellite_singleton": (1, 3, 6, 9, 12, 15, 17, 19, 23),
}
ROUND205_TARGET_BASE_SIGNATURES = (
    (1, 3, 6, 8, 12, 15, 19, 21, 23),
    (1, 3, 6, 8, 12, 15, 19, 23),
    (1, 3, 6, 9, 11, 15, 17, 19, 23),
    (1, 3, 6, 9, 11, 15, 19, 21, 23),
    (1, 3, 6, 9, 11, 15, 19, 23),
    (1, 3, 6, 9, 12, 14, 17, 19, 23),
    (1, 3, 6, 9, 12, 14, 19, 21, 23),
    (1, 3, 6, 9, 12, 14, 19, 23),
    (1, 3, 6, 9, 12, 15, 17, 19, 23),
    (1, 3, 6, 9, 12, 15, 17, 19, 23, 25),
    (1, 3, 6, 9, 12, 15, 17, 20, 23),
    (1, 3, 6, 9, 12, 15, 18, 21, 23),
    (1, 3, 6, 9, 12, 15, 18, 23),
    (1, 3, 6, 9, 12, 15, 19, 21, 23),
    (1, 3, 6, 9, 12, 15, 19, 21, 24),
    (1, 3, 6, 9, 12, 15, 19, 23, 25),
    (1, 3, 6, 9, 12, 15, 19, 24),
    (1, 3, 6, 9, 12, 15, 20, 23),
    (1, 3, 6, 9, 12, 16, 19, 21, 23),
    (1, 3, 6, 9, 12, 16, 19, 23),
    (1, 3, 6, 9, 13, 15, 19, 21, 23),
    (1, 3, 6, 9, 13, 15, 19, 23),
    (1, 3, 6, 10, 12, 15, 19, 21, 23),
    (1, 3, 6, 10, 12, 15, 19, 23),
    (1, 3, 7, 9, 12, 15, 17, 19, 23),
    (1, 3, 7, 9, 12, 15, 19, 21, 23),
    (1, 3, 7, 9, 12, 15, 19, 23),
    (1, 4, 6, 9, 12, 15, 17, 19, 23),
    (1, 4, 6, 9, 12, 15, 19, 21, 23),
    (1, 4, 6, 9, 12, 15, 19, 23),
    (2, 6, 9, 12, 15, 17, 19, 23),
    (2, 6, 9, 12, 15, 19, 21, 23),
    (2, 6, 9, 12, 15, 19, 23),
)
EXTRA_ACTUAL_WORDS_205 = (
    "NENENNEENENENNNEEENENNNENN",
    "NENENNEENENENNNEENNEENNEEE",
    "NENENNENNEEENENENNNEENNEEE",
)
OLD_C2_FAMILIES = (
    ("terminal_compression_output", 7, (22,), (6, 12, 22)),
    ("terminal_compression_near_seed", 6, (22,), (12, 22)),
    ("terminal_compression_far_seed", 7, (22,), (12, 22)),
)


def safe_binomial(n: int, r: int) -> int:
    return math.comb(n, r) if type(n) is int and type(r) is int and n >= 0 and 0 <= r <= n else 0


def sha(value: object) -> str:
    if type(value) is str:
        return hashlib.sha256(value.encode("ascii")).hexdigest()
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def validate_k_m(k: int, m: int) -> None:
    require(type(k) is int and k >= 0 and type(m) is int and m >= 0, (k, m))


def nonadjacent(rows: tuple[int, ...]) -> bool:
    return list(rows) == sorted(set(rows)) and all(b - a >= 2 for a, b in zip(rows, rows[1:]))


def target_padding_choices(k: int, m: int) -> list[tuple[int, ...]]:
    validate_k_m(k, m)
    return [choice for choice in itertools.combinations(range(max(0, k - 1)), m)
            if nonadjacent(choice)]


def generalized_word(n: int, base_word: str, G: tuple[int, ...]) -> str:
    """Swap disjoint zero-based EN blocks (2g+1,2g+2), in any order."""
    k = n - 13
    require(type(n) is int and n >= 13 and type(base_word) is str and len(base_word) == 26,
            (n, base_word))
    require(type(G) is tuple and list(G) == sorted(set(G)) and
            all(type(g) is int and 0 <= g < k for g in G), (n, G))
    word = list("NE" * k + base_word)
    for g in G:
        require("".join(word[2 * g + 1:2 * g + 3]) == "EN", (n, G, g))
        word[2 * g + 1], word[2 * g + 2] = "N", "E"
    return "".join(word)


def generalized_partition(n: int, base_partition: tuple[int, ...], G: tuple[int, ...]) -> tuple[int, ...]:
    """Suspension prepends 2n-1,...,27; subtract one at each row in G."""
    k = n - 13
    require(type(n) is int and n >= 13 and list(G) == sorted(set(G)) and
            all(type(g) is int and 0 <= g < k for g in G), (n, G))
    suspended = list(tuple(range(2 * n - 1, 26, -2)) + tuple(base_partition))
    require(len(suspended) >= k and suspended[:k] == list(range(2 * n - 1, 26, -2)), n)
    for g in G:
        suspended[g] -= 1
    while suspended and suspended[-1] == 0:
        suspended.pop()
    result = tuple(suspended)
    require(result and all(value > 0 for value in result) and
            all(result[i] > result[i + 1] for i in range(len(result) - 1)), (n, G, result))
    return result


def generalized_signature(k: int, base_signature: tuple[int, ...], G: tuple[int, ...]) -> tuple[int, ...]:
    require(type(k) is int and k >= 0 and list(G) == sorted(set(G)) and
            all(type(g) is int and 0 <= g < k for g in G), (k, G))
    result = {2 * row + 1 for row in range(k)} | {2 * k + int(x) for x in base_signature}
    for g in G:
        result.difference_update((2 * g + 1, 2 * g + 3))
        result.add(2 * g + 2)
    return tuple(sorted(result))


def low_even_rows(k: int, signature: tuple[int, ...]) -> tuple[int, ...]:
    return tuple((position - 2) // 2 for position in signature
                 if position % 2 == 0 and 2 <= position <= 2 * k)


def reachable_units(k: int, m: int) -> list[dict]:
    """Group all (F,r) by G and impose the exhaustive old/A/B/C split."""
    validate_k_m(k, m)
    grouped = collections.defaultdict(list)
    for F in target_padding_choices(k, m):
        for r in range(k):
            if r not in F:
                grouped[tuple(sorted(F + (r,)))].append((F, r))
    units = []
    for G in sorted(grouped):
        representations = sorted(grouped[G])
        adjacent_starts = [g for g in G if g + 1 in G]
        is_old = max(G, default=-1) <= k - 2 and nonadjacent(G)
        if is_old:
            category = "old"
            require(len(representations) == m + 1, (k, m, G, representations))
        elif (k - 1 in G and any(r == k - 1 for F, r in representations)):
            category = "C"
            require(len(representations) == 1 and representations[0][1] == k - 1,
                    (k, m, G, representations))
        elif max(G) <= k - 2 and len(adjacent_starts) == 1:
            category = "A"
            require(len(representations) == 2, (k, m, G, representations))
        elif (max(G) <= k - 2 and len(adjacent_starts) == 2 and
              adjacent_starts[1] == adjacent_starts[0] + 1):
            category = "B"
            require(len(representations) == 1 and
                    representations[0][1] == adjacent_starts[0] + 1,
                    (k, m, G, representations))
        else:
            raise VerificationError(("unclassified reachable G", k, m, G, representations))
        units.append({"G": G, "representations": representations, "category": category,
                      "representation_count": len(representations)})
    return units


def class_formula(k: int, m: int) -> dict[str, int]:
    validate_k_m(k, m)
    d = k - m
    A = m * safe_binomial(d - 1, m)
    B = (m - 1) * safe_binomial(d - 1, m - 1)
    C = (1 if k > 0 else 0) * safe_binomial(d, m)
    return {"v": safe_binomial(d, m), "w": safe_binomial(d - 1, m + 1),
            "A": A, "B": B, "C": C, "N": A + B + C, "d": d}


def new_cell_count(n: int, area: int) -> int:
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1, (n, area))
    if area < 10:
        return 0
    return class_formula(n - 13, area - 10)["N"] if n >= 13 else 0


@functools.lru_cache(maxsize=1)
def base_source_system() -> dict:
    members = []
    for member_code, key_code, word in BASE_SOURCE_WORDS:
        actual = path_record(word)
        partition = root_filter_partition(13, word)
        require(actual["area"] == 9 and path_from_partition(13, partition) == word, member_code)
        signature = tuple(actual["descent_positions"])
        require(signature == EXPECTED_BASE_SIGNATURES[key_code], (member_code, signature))
        members.append({"member_code": member_code, "key_code": key_code, "word": word,
                        "area": 9, "descent_positions": list(signature),
                        "strict_partition": list(partition)})
    groups = []
    for key_code in ("sk15", "sk17", "satellite_singleton"):
        these = [row for row in members if row["key_code"] == key_code]
        require(len(these) == EXPECTED_KEY_SIZES[key_code], key_code)
        groups.append({"key_code": key_code, "constructed_word_count": len(these),
                       "descent_positions": list(EXPECTED_BASE_SIGNATURES[key_code]),
                       "member_codes": [row["member_code"] for row in these]})
    return {"order": 13, "area": 9, "members": members, "key_groups": groups,
            "source_word_count": 7, "source_key_count": 3}


def normalized_new_invariants(k: int, m: int, signature: tuple[int, ...]) -> dict:
    """Normalize at target area 10+m, equivalently source padding size m+1."""
    odd = sum(position % 2 for position in signature)
    even = [position for position in signature if position % 2 == 0]
    return {"odd_constant_O": odd - k + 2 * (m + 1),
            "even_constant_C": len(even) - (m + 1),
            "high_tail_above_14": [position - 2 * k for position in even
                                   if position > 2 * k + 14]}


def low_row_replay(k: int, m: int, word_level: bool = False) -> dict:
    """Replay every reachable G at one (k,m); optional actual word and inverse checks."""
    validate_k_m(k, m)
    n = k + 13
    units = reachable_units(k, m)
    formula = class_formula(k, m)
    counts = collections.Counter(row["category"] for row in units)
    require((len(target_padding_choices(k, m)), counts["old"], counts["A"],
             counts["B"], counts["C"]) ==
            (formula["v"], formula["w"], formula["A"], formula["B"], formula["C"]),
            (k, m, counts, formula))
    require(sum(row["representation_count"] for row in units) == formula["d"] * formula["v"] and
            formula["d"] * formula["v"] ==
            (m + 1) * formula["w"] + 2 * formula["A"] + formula["B"] + formula["C"],
            (k, m, formula))
    base = base_source_system()
    key_signatures = {row["key_code"]: tuple(row["descent_positions"])
                      for row in base["key_groups"]}
    unit_ledger = []
    all_signatures = set()
    new_signatures = set()
    old_signatures = set()
    all_words = set()
    new_words = set()
    old_words = set()
    strict_inverse_count = 0
    actual_edge_replay_count = 0
    for unit in units:
        G = unit["G"]
        category = unit["category"]
        signature_by_key = {key: generalized_signature(k, sig, G)
                            for key, sig in key_signatures.items()}
        require(len(set(signature_by_key.values())) == 3, (k, m, G, signature_by_key))
        require(all(low_even_rows(k, sig) == G for sig in signature_by_key.values()),
                (k, m, G, signature_by_key))
        tails = [tuple(position - 2 * k for position in sig if position > 2 * k + 3)
                 for sig in signature_by_key.values()]
        require(len(set(tails)) == 3, (k, m, G, tails))
        for signature in signature_by_key.values():
            invariant = normalized_new_invariants(k, m, signature)
            require(invariant["even_constant_C"] == 2 and
                    invariant["high_tail_above_14"] == [] and
                    6 <= invariant["odd_constant_O"] <= 9,
                    (k, m, G, signature, invariant))
        ledger = {"G": list(G), "category": category,
                  "representations": [[list(F), r] for F, r in unit["representations"]],
                  "signature_sha256_by_key": {key: sha(sig) for key, sig in signature_by_key.items()}}
        target_words = {}
        if word_level:
            for member in base["members"]:
                target = generalized_word(n, member["word"], G)
                partition = generalized_partition(n, tuple(member["strict_partition"]), G)
                require(root_filter_partition(n, target) == partition and
                        path_from_partition(n, partition) == target,
                        (n, m, G, member["member_code"], partition))
                actual = path_record(target)
                require(actual["area"] == 10 + m and
                        tuple(actual["descent_positions"]) == signature_by_key[member["key_code"]],
                        (n, m, G, member["member_code"], actual))
                strict_inverse_count += 1
                for F, r in unit["representations"]:
                    source = generalized_word(n, member["word"], F)
                    augmented, reason = augmented_loss_word(n, source, r)
                    require(reason == "legal" and augmented == target,
                            (n, m, G, F, r, member["member_code"], reason))
                    actual_edge_replay_count += 1
                target_words[member["member_code"]] = target
            grouped_sizes = collections.Counter()
            for member in base["members"]:
                grouped_sizes[member["key_code"]] += 1
            require(dict(grouped_sizes) == EXPECTED_KEY_SIZES and
                    len(set(target_words.values())) == 7, (n, m, G, target_words))
            ledger["target_word_sha256_by_member"] = {
                member: sha(word) for member, word in sorted(target_words.items())}
            word_set = set(target_words.values())
            all_words.update(word_set)
            (old_words if category == "old" else new_words).update(word_set)
        all_signatures.update(signature_by_key.values())
        (old_signatures if category == "old" else new_signatures).update(signature_by_key.values())
        unit_ledger.append(ledger)
    require(len(all_signatures) == 3 * len(units) and
            len(new_signatures) == 3 * formula["N"] and
            len(old_signatures) == 3 * formula["w"] and
            new_signatures.isdisjoint(old_signatures), (k, m, formula))
    target_205 = set()
    extra_205 = set()
    for F in target_padding_choices(k, m):
        lifted = {generalized_signature(k, sig, F) for sig in ROUND205_TARGET_BASE_SIGNATURES}
        require(len(lifted) == 33 and all(low_even_rows(k, sig) == F for sig in lifted), (k, m, F))
        target_205.update(lifted)
        extra_205.update(generalized_word(n, word, F) for word in EXTRA_ACTUAL_WORDS_205)
    require(len(target_205) == 33 * formula["v"] and
            all_signatures.isdisjoint(target_205), (k, m, formula))
    if word_level:
        require(len(all_words) == 7 * len(units) and len(new_words) == 7 * formula["N"] and
                len(old_words) == 7 * formula["w"] and new_words.isdisjoint(old_words) and
                len(extra_205) == 3 * formula["v"] and all_words.isdisjoint(extra_205),
                (k, m, formula))
        require(actual_edge_replay_count == 7 * formula["d"] * formula["v"] and
                strict_inverse_count == 7 * len(units),
                (k, m, actual_edge_replay_count, strict_inverse_count))
    return {"order": n, "shift_k": k, "target_padding_size": m,
            "source_area": 9 + m, "target_area": 10 + m, **formula,
            "reachable_G_count": len(units), "ordered_representation_count": formula["d"] * formula["v"],
            "representation_identity_holds": True, "word_level": word_level,
            "old_source_key_count": 3 * formula["w"],
            "new_actual_key_count": 3 * formula["N"],
            "new_collision_key_count": 2 * formula["N"],
            "new_actual_key_deficit": 4 * formula["N"],
            "new_actual_word_count": 7 * formula["N"] if word_level else None,
            "old_actual_word_count": 7 * formula["w"] if word_level else None,
            "round205_target_key_count_compared": len(target_205),
            "all_low_row_signatures_disjoint_from_round205_targets": True,
            "new_normalized_C": 2, "new_normalized_H14": [],
            "strict_inverse_target_word_count": strict_inverse_count,
            "actual_low_row_edge_replay_count": actual_edge_replay_count,
            "extra_205_actual_words_compared": len(extra_205) if word_level else 0,
            "extra_205_words_are_not_low_row_images": True if word_level else None,
            "unit_ledger_sha256": sha(unit_ledger),
            "low_row_signature_set_sha256": sha(sorted(map(list, all_signatures))),
            "new_signature_set_sha256": sha(sorted(map(list, new_signatures))),
            "old_signature_set_sha256": sha(sorted(map(list, old_signatures))),
            "low_row_word_set_sha256": sha(sorted(all_words)) if word_level else None,
            "new_word_set_sha256": sha(sorted(new_words)) if word_level else None,
            "unit_ledger": unit_ledger if word_level else []}


def signature_classification_replays() -> list[dict]:
    records = []
    for k in range(1, SIGNATURE_REPLAY_MAX_K + 1):
        for m in range(k + 1):
            if class_formula(k, m)["v"]:
                records.append(low_row_replay(k, m, False))
    require(len(records) == 48 and sum(row["reachable_G_count"] for row in records) == 2648 and
            sum(row["ordered_representation_count"] for row in records) == 4660 and
            sum(row["N"] for row in records) == 2052 and
            sum(row["w"] for row in records) == 596, len(records))
    return records


def word_level_replays() -> list[dict]:
    records = []
    for n in WORD_REPLAY_ORDERS:
        k = n - 13
        for m in range(k + 1):
            if class_formula(k, m)["v"]:
                records.append(low_row_replay(k, m, True))
    require(len(records) == 19 and sum(row["reachable_G_count"] for row in records) == 155 and
            sum(row["ordered_representation_count"] for row in records) == 223 and
            sum(row["N"] for row in records) == 109 and sum(row["w"] for row in records) == 46,
            len(records))
    return records


def extra_actual_word_boundary() -> dict:
    rows = []
    for word in EXTRA_ACTUAL_WORDS_205:
        actual = path_record(word)
        require(actual["area"] == 10 and
                tuple(actual["descent_positions"]) in ROUND205_TARGET_BASE_SIGNATURES, word)
        rows.append({"word": word, "word_sha256": sha(word),
                     "descent_positions": actual["descent_positions"]})
    return {"order": 13, "target_area": 10, "extra_actual_word_count": 3,
            "seven_source_low_row_edge_count_at_order_thirteen": 0,
            "extra_actual_words": rows,
            "actual_fiber_status_inherited_from_round205_complete_census": True,
            "all_actual_incoming_sources_classified": False,
            "conclusion": (
                "The three extra order-thirteen words cannot be low-row images of the seven-source "
                "system because k=0 has no low row. At higher order all seven-source low-row images "
                "are disjoint from all 33 lifted Round-205 keys, hence also from these three lifted "
                "words. Their other actual incoming sources are not classified here")}


def old_output_bounds(n: int, area: int) -> dict[str, int]:
    require(type(n) is int and n >= 1 and type(area) is int and area >= 1, (n, area))
    def term(base_area: int, minimum_order: int, top: int) -> int:
        return safe_binomial(top, area - base_area) if area >= base_area and n >= minimum_order else 0
    return {"b": term(4, 2 * area - 3, n - area - 1),
            "t": term(6, 2 * area - 3, n - area - 3),
            "q": term(8, 2 * area - 6, n - area - 2),
            "u": term(9, 2 * area - 7, n - area - 2),
            "v": term(10, 2 * area - 7, n - area - 3),
            "w": safe_binomial(n - area - 4, area - 9) if area >= 9 and n >= 2 * area - 5 else 0}


def improved_lower_bound(n: int, area: int) -> dict:
    bounds = old_output_bounds(n, area)
    b, t, q, u, v, w = (bounds[name] for name in ("b", "t", "q", "u", "v", "w"))
    previous_collision = b + t + q + u + 17 * v + 29 * w
    previous_deficit = b + 2 * t + 3 * q + 4 * u + 39 * v + 54 * w
    N = new_cell_count(n, area)
    return {"order": n, "area": area, **bounds, "N": N,
            "round205_collision_key_lower_bound": previous_collision,
            "round205_cardinality_weighted_deficit_lower_bound": previous_deficit,
            "new_generalized_cell_count": N,
            "new_actual_key_count_lower_bound": 3 * N,
            "new_actual_path_count_lower_bound": 7 * N,
            "new_collision_key_increment": 2 * N,
            "new_deficit_increment": 4 * N,
            "improved_collision_key_lower_bound": previous_collision + 2 * N,
            "improved_cardinality_weighted_deficit_lower_bound": previous_deficit + 4 * N,
            "old_source_coefficients_unchanged": [29, 54],
            "actual_fibers_are_lower_bounds_not_saturation": True}


def lower_bound_replays() -> list[dict]:
    records = []
    for n in range(13, 21):
        for area in range(10, 15):
            row = improved_lower_bound(n, area)
            require(row["v"] == class_formula(n - 13, area - 10)["v"] and
                    row["w"] == class_formula(n - 13, area - 9)["v"], (n, area, row))
            records.append(row)
    for n, areas in HIGH_ORDER_CASES:
        for area in areas:
            records.append(improved_lower_bound(n, area))
    require(len(records) == 52, len(records))
    base_ten = improved_lower_bound(13, 10)
    require((base_ten["round205_collision_key_lower_bound"], base_ten["N"],
             base_ten["improved_collision_key_lower_bound"],
             base_ten["round205_cardinality_weighted_deficit_lower_bound"],
             base_ten["improved_cardinality_weighted_deficit_lower_bound"]) ==
            (18, 0, 18, 43, 43), base_ten)
    fourteen = improved_lower_bound(14, 10)
    require((fourteen["round205_collision_key_lower_bound"], fourteen["N"],
             fourteen["improved_collision_key_lower_bound"],
             fourteen["round205_cardinality_weighted_deficit_lower_bound"],
             fourteen["improved_cardinality_weighted_deficit_lower_bound"]) ==
            (20, 1, 22, 50, 54), fourteen)
    nine = improved_lower_bound(13, 9)
    require((nine["improved_collision_key_lower_bound"],
             nine["improved_cardinality_weighted_deficit_lower_bound"]) == (32, 64), nine)
    return records


def arbitrary_order_theorem() -> dict:
    base = base_source_system()
    tails = {row["key_code"]: [position for position in row["descent_positions"] if position > 3]
             for row in base["key_groups"]}
    require(len({tuple(value) for value in tails.values()}) == 3, tails)
    return {
        "local_word_and_partition_lemma": (
            "For k=n-13, the unaugmented source is (NE)^k W. A low row g swaps the "
            "disjoint zero-based character block (2g+1,2g+2) from EN to NE. Distinct "
            "rows commute. The suspended strict partition is (2n-1,2n-3,...,27) followed "
            "by the base partition; augmentation subtracts one in row g. Thus the final "
            "word and area 9+|G| depend only on G=F union {r}, not on a representation"),
        "signature_and_recovery_lemma": (
            "The swap adds descent 2g+2 and deletes exactly those positions 2g+1,2g+3 "
            "that are still present; simultaneous swaps give the displayed set rule. "
            "Every low even descent is at most 2k and recovers G={g:2g+2 is a descent}. "
            "The tail above 2k+3 is the untouched shifted base tail; the three base "
            "tails are distinct, so all pairs (source key,G) have distinct signatures"),
        "reachable_classification": (
            "A representation requires F=G minus {r} to be a nonadjacent subset of "
            "{0,...,k-2}. Nonadjacent internal G are old and have m+1 representations. "
            "A new reachable G is either C: deletion of endpoint k-1 works, with unique "
            "representation; A: internal with exactly one adjacent pair and no run of "
            "three, with two representations; or B: internal with exactly one run of "
            "three and no other adjacency, with unique central deletion. Two disjoint "
            "adjacent pairs, runs longer than three, a run of three plus another pair, "
            "and endpoint forms without legal endpoint deletion are unreachable"),
        "counting_proof": (
            "Put d=k-m and s=m+1. There are v=binomial(d,m) target paddings F and "
            "w=binomial(d-1,s) old G. Contracting the unique adjacent pair gives "
            "A=m*binomial(d-1,m): choose a nonadjacent m-set and one of its m elements "
            "to expand. Contracting the unique three-run gives B=(m-1)*binomial(d-1,m-1). "
            "Endpoint deletion is bijective with F, so C=1_{k>0}v. N=A+B+C and "
            "d*v=s*w+2*A+B+C counts every ordered low-row representation exactly once"),
        "old_source_and_round205_separation": (
            "Old nonadjacent G reproduce exactly the three seven-source keys already "
            "inside the 41 old source keys, so they add nothing. For new internal A/B, "
            "an ordinary old source key would recover a nonadjacent low padding, not G. "
            "For endpoint C, the new signature contains even descent 2k, impossible for "
            "an ordinary old source: its padding stops at k-2 and its shifted base even "
            "positions start at 2k+2. Separately, every low-row image has m+1 low even "
            "descents, while each Round-205 target with the original F has only m; hence "
            "no additional low-row image enters any of the 33 lifted target keys"),
        "old_output_and_seed_separation": (
            "At target area 10+m, normalize with s=m+1. Every generalized target has "
            "C=(number of even descents)-s=2 and H14 empty, since its only shifted base "
            "even offsets are 6 and 12. The only old output/seed families with C=2 are "
            "the three terminal-compression rows below, all with H14=(22), so no old "
            "output or seed key can coincide. Adjacent G may change O, but cannot change "
            "this C,H14 exclusion"),
        "old_c2_family_table": [
            {"family_code": code, "odd_constant_O": O, "high_tail_above_14": list(H14),
             "medium_tail_above_2": list(H2)}
            for code, O, H14, H2 in OLD_C2_FAMILIES],
        "new_fiber_increment": (
            "For each new G the seven actual target words remain in three keys of sizes "
            "2,4,1. Thus each cell supplies 3 actual keys, 7 actual paths, 2 collision "
            "keys and deficit (2-1)+(4-1)+(1-1)=4. Distinct G and all previously counted "
            "families are separated by the preceding lemmas"),
        "improved_formulas": (
            "c_a(n)>=b_a+t_a+q_a+u_a+17*v_a+29*v_(a+1)+2*N_a(n); "
            "P_a(n)-K_a(n)>=b_a+2*t_a+3*q_a+4*u_a+39*v_a+54*v_(a+1)+4*N_a(n), "
            "where m=a-10,d=n-a-3 and N=m*binomial(d-1,m)+(m-1)*binomial(d-1,m-1)"
            "+1_{n>13}*binomial(d,m), with safe zero binomials and N=0 below area ten"),
        "corrected_examples": (
            "At n=13,a=10, N=0 and the bounds stay 18 and 43. At n=14,a=10, q=1,u=2,v=1 "
            "already gave Round-205 bounds 20 and 50; N=1 now gives 22 and 54. The "
            "exploratory values 20 and 47 for that cell were arithmetically wrong and "
            "are not used. At n=13,a=9 the bounds remain 32 and 64"),
        "finite_replay_boundary": (
            "Signature enumeration through k=12 and word-level enumeration through n=20 "
            "are finite checks only. No arbitrary-order actual fiber saturation, complete "
            "area-nine or area-ten classification, or classification of the three extra "
            "words' other actual incoming sources is asserted"),
    }


def metadata() -> dict:
    return {"round": 206, "section": 212, "date": "2026-12-09",
            "title": "低行广义填充闭包与二倍新增碰撞四倍键亏缺",
            "target_file_read": False, "saved_target_compared": False,
            "solver_used": False, "old_formal_witnesses_modified": False,
            "github_uploaded": False, "update_package_created": False,
            "next_round_started": False, "tentative_packaging_round": 220,
            "round205_witness_sha256": "8f922c829e2214b554d8caf3a815878a1d30a03607a54fec70a8d7633444f750",
            "round204_witness_sha256": "eec0c4cc48f8544979220724c1592c15339ba9431b7e3a3982394b70d05b6b96"}


def build_analysis() -> dict:
    signatures = signature_classification_replays()
    words = word_level_replays()
    bounds = lower_bound_replays()
    high = [improved_lower_bound(n, area) for n, areas in HIGH_ORDER_CASES for area in areas]
    return {"metadata": metadata(), "base_seven_source_system": base_source_system(),
            "order_thirteen_extra_actual_word_boundary": extra_actual_word_boundary(),
            "arbitrary_order_theorem": arbitrary_order_theorem(),
            "signature_classification_replays": signatures,
            "word_level_low_row_replays": words,
            "high_order_formula_replays": high,
            "improved_lower_bound_replays": bounds,
            "summary": {
                "source_word_count": 7, "source_key_count": 3,
                "signature_replay_count": len(signatures),
                "signature_replay_reachable_G_count": sum(row["reachable_G_count"] for row in signatures),
                "signature_replay_ordered_representation_count": sum(
                    row["ordered_representation_count"] for row in signatures),
                "signature_replay_new_cell_count": sum(row["N"] for row in signatures),
                "signature_replay_old_cell_count": sum(row["w"] for row in signatures),
                "word_level_replay_count": len(words),
                "word_level_reachable_G_count": sum(row["reachable_G_count"] for row in words),
                "word_level_ordered_representation_count": sum(
                    row["ordered_representation_count"] for row in words),
                "word_level_new_cell_count": sum(row["N"] for row in words),
                "word_level_old_cell_count": sum(row["w"] for row in words),
                "strict_inverse_target_word_count": sum(
                    row["strict_inverse_target_word_count"] for row in words),
                "actual_low_row_edge_replay_count": sum(
                    row["actual_low_row_edge_replay_count"] for row in words),
                "new_actual_keys_in_word_replays": sum(row["new_actual_key_count"] for row in words),
                "new_actual_words_in_word_replays": sum(row["new_actual_word_count"] for row in words),
                "new_collision_keys_in_word_replays": sum(row["new_collision_key_count"] for row in words),
                "new_actual_deficit_in_word_replays": sum(row["new_actual_key_deficit"] for row in words),
                "round205_target_keys_compared_in_signature_replays": sum(
                    row["round205_target_key_count_compared"] for row in signatures),
                "round205_target_keys_compared_in_word_replays": sum(
                    row["round205_target_key_count_compared"] for row in words),
                "extra_205_actual_words_compared": sum(row["extra_205_actual_words_compared"] for row in words),
                "lower_bound_replay_count": len(bounds), "high_order_formula_replay_count": len(high),
                "new_cell_coefficient_collision": 2, "new_cell_coefficient_deficit": 4,
                "new_cell_actual_keys": 3, "new_cell_actual_words": 7,
                "order_thirteen_area_ten_bounds": [18, 43],
                "order_fourteen_area_ten_bounds": [22, 54],
                "order_thirteen_area_nine_bounds": [32, 64],
                "additional_low_row_outgoing_edges_classified": True,
                "round205_57_word_system_closed_under_all_low_row_images": False,
                "extra_three_actual_words_are_seven_source_low_row_images": False,
                "extra_three_all_actual_incoming_sources_classified": False,
                "general_actual_target_saturation_claimed": False,
                "area_nine_arbitrary_order_classification_claimed": False,
                "area_ten_arbitrary_order_classification_claimed": False,
                "saved_target_coefficients_used": False, "solver_used": False,
                "natural_area_partner_constructed": False, "natural_area_partner_excluded": False,
                "actual_individual_second_exponent_identified": False,
                "arbitrary_order_saved_target_proved": False,
                "complete_target_decomposition_constructed": False,
                "original_problem_solved": False,
            }}


if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
