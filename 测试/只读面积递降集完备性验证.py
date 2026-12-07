#!/usr/bin/env python3
"""Read-only standard-library replay of the Round 191 formal witness.

Path enumeration, area, tableau descents, strict diagrams, double-corner
words, and all output records are rebuilt without importing typeb or reading
any repository file.  Normal and optimized modes emit identical bytes.
"""
from __future__ import annotations

from collections import defaultdict
import itertools
import json
import math
import sys

EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (20, 50)
COLLISION_REPLAY_ORDERS = tuple(range(5, 13)) + (20, 50, 1000)
BASE_COLLISIONS = (
    {"id": "area_4", "area": 4, "base_descent_positions": [2, 5, 9],
     "base_words": ["NNENNEEENE", "NNEENENNNE"]},
    {"id": "area_5", "area": 5, "base_descent_positions": [2, 5],
     "base_words": ["NNENNEEENN", "NNEENENNNN"]},
    {"id": "area_8", "area": 8, "base_descent_positions": [3, 6],
     "base_words": ["NNNENNEEEE", "NNNEENENNN"]},
)
EXPECTED_CENSUS = {
    1: (2, 2, 0, 0, 1), 2: (6, 6, 0, 0, 1),
    3: (20, 20, 0, 0, 1), 4: (70, 70, 0, 0, 1),
    5: (252, 249, 3, 6, 2), 6: (924, 900, 24, 48, 2),
}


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
    rows = tableau_from_word(word)
    descents = tableau_descents(rows)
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
    """Recover the strict shifted diagram via an independent Dyck closure."""
    validate_order(n)
    closure = central_closure(word)
    vector = area_vector_type_a(closure)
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


def double_corner_partition(n: int, i: int, j: int) -> tuple[int, ...]:
    validate_order(n, 2)
    require(type(i) is int and type(j) is int and 0 <= i < j < n, (n, i, j))
    mu = list(range(2 * n - 1, 0, -2))
    mu[i] -= 1
    mu[j] -= 1
    if mu[-1] == 0:
        mu.pop()
    require(all(mu[k] > mu[k + 1] for k in range(len(mu) - 1)), (n, i, j, mu))
    require(sum(mu) == n * n - 2, (n, i, j, mu))
    return tuple(mu)


def path_from_partition(n: int, partition: tuple[int, ...]) -> str:
    """Invert a fitted strict diagram without using the project inverse."""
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


def double_corner_word(n: int, i: int, j: int) -> str:
    return path_from_partition(n, double_corner_partition(n, i, j))


def odd_positions(first: int, last: int) -> list[int]:
    require(type(first) is int and type(last) is int, (first, last))
    require(first % 2 == 1, (first, last, "first is not odd"))
    return list(range(first, last + 1, 2)) if first <= last else []


def suspension_coordinates(word: str) -> dict:
    before = path_record(word)
    n = len(word) // 2
    lifted_word = "NE" + word
    after = path_record(lifted_word)
    expected_descents = [1] + [position + 2
                               for position in before["descent_positions"]]
    require(after["area"] == before["area"], (word, before, after))
    require(after["descent_positions"] == expected_descents,
            (word, before, after, expected_descents))
    mu = root_filter_partition(n, word)
    lifted_mu = root_filter_partition(n + 1, lifted_word)
    require(lifted_mu == (2 * n + 1,) + mu, (word, mu, lifted_mu))
    require((n + 1) ** 2 - sum(lifted_mu) == before["area"], word)
    return {"word": word, "lifted_word": lifted_word, "area": before["area"],
            "descent_positions_before": before["descent_positions"],
            "descent_positions_after": after["descent_positions"],
            "strict_partition_prepend_checked": True}


def area_one_a_word(n: int, j: int) -> str:
    validate_order(n)
    require(type(j) is int and 0 <= j <= n - 2, (n, j))
    return "NE" * j + "NNEE" + "NE" * (n - j - 2)


def area_one_b_word(n: int) -> str:
    validate_order(n)
    return "NE" * (n - 1) + "NN"


def area_one_a_signature(n: int, j: int) -> list[int]:
    validate_order(n)
    require(type(j) is int and 0 <= j <= n - 2, (n, j))
    return sorted(odd_positions(1, 2 * j - 1) + [2 * j + 2] +
                  odd_positions(2 * j + 5, 2 * n - 1))


def area_one_b_signature(n: int) -> list[int]:
    validate_order(n)
    return odd_positions(1, 2 * n - 3)


def area_one_signature_records(n: int) -> list[dict]:
    validate_order(n)
    rows = []
    for j in range(n - 1):
        word = area_one_a_word(n, j)
        signature = area_one_a_signature(n, j)
        actual = path_record(word)
        require((actual["area"], actual["descent_positions"]) == (1, signature),
                (n, j, actual, signature))
        even = [position for position in signature if position % 2 == 0]
        require(even == [2 * j + 2], (n, j, signature))
        rows.append({"family": "A", "index_j": j, **actual})
    word = area_one_b_word(n)
    signature = area_one_b_signature(n)
    actual = path_record(word)
    require((actual["area"], actual["descent_positions"]) == (1, signature),
            (n, actual, signature))
    require(not [position for position in signature if position % 2 == 0], n)
    rows.append({"family": "B", "index_j": None, **actual})
    require(len({tuple(row["descent_positions"]) for row in rows}) == n, n)
    return rows


def area_two_signature(n: int, i: int, j: int) -> list[int]:
    validate_order(n, 2)
    require(type(i) is int and type(j) is int and 0 <= i < j < n, (n, i, j))
    result = set(odd_positions(1, 2 * i - 1))
    result.add(2 * i + 2)
    result.update(odd_positions(2 * i + 5, 2 * j - 1))
    if j < n - 1:
        result.add(2 * j + 2)
    result.update(odd_positions(2 * j + 5, 2 * n - 1))
    return sorted(result)


def inverse_area_two_signature(n: int, signature: list[int]) -> tuple[int, int]:
    validate_order(n, 2)
    require(signature == sorted(set(signature)), (n, signature))
    even = [position for position in signature if position % 2 == 0]
    require(len(even) in (1, 2), (n, signature, even))
    i = (even[0] - 2) // 2
    j = n - 1 if len(even) == 1 else (even[1] - 2) // 2
    require(0 <= i < j < n, (n, signature, i, j))
    require(area_two_signature(n, i, j) == signature, (n, signature, i, j))
    return i, j


def area_two_signature_records(n: int) -> list[dict]:
    validate_order(n, 2)
    rows = []
    for i in range(n - 1):
        for j in range(i + 1, n):
            word = double_corner_word(n, i, j)
            signature = area_two_signature(n, i, j)
            actual = path_record(word)
            require((actual["area"], actual["descent_positions"]) == (2, signature),
                    (n, i, j, actual, signature))
            require(inverse_area_two_signature(n, signature) == (i, j),
                    (n, i, j, signature))
            rows.append({"family": "double_corner", "index_i": i,
                         "index_j": j, **actual})
    require(len(rows) == math.comb(n, 2), n)
    require(len({tuple(row["descent_positions"]) for row in rows}) == len(rows), n)
    return rows


def area_zero_record(n: int) -> dict:
    validate_order(n)
    actual = path_record("NE" * n)
    expected = odd_positions(1, 2 * n - 1)
    require((actual["area"], actual["descent_positions"]) == (0, expected),
            (n, actual, expected))
    return actual


def low_area_signature_replay(n: int) -> dict:
    validate_order(n)
    zero = [area_zero_record(n)]
    one = area_one_signature_records(n)
    two = area_two_signature_records(n) if n >= 2 else []
    for area, rows in ((0, zero), (1, one), (2, two)):
        require(all(row["area"] == area for row in rows), (n, area))
        require(len({tuple(row["descent_positions"]) for row in rows}) == len(rows),
                (n, area))
    if n <= EXHAUSTIVE_MAX_ORDER:
        actual = []
        for word in shifted_ballot_words(n):
            row = path_record(word)
            if row["area"] <= 2:
                actual.append(row)
        expected = sorted(zero + one + two, key=lambda row: row["word"])
        actual_coordinates = sorted(actual, key=lambda row: row["word"])
        expected_coordinates = [
            {key: value for key, value in row.items()
             if key not in {"family", "index_i", "index_j"}}
            for row in expected
        ]
        require(actual_coordinates == expected_coordinates,
                (n, actual_coordinates, expected_coordinates))
    return {"order": n, "area_zero": zero, "area_one": one,
            "area_two_double_corners": two,
            "counts_by_area": [1, n, math.comb(n, 2)],
            "descent_set_injective_within_each_displayed_area": True,
            "finite_formula_replay_not_arbitrary_order_discovery": True}


def census_order(n: int) -> dict:
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    records = [path_record(word) for word in shifted_ballot_words(n)]
    require(len(records) == math.comb(2 * n, n), n)
    fibers = defaultdict(list)
    for row in records:
        fibers[(row["area"], tuple(row["descent_positions"]))].append(row["word"])
    collisions = []
    for (area, descents), words in sorted(fibers.items()):
        if len(words) > 1:
            collisions.append({"area": area, "descent_positions": list(descents),
                               "words": words, "fiber_size": len(words)})
    colliding_paths = sum(row["fiber_size"] for row in collisions)
    maximum = max((len(words) for words in fibers.values()), default=0)
    summary = (len(records), len(fibers), len(collisions), colliding_paths, maximum)
    require(summary == EXPECTED_CENSUS[n], (n, summary, EXPECTED_CENSUS[n]))
    require((not collisions) == (n <= 4), n)
    low_area_counts = [sum(row["area"] == area for row in records)
                       for area in range(3)]
    require(low_area_counts == [1, n, math.comb(n, 2)], (n, low_area_counts))
    return {"order": n, "paths_checked": len(records),
            "distinct_area_descent_set_keys": len(fibers),
            "collision_class_count": len(collisions),
            "colliding_path_count": colliding_paths,
            "maximum_fiber_size": maximum,
            "globally_injective_at_this_order": not collisions,
            "low_area_path_counts_area_0_1_2": low_area_counts,
            "collision_classes": collisions, "exhaustive_for_this_order_only": True}


def expected_suspended_descents(base_descents: list[int], prefix_count: int) -> list[int]:
    require(type(prefix_count) is int and prefix_count >= 0, prefix_count)
    return sorted(odd_positions(1, 2 * prefix_count - 1)
                  + [position + 2 * prefix_count for position in base_descents])


def collision_propagation_record(base: dict, n: int) -> dict:
    validate_order(n, 5)
    require(base in BASE_COLLISIONS, base)
    prefix_count = n - 5
    prefix = "NE" * prefix_count
    words = [prefix + word for word in base["base_words"]]
    records = [path_record(word) for word in words]
    expected = expected_suspended_descents(base["base_descent_positions"], prefix_count)
    require(len(set(words)) == 2, (n, base["id"], words))
    for row in records:
        require(row["area"] == base["area"], (n, base["id"], row))
        require(row["descent_positions"] == expected, (n, base["id"], row, expected))
    if n == 5:
        census = census_order(5)
        actual = [{"area": row["area"], "descent_positions": row["descent_positions"],
                   "words": row["words"], "fiber_size": row["fiber_size"]}
                  for row in census["collision_classes"]]
        expected_base = []
        for item in BASE_COLLISIONS:
            expected_base.append({"area": item["area"],
                                  "descent_positions": item["base_descent_positions"],
                                  "words": sorted(item["base_words"]), "fiber_size": 2})
        require(actual == sorted(expected_base, key=lambda row: row["area"]),
                (actual, expected_base))
    return {"collision_id": base["id"], "order": n, "prefix_count": prefix_count,
            "area": base["area"], "descent_positions": expected, "words": words,
            "paths_are_distinct": True, "collision_verified": True,
            "higher_order_collision_class_count_not_asserted": n > 5}


def metadata() -> dict:
    return {
        "round": 191,
        "section": 197,
        "date": "2026-12-07",
        "title": "Completeness boundary of the area and full-descent-set key",
        "fixed_key": "K(D)=(area(D),Des(T(D))), where Des is the complete descent-position set",
        "independent_structure_source": (
            "standard-tableau descent positions, NE suspension, and the established "
            "area-zero/one/two strict-diagram classifications"
        ),
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "descent_set_definition": (
            "For the two-row standard tableau read from the path word, i is a descent exactly when i "
            "is in the first row and i+1 is in the second; equivalently positions i,i+1 of the word are NE."
        ),
        "ne_suspension": (
            "For Sigma(D)=NE D in E_(n+1), area(Sigma(D))=area(D) and "
            "Des(Sigma(D))={1} union {d+2:d in Des(D)}.  On strict diagrams, "
            "mu(Sigma(D))=(2n+1,mu(D)); hence area is unchanged."
        ),
        "global_completeness_boundary": (
            "Exhaustive censuses show injectivity precisely at the checked orders one through four, while "
            "order five has exactly three collision classes, each of size two.  Suspending each base collision "
            "k=n-5 times proves noninjectivity for every n>=5.  No exact collision count is asserted above five."
        ),
        "area_zero_and_one_signatures": (
            "Z_n=(NE)^n is the only area-zero path and Des(Z_n)=O(1,2n-1).  The complete area-one family is "
            "A_(n,j)=(NE)^j N^2E^2(NE)^(n-j-2), 0<=j<=n-2, together with B_n=(NE)^(n-1)N^2.  "
            "Des(A_(n,j))=O(1,2j-1) union {2j+2} union O(2j+5,2n-1), and Des(B_n)=O(1,2n-3).  "
            "The unique even descent of A recovers j; B has no even descent.  Thus areas zero and one are "
            "injective for every n."
        ),
        "area_two_signatures": (
            "Let C_(n,i,j), 0<=i<j<n, be the complete double-corner family at area two.  Its descent set is "
            "O(1,2i-1) union {2i+2} union O(2i+5,2j-1) union epsilon_j union O(2j+5,2n-1), where "
            "epsilon_j={2j+2} if j<n-1 and is empty if j=n-1.  The first even descent 2i+2 recovers i; "
            "if it is the only even descent then j=n-1, otherwise the second even descent 2j+2 recovers j.  "
            "Therefore the area-two key fibers are singletons for every n>=2."
        ),
        "first_global_failure_order": 5,
        "order_five_exact_collision_class_count": 3,
        "noninjective_for_every_order_at_least": 5,
        "areas_proved_complete_at_every_order": [0, 1, 2],
        "area_three_arbitrary_order_completeness_claimed": False,
        "finite_census_promoted_to_arbitrary_order_global_theorem": False,
        "partner_excluded": False,
        "partner_constructed": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [census_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    suspensions = [suspension_coordinates(word)
                   for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)
                   for word in shifted_ballot_words(n)]
    low_area = [low_area_signature_replay(n) for n in FORMULA_REPLAY_ORDERS]
    collisions = [collision_propagation_record(base, n)
                  for n in COLLISION_REPLAY_ORDERS for base in BASE_COLLISIONS]
    require(sum(row["paths_checked"] for row in finite) == 1274, finite)
    require(len(suspensions) == 1274, len(suspensions))
    require([row["collision_class_count"] for row in finite] == [0, 0, 0, 0, 3, 24], finite)
    require(sum(row["counts_by_area"][0] for row in low_area) == 14,
            [row["counts_by_area"] for row in low_area])
    require(sum(row["counts_by_area"][1] for row in low_area) == 148, low_area)
    require(sum(row["counts_by_area"][2] for row in low_area) == 1701, low_area)
    require(len(collisions) == 3 * len(COLLISION_REPLAY_ORDERS) == 33, len(collisions))
    require(all(row["collision_verified"] for row in collisions), collisions)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_global_censuses": finite,
        "suspension_replays": suspensions,
        "closed_form_low_area_replays": low_area,
        "collision_propagation_replays": collisions,
        "summary": {
            "global_injectivity_confirmed_by_exhaustion_at_orders": [1, 2, 3, 4],
            "first_global_failure_order": 5,
            "global_noninjectivity_proved_for_every_order_at_least": 5,
            "order_five_exact_collision_classes": 3,
            "order_five_colliding_paths": 6,
            "order_six_collision_classes_from_exhaustion": 24,
            "higher_order_exact_collision_count_claimed": False,
            "areas_with_arbitrary_order_descent_set_completeness": [0, 1, 2],
            "area_three_arbitrary_order_completeness_claimed": False,
            "completeness_is_a_partner_existence_criterion": False,
            "noncompleteness_is_a_partner_nonexistence_criterion": False,
            "partner_excluded": False,
            "partner_constructed": False,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "paths_checked_per_order_sum": 1274,
            "suspension_records": len(suspensions),
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_area_zero_records": 14,
            "closed_form_area_one_records": 148,
            "closed_form_area_two_records": 1701,
            "collision_base_families": 3,
            "collision_replay_orders": list(COLLISION_REPLAY_ORDERS),
            "collision_propagation_records": len(collisions),
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "finite_global_census": (
                "Orders one through six are exhaustive finite computations.  They prove injectivity only at "
                "orders one through four and the exact collision census only at orders five and six.  They "
                "are not an arbitrary-order enumeration argument."
            ),
            "arbitrary_order_failure": (
                "The three explicit order-five collisions, together with the proved NE-suspension formulas, "
                "give noninjectivity for every n>=5.  Suspension does not prove that these are the only "
                "higher-order collisions."
            ),
            "arbitrary_order_low_areas": (
                "Areas zero, one and two use their established complete classifications and the displayed "
                "descent-set formulas.  Formula replay at the recorded orders is verification, not the proof.  "
                "No arbitrary-order completeness assertion is made for area three or any higher fixed area."
            ),
            "partner_meaning": (
                "A complete key would only make fiberwise labels individually assignable; an incomplete key "
                "only restricts a proof that tries to decode paths from this key.  Neither direction, by itself, "
                "constructs or excludes a natural area partner.  This round proves no partner-exclusion theorem."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, arbitrary-order saved target, complete "
                "target decomposition, or global q,t-symmetry mechanism is constructed.  The original problem "
                "remains unsolved."
            ),
        },
    }


if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
