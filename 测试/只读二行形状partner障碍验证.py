#!/usr/bin/env python3
"""Round 188 independent standard-library replay; no repository I/O."""
from __future__ import annotations

from collections import Counter
import itertools
import json
import math
import sys

EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(1, 13)) + (20, 50)


class VerificationError(ValueError):
    """A shape, strict-diagram, family, census, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int, minimum: int = 1) -> None:
    require(type(n) is int and n >= minimum, (n, minimum))


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -2))


def ballot_count(n: int, east: int) -> int:
    validate_order(n)
    require(type(east) is int and 0 <= east <= n, (n, east))
    return math.comb(2 * n, east) - (math.comb(2 * n, east - 1) if east else 0)


def extreme_word(n: int, family: str) -> str:
    validate_order(n)
    require(family in ("Z", "F"), family)
    return "NE" * n if family == "Z" else "N" * (2 * n)


def area_one_a_word(n: int, j: int) -> str:
    validate_order(n, 2)
    require(type(j) is int and 0 <= j <= n - 2, (n, j))
    return "NE" * j + "NNEE" + "NE" * (n - j - 2)


def area_one_b_word(n: int) -> str:
    validate_order(n)
    return "NE" * (n - 1) + "NN"


def forced_shape_value_if_partner(n: int, east: int) -> int | None:
    """Endpoint-forced labels; all nonendpoint shapes remain undetermined."""
    validate_order(n)
    require(type(east) is int and 0 <= east <= n, (n, east))
    if east == n:
        return n * n
    if east == 0:
        return 0
    return None


def shifted_ballot_words(n: int) -> list[str]:
    """Enumerate N-position subsets and test every prefix independently."""
    require(type(n) is int and n >= 1, n)
    result = []
    for north_count in range(n, 2 * n + 1):
        for positions in itertools.combinations(range(2 * n), north_count):
            selected = set(positions)
            word = "".join("N" if i in selected else "E" for i in range(2 * n))
            balance = 0
            valid = True
            for step in word:
                balance += 1 if step == "N" else -1
                if balance < 0:
                    valid = False
                    break
            if valid:
                result.append(word)
    return sorted(result)


def tableau_from_word(word: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    return (
        tuple(i + 1 for i, step in enumerate(word) if step == "N"),
        tuple(i + 1 for i, step in enumerate(word) if step == "E"),
    )


def word_from_tableau(rows) -> str:
    require(isinstance(rows, (tuple, list)) and len(rows) == 2, rows)
    first, second = tuple(rows[0]), tuple(rows[1])
    total = len(first) + len(second)
    require(len(first) >= len(second), rows)
    require(sorted(first + second) == list(range(1, total + 1)), rows)
    require(all(first[i] < first[i + 1] for i in range(len(first) - 1)), rows)
    require(all(second[i] < second[i + 1] for i in range(len(second) - 1)), rows)
    require(all(first[i] < second[i] for i in range(len(second))), rows)
    word = ["?"] * total
    for value in first:
        word[value - 1] = "N"
    for value in second:
        word[value - 1] = "E"
    return "".join(word)


def central_closure(prefix: str) -> str:
    require(type(prefix) is str and len(prefix) >= 2 and len(prefix) % 2 == 0, prefix)
    require(set(prefix) <= {"N", "E"}, prefix)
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


def dyck_partition(vector: list[int]) -> tuple[int, ...]:
    m = len(vector)
    rows = []
    for row in range(m):
        i = m - 1 - row
        require(type(vector[i]) is int and 0 <= vector[i] <= i, vector)
        rows.append(i - vector[i])
    while rows and rows[-1] == 0:
        rows.pop()
    return validate_partition(rows)


def conjugate_partition(partition) -> tuple[int, ...]:
    gamma = validate_partition(partition)
    return tuple(sum(row > column for row in gamma)
                 for column in range(gamma[0] if gamma else 0))


def strict_upper_partition(gamma) -> tuple[int, ...]:
    gamma = validate_partition(gamma)
    require(conjugate_partition(gamma) == gamma, gamma)
    return validate_partition((row - r for r, row in enumerate(gamma) if row > r),
                              strict=True)


def double_strict_partition(mu) -> tuple[int, ...]:
    mu = validate_partition(mu, strict=True)
    cells = set()
    for r, part in enumerate(mu):
        for c in range(r, r + part):
            cells.add((r, c))
            if r != c:
                cells.add((c, r))
    height = max(len(mu), mu[0] if mu else 0)
    gamma = validate_partition(sum(rr == r for rr, _ in cells)
                               for r in range(height))
    require(conjugate_partition(gamma) == gamma, (mu, gamma))
    require(strict_upper_partition(gamma) == mu, (mu, gamma))
    return gamma


def ballot_area(word: str) -> int:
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


def path_record(word: str) -> dict:
    """Recover area, shape, tableau, and strict diagram independently."""
    require(type(word) is str and len(word) >= 2 and len(word) % 2 == 0, word)
    n = len(word) // 2
    closure = central_closure(word)
    vector = area_vector_type_a(closure)
    gamma = dyck_partition(vector)
    require(conjugate_partition(gamma) == gamma, (word, gamma))
    mu = strict_upper_partition(gamma)
    require(double_strict_partition(mu) == gamma, (word, mu, gamma))
    rows = tableau_from_word(word)
    require(word_from_tableau(rows) == word, word)
    east = word.count("E")
    shape = (len(rows[0]), len(rows[1]))
    require(shape == (2 * n - east, east), (word, shape, east))
    area = ballot_area(word)
    require(len(mu) == east, (word, mu, east))
    require(area == n * n - sum(mu), (word, area, mu))
    return {
        "word": word,
        "area": area,
        "east_count": east,
        "two_row_shape": list(shape),
        "tableau": [list(rows[0]), list(rows[1])],
        "mu": list(mu),
        "strict_length_equals_east_count": True,
    }


def expected_family(n: int, family: str, parameter: int | None = None) -> dict:
    """Closed forms for the two endpoints and the one-corner deletions."""
    validate_order(n)
    delta = list(staircase(n))
    if family == "Z":
        require(parameter is None, (n, family, parameter))
        word = extreme_word(n, "Z")
        expected = {"area": 0, "east_count": n, "mu": delta}
    elif family == "F":
        require(parameter is None, (n, family, parameter))
        word = extreme_word(n, "F")
        expected = {"area": n * n, "east_count": 0, "mu": []}
    elif family == "A":
        validate_order(n, 2)
        require(parameter is not None and 0 <= parameter <= n - 2, (n, parameter))
        word = area_one_a_word(n, parameter)
        delta[parameter] -= 1
        expected = {"area": 1, "east_count": n, "mu": delta}
    elif family == "B":
        require(parameter is None, (n, family, parameter))
        word = area_one_b_word(n)
        delta.pop()
        expected = {"area": 1, "east_count": n - 1, "mu": delta}
    else:
        raise VerificationError((n, family, parameter))
    expected["two_row_shape"] = [2 * n - expected["east_count"], expected["east_count"]]
    return {"order": n, "family": family, "parameter": parameter,
            "word": word, **expected}


def family_replay(n: int, family: str, parameter: int | None = None) -> dict:
    expected = expected_family(n, family, parameter)
    actual = path_record(expected["word"])
    for key, value in expected.items():
        if key not in ("order", "family", "parameter"):
            require(actual[key] == value, (n, family, parameter, key, actual[key], value))
    return {**expected, "closed_form_matches": True}


def closed_form_family_replays(n: int) -> list[dict]:
    rows = [family_replay(n, "Z"), family_replay(n, "F"), family_replay(n, "B")]
    if n >= 2:
        rows.extend(family_replay(n, "A", j) for j in range(n - 1))
    return rows


def verify_order(n: int) -> dict:
    """Finite replay only; the class exclusion itself is proved for every n."""
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    words = sorted(shifted_ballot_words(n))
    records = [path_record(word) for word in words]
    require(len(words) == math.comb(2 * n, n), n)
    shape_histogram = Counter(tuple(row["two_row_shape"]) for row in records)
    require(shape_histogram == Counter({
        (2 * n - east, east): ballot_count(n, east) for east in range(n + 1)
    }), (n, shape_histogram))
    require(all(row["strict_length_equals_east_count"] for row in records), n)

    zero = [row for row in records if row["area"] == 0]
    full = [row for row in records if row["area"] == n * n]
    require([row["word"] for row in zero] == [extreme_word(n, "Z")], n)
    require([row["word"] for row in full] == [extreme_word(n, "F")], n)
    area_one_expected = [area_one_b_word(n)]
    if n >= 2:
        area_one_expected += [area_one_a_word(n, j) for j in range(n - 1)]
    area_one_words = sorted(row["word"] for row in records if row["area"] == 1)
    require(area_one_words == sorted(area_one_expected), (n, area_one_words))
    balanced_area_one = sorted(row["word"] for row in records
                               if row["area"] == 1 and row["east_count"] == n)
    expected_balanced_area_one = sorted(area_one_a_word(n, j) for j in range(n - 1))
    require(balanced_area_one == expected_balanced_area_one, n)

    # If s=f(n,e) is a partner, the established unique-longest-string endpoint
    # theorem forces f(n,n)=n^2 and f(n,0)=0.  Thus the source cell (1,n^2)
    # has n-1 contributions, while its transpose (n^2,1) has none.
    source_coefficient = sum(
        row["area"] == 1 and forced_shape_value_if_partner(n, row["east_count"]) == n * n
        for row in records
    )
    transpose_coefficient = sum(
        row["area"] == n * n and forced_shape_value_if_partner(n, row["east_count"]) == 1
        for row in records
    )
    require(source_coefficient == n - 1, (n, source_coefficient))
    require(transpose_coefficient == 0, n)
    return {
        "order": n,
        "paths_checked": len(words),
        "shape_histogram": {f"{2*n-e},{e}": shape_histogram[(2*n-e, e)]
                            for e in range(n + 1)},
        "balanced_shape": [n, n],
        "balanced_shape_count": ballot_count(n, n),
        "balanced_shape_count_is_catalan": ballot_count(n, n) == math.comb(2*n, n) // (n+1),
        "zero_area_word": zero[0]["word"],
        "full_area_word": full[0]["word"],
        "forced_f_n_n_if_partner": n * n,
        "forced_f_n_0_if_partner": 0,
        "area_one_count": len(area_one_words),
        "area_one_words": area_one_words,
        "balanced_area_one_words": balanced_area_one,
        "source_cell_if_partner": [1, n * n],
        "source_coefficient_if_partner": source_coefficient,
        "transpose_cell": [n * n, 1],
        "transpose_coefficient": transpose_coefficient,
        "shape_only_obstruction": n >= 2 and source_coefficient > 0 and transpose_coefficient == 0,
        "saved_target_compared": False,
    }


def metadata() -> dict:
    return {
        "round": 188,
        "section": 194,
        "date": "2026-12-07",
        "title": "Two-row shape-only area-partner obstruction",
        "fixed_class": (
            "All integer statistics s(D)=f(n,#E(D)), with arbitrary values at every (n,e); equivalently, "
            "all statistics factoring through the two-row SYT shape (2n-e,e) or through (n,len(mu(D)))."
        ),
        "independent_structure_source": "two-row standard Young tableaux and strict shifted diagrams",
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "powers_weights_or_endpoint_patches_scanned": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "shape_coordinates": (
            "For e=#E(D), the N/E position tableau has shape (2n-e,e), and the established root-filter "
            "identity gives len(mu(D))=e.  Hence s=f(n,e) is exactly the class of statistics factoring "
            "through the two-row shape, equivalently through (n,len(mu))."
        ),
        "necessary_endpoint_values": (
            "The established unique-longest-SL2-string theorem and q,t-symmetry force every actual area "
            "partner to satisfy s(Z_n)=n^2 and s(F_n)=0, where Z_n=(NE)^n and F_n=N^(2n).  For a "
            "shape-only statistic this says f(n,n)=n^2 and f(n,0)=0.  No saved target coefficient is read."
        ),
        "balanced_collision_family": (
            "For every n>=2 and 0<=j<=n-2, A_{n,j}=(NE)^j N^2 E^2 (NE)^(n-j-2) has area one and n E-steps. "
            "Its strict diagram is delta_n with zero-based row j shortened by one.  Thus Z_n and all these "
            "n-1 distinct area-one paths have the same balanced two-row shape (n,n)."
        ),
        "joint_cell_exclusion": (
            "If s=f(n,e) were a partner, then f(n,n)=s(Z_n)=n^2, so the A_{n,j} contribute n-1 paths with "
            "(area,s)=(1,n^2).  Joint symmetry would force coefficient at least n-1 at (n^2,1).  But F_n "
            "is the unique full-area path and s(F_n)=f(n,0)=0, so that coefficient is zero.  Since n-1>0, "
            "this is a contradiction for every n>=2."
        ),
        "first_order_sharpness": (
            "At n=1 there are only NE of shape (1,1), area 0, and NN of shape (2,0), area 1.  The shape "
            "values f(1,1)=1 and f(1,0)=0 give joint polynomial t+q, which is symmetric.  Thus n=1 is a "
            "genuine degenerate exception, not a missing case in the proof."
        ),
        "conclusion": (
            "No integer area partner factors through the two-row shape for any fixed n>=2, even if the "
            "shape labels f(n,e) are chosen independently and nonuniformly.  This closes the whole class; "
            "it does not exclude statistics using tableau entries, path positions, area jointly, or the "
            "full strict diagram."
        ),
        "direct_exclusion_for_all_n_at_least": 2,
        "finite_enumeration_used_in_proof": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    families = [row for n in FORMULA_REPLAY_ORDERS for row in closed_form_family_replays(n)]
    require(sum(row["paths_checked"] for row in finite) == 1274, finite)
    require(len(families) == 176, len(families))
    require(all(row["shape_only_obstruction"] for row in finite if row["order"] >= 2), finite)
    require(not finite[0]["shape_only_obstruction"], finite[0])
    second_order = []
    for word in sorted(shifted_ballot_words(2)):
        row = path_record(word)
        east = row["east_count"]
        row["shape_value_if_partner"] = forced_shape_value_if_partner(2, east)
        second_order.append(row)
    require([(row["word"], row["area"], row["east_count"], row["shape_value_if_partner"])
             for row in second_order] == [
        ("NENE", 0, 2, 4), ("NENN", 1, 1, None), ("NNEE", 1, 2, 4),
        ("NNEN", 2, 1, None), ("NNNE", 3, 1, None), ("NNNN", 4, 0, 0),
    ], second_order)
    first_order = [
        {"word": "NE", "two_row_shape": [1, 1], "area": 0, "shape_value": 1, "monomial": "t"},
        {"word": "NN", "two_row_shape": [2, 0], "area": 1, "shape_value": 0, "monomial": "q"},
    ]
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_verification": finite,
        "closed_form_family_replays": families,
        "second_order_table": second_order,
        "first_order_shape_partner": {
            "records": first_order,
            "joint_polynomial": "q+t",
            "q_t_symmetric": True,
        },
        "summary": {
            "shape_only_statistics_excluded_for_all_n_at_least": 2,
            "first_order_shape_partner_exists": True,
            "arbitrary_nonuniform_shape_labels_allowed": True,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "paths_checked_per_order_sum": 1274,
            "closed_form_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_family_records": len(families),
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The shape collision, necessary endpoint values, full-area uniqueness, and resulting "
                "contradiction are proved in general.  Exhaustion and closed-form replay are only checks."
            ),
            "scope": (
                "Only shape-only statistics are excluded.  No statement covers statistics using more than "
                "(n,#E), nor all statistics derived from mu, nor all natural area partners.  No alternative "
                "power, weighting, complement, or endpoint patch was scanned."
            ),
            "relation_to_round_187": (
                "The Durfee-square statistic e^2 is one member of this class.  This round generalizes the "
                "earlier joint-cell obstruction to the whole shape factorization; it does not reproduce or "
                "replace the earlier independent one-fiber cardinality proof."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, saved-target decomposition, or global "
                "q,t-symmetry mechanism is constructed.  The original problem remains unsolved."
            ),
        },
    }




if __name__ == "__main__":
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))
