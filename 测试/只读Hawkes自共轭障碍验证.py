#!/usr/bin/env python3
"""Round 186 independent standard-library replay; no repository I/O."""
from __future__ import annotations

import itertools
import json
import math
import sys

EXHAUSTIVE_TYPE_B_MAX_ORDER = 6
EXHAUSTIVE_TYPE_A_MAX_ORDER = 4
FORMULA_REPLAY_ORDERS = tuple(range(2, 11)) + (20, 50)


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


def north_priority(words: list[str]) -> list[str]:
    return sorted(words, key=lambda word: tuple(step == "E" for step in word))


def shifted_ballot_words(n: int) -> list[str]:
    """Independent enumeration by north-step position subsets and prefix tests."""
    validate_order(n)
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
    return north_priority(result)


def all_dyck_words(semilength: int) -> list[str]:
    """Independent Type-A enumeration by balanced subsets, not Dyck recursion."""
    validate_order(semilength)
    result = []
    for positions in itertools.combinations(range(2 * semilength), semilength):
        selected = set(positions)
        word = "".join("N" if i in selected else "E"
                       for i in range(2 * semilength))
        balance = 0
        valid = True
        for step in word:
            balance += 1 if step == "N" else -1
            if balance < 0:
                valid = False
                break
        if valid and balance == 0:
            result.append(word)
    return north_priority(result)


def central_closure(prefix: str) -> str:
    require(type(prefix) is str and len(prefix) >= 2 and len(prefix) % 2 == 0,
            prefix)
    require(set(prefix) <= {"N", "E"}, prefix)
    prefix_height = 0
    for step in prefix:
        prefix_height += 1 if step == "N" else -1
        require(prefix_height >= 0, prefix)
    suffix = "".join("E" if step == "N" else "N" for step in reversed(prefix))
    closure = prefix + suffix
    height = 0
    for step in closure:
        height += 1 if step == "N" else -1
        require(height >= 0, (prefix, closure))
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


def dinv_type_a(vector: list[int]) -> int:
    value = 0
    for i in range(len(vector)):
        for j in range(i + 1, len(vector)):
            if vector[i] - vector[j] in (0, 1):
                value += 1
    return value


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
    require(m >= 2 and m % 2 == 0, vector)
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
    """Direct shifted-ballot geometry, independent of the repository area code."""
    n = len(word) // 2
    x = y = 0
    result = 0
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            result += capacity - x
            y += 1
        else:
            x += 1
    return result


def hawkes_M(n: int) -> int:
    validate_order(n)
    return math.comb(2 * n, 2)


def h_word(n: int) -> str:
    validate_order(n, 2)
    return "N" * (2 * n - 1) + "E"


def b_word(n: int) -> str:
    validate_order(n)
    return "NE" * (n - 1) + "NN"


def staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    return tuple(range(2 * n - 1, 0, -1))


def punctured_staircase(n: int) -> tuple[int, ...]:
    validate_order(n)
    if n == 1:
        return ()
    rows = list(staircase(n))
    require(rows[n - 1] == n, (n, rows))
    rows[n - 1] -= 1
    return validate_partition(rows)


def expected_h_vector(n: int) -> list[int]:
    validate_order(n, 2)
    return list(range(2 * n - 1)) + [2 * n - 2]


def expected_b_vector(n: int) -> list[int]:
    validate_order(n)
    vector = [0] * (2 * n)
    vector[n] = 1
    return vector


def closure_record(word: str) -> dict:
    n = len(word) // 2
    closure = central_closure(word)
    vector = area_vector_type_a(closure)
    gamma = dyck_partition(vector)
    require(conjugate_partition(gamma) == gamma, (word, gamma))
    mu = strict_upper_partition(gamma)
    require(double_strict_partition(mu) == gamma, (word, mu, gamma))
    area = sum(vector)
    dinv = dinv_type_a(vector)
    M = hawkes_M(n)
    deficit = M - area - dinv
    require(deficit == sum(gamma) - dinv, (word, deficit, gamma, dinv))
    type_b_area = ballot_area(word)
    require(sum(mu) == n * n - type_b_area, (word, mu, type_b_area))
    identity = area == 2 * type_b_area + len(mu) - n
    require(identity, (word, area, type_b_area, mu))
    return {
        "source_word": word,
        "central_closure": closure,
        "area_vector": vector,
        "gamma": list(gamma),
        "type_b_area": type_b_area,
        "dyck_area": area,
        "dyck_dinv": dinv,
        "hawkes_deficit": deficit,
        "mu_length": len(mu),
        "area_transport_identity": identity,
    }


def type_a_word_record(word: str) -> dict:
    require(len(word) % 4 == 0 and len(word) >= 4, word)
    n = len(word) // 4
    vector = area_vector_type_a(word)
    gamma = dyck_partition(vector)
    area = sum(vector)
    dinv = dinv_type_a(vector)
    return {
        "word": word,
        "gamma": gamma,
        "self_conjugate": conjugate_partition(gamma) == gamma,
        "dyck_area": area,
        "dyck_dinv": dinv,
        "hawkes_deficit": hawkes_M(n) - area - dinv,
    }


def closed_form_values(n: int, family: str) -> dict:
    validate_order(n, 2 if family == "H" else 1)
    require(family in ("H", "B"), family)
    M = hawkes_M(n)
    if family == "H":
        return {
            "source_word": h_word(n), "type_b_area": n * n - 1,
            "area_vector": expected_h_vector(n), "gamma": [1],
            "dyck_area": M - 1, "dyck_dinv": 1, "hawkes_deficit": 0,
        }
    return {
        "source_word": b_word(n), "type_b_area": 1,
        "area_vector": expected_b_vector(n),
        "gamma": list(punctured_staircase(n)),
        "dyck_area": 1, "dyck_dinv": M - n, "hawkes_deficit": n - 1,
    }


def family_replay(n: int, family: str) -> dict:
    expected = closed_form_values(n, family)
    actual = closure_record(expected["source_word"])
    for key, value in expected.items():
        require(actual[key] == value, (n, family, key, actual[key], value))
    require(actual["area_transport_identity"], (n, family, actual))
    M = hawkes_M(n)
    actual.update({
        "order": n,
        "M": M,
        "family": family,
        "closed_form_matches": True,
        "required_swapped_area": actual["dyck_dinv"],
        "required_swapped_dinv": actual["dyck_area"],
        "required_swapped_deficit": actual["hawkes_deficit"],
    })
    if family == "H":
        actual.update({
            "required_image_area": 1,
            "required_image_dinv": M - 1,
            "required_image_deficit": 0,
        })
    return actual


def verify_type_b_order(n: int) -> dict:
    validate_order(n)
    require(n <= EXHAUSTIVE_TYPE_B_MAX_ORDER, n)
    paths = shifted_ballot_words(n)
    records = [closure_record(word) for word in paths]
    M = hawkes_M(n)
    require(len(paths) == math.comb(2 * n, n), n)
    require(len({row["central_closure"] for row in records}) == len(paths), n)
    area_one = [row for row in records if row["dyck_area"] == 1]
    require(len(area_one) == 1, (n, area_one))
    unique = area_one[0]
    require(unique["source_word"] == b_word(n), (n, unique))
    require(unique["dyck_dinv"] == M - n and unique["hawkes_deficit"] == n - 1,
            (n, unique))
    required_count = sum(row["dyck_area"] == 1 and row["dyck_dinv"] == M - 1
                         and row["hawkes_deficit"] == 0 for row in records)
    require(required_count == int(n == 1), (n, required_count))
    if n >= 2:
        source = next(row for row in records if row["source_word"] == h_word(n))
        require((source["dyck_area"], source["dyck_dinv"], source["hawkes_deficit"])
                == (M - 1, 1, 0), (n, source))
    return {
        "order": n,
        "M": M,
        "type_b_paths_checked": len(paths),
        "distinct_central_closures": len(paths),
        "self_conjugate_closures_checked": len(paths),
        "area_one_self_conjugate_count": 1,
        "area_one_source_words": [unique["source_word"]],
        "area_one_central_closures": [unique["central_closure"]],
        "area_one_dinv_values": [unique["dyck_dinv"]],
        "area_one_deficit_values": [unique["hawkes_deficit"]],
        "hawkes_required_area_one_deficit_zero_count": required_count,
        "near_full_H_checked": n >= 2,
        "direct_self_conjugate_restriction_possible": n == 1,
        "saved_target_compared": False,
    }


def verify_type_a_order(n: int) -> dict:
    validate_order(n)
    require(n <= EXHAUSTIVE_TYPE_A_MAX_ORDER, n)
    words = all_dyck_words(2 * n)
    records = [type_a_word_record(word) for word in words]
    M = hawkes_M(n)
    self_conjugate = [row for row in records if row["self_conjugate"]]
    area_one = [row for row in self_conjugate if row["dyck_area"] == 1]
    require(len(words) == math.comb(4 * n, 2 * n) // (2 * n + 1), n)
    require(len(self_conjugate) == math.comb(2 * n, n), n)
    require(len(area_one) == 1, (n, area_one))
    unique = area_one[0]
    expected_word = central_closure(b_word(n))
    require(unique["word"] == expected_word, (n, unique, expected_word))
    require(unique["gamma"] == punctured_staircase(n), (n, unique))
    require(unique["dyck_dinv"] == M - n and unique["hawkes_deficit"] == n - 1,
            (n, unique))
    required_count = sum(row["dyck_area"] == 1 and row["dyck_dinv"] == M - 1
                         and row["hawkes_deficit"] == 0 for row in self_conjugate)
    require(required_count == int(n == 1), (n, required_count))
    return {
        "order": n,
        "semilength": 2 * n,
        "all_type_a_dyck_words_checked": len(words),
        "self_conjugate_dyck_words_checked": len(self_conjugate),
        "area_one_self_conjugate_count": 1,
        "area_one_word": unique["word"],
        "area_one_gamma": list(unique["gamma"]),
        "area_one_dinv": unique["dyck_dinv"],
        "area_one_deficit": unique["hawkes_deficit"],
        "hawkes_required_area_one_deficit_zero_count": required_count,
        "direct_self_conjugate_restriction_possible": n == 1,
    }


def metadata() -> dict:
    return {
        "round": 186,
        "section": 192,
        "date": "2026-12-07",
        "title": "Hawkes area-dinv involution self-conjugate restriction obstruction",
        "scope": (
            "Only the direct classical-Dyck restriction through the existing central closure / doubled "
            "strict-diagram interface is decided, together with the stated scope of the paper's rational section."
        ),
        "literature": [{
            "authors": "Graham Hawkes",
            "work": "An involution on Dyck paths in the region defc<=min(area,dinv) that interchanges area and dinv",
            "version": "arXiv:2609.21403v4",
            "url": "https://arxiv.org/abs/2609.21403",
            "classical_result_used": (
                "The area-dinv interchanging involution on defc<=min(area,dinv); every deficit-zero path is in its domain."
            ),
            "rational_section_scope": (
                "Section 6.1 proves flatness of fixed-rational-deficit area counts in a middle interval; "
                "it does not construct a rational area-dinv involution or an individual second statistic."
            ),
        }],
        "hawkes_involution_reimplemented": False,
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "weighted_or_endpoint_patched_variants_scanned": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "coordinate_identity": (
            "For a Type-B path D, write Sigma(D) for its central closure, a for its Type-A area vector, "
            "gamma=double(mu), M=binom(2n,2), A=sum(a), and J=dinv(a). Then |gamma|=M-A, "
            "Hawkes' deficit is M-A-J=|gamma|-J, and A=2 area_B(D)+len(mu)-n."
        ),
        "near_full_formula": (
            "For every n>=2, H_n=N^(2n-1)E has area vector (0,1,...,2n-2,2n-2), gamma=(1), "
            "(A,J,defc)=(M-1,1,0), and Type-B area n^2-1. Every area-dinv swap therefore forces "
            "its image to have (A,J,defc)=(1,M-1,0)."
        ),
        "unique_area_one": (
            "A self-conjugate Dyck diagram of area one is the maximal staircase (2n-1,...,1) with one "
            "diagonal corner deleted. The diagonal corner is unique, at zero-based (n-1,n-1). "
            "It is realized by the central closure of B_n=(NE)^(n-1)NN, whose area vector has a single 1 "
            "at zero-based index n. Zero-zero pairs and pairs following that 1 give J=binom(2n-1,2)+n-1=M-n."
        ),
        "conclusion": (
            "For every n>=2, the unique self-conjugate area-one path has J=M-n and deficit n-1, not "
            "J=M-1 and deficit zero. Consequently Hawkes' deficit-zero involution cannot preserve the "
            "self-conjugate central-closure locus: its image of Sigma(H_n) is not centrally closed Type B. "
            "More generally no area-dinv swap on the classical deficit-zero locus restricts to such a "
            "self-conjugate area-dinv swap."
        ),
        "direct_restriction_excluded_for_all_n_at_least": 2,
        "finite_enumeration_used_in_proof": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite_b = [verify_type_b_order(n) for n in range(1, EXHAUSTIVE_TYPE_B_MAX_ORDER + 1)]
    finite_a = [verify_type_a_order(n) for n in range(1, EXHAUSTIVE_TYPE_A_MAX_ORDER + 1)]
    families = [family_replay(n, family) for n in FORMULA_REPLAY_ORDERS for family in ("H", "B")]
    require(sum(row["type_b_paths_checked"] for row in finite_b) == 1274, finite_b)
    require(sum(row["all_type_a_dyck_words_checked"] for row in finite_a) == 1578, finite_a)
    require(sum(row["self_conjugate_dyck_words_checked"] for row in finite_a) == 98, finite_a)
    require(len(families) == 2 * len(FORMULA_REPLAY_ORDERS), families)
    require(all(not row["direct_self_conjugate_restriction_possible"]
                for row in finite_b + finite_a if row["order"] >= 2), finite_b + finite_a)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_type_b_verification": finite_b,
        "finite_type_a_verification": finite_a,
        "closed_form_family_replays": families,
        "summary": {
            "direct_self_conjugate_restriction_excluded_for_all_n_at_least": 2,
            "type_b_exhaustive_orders": list(range(1, EXHAUSTIVE_TYPE_B_MAX_ORDER + 1)),
            "type_b_paths_checked_per_order_sum": 1274,
            "type_a_exhaustive_orders": list(range(1, EXHAUSTIVE_TYPE_A_MAX_ORDER + 1)),
            "type_a_dyck_words_checked_per_order_sum": 1578,
            "type_a_self_conjugate_words_checked_per_order_sum": 98,
            "closed_form_family_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_family_records": len(families),
            "rational_area_dinv_involution_constructed_by_cited_section": False,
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
                "The obstruction follows from the published numerical swap, uniqueness of the punctured "
                "staircase, and two explicit dinv computations. Finite enumeration is not part of the proof."
            ),
            "scope": (
                "Only direct restriction through the existing self-conjugate central closure is excluded. "
                "No claim covers a new folding or projection of Hawkes' output, a modified involution, other "
                "embeddings, all nonlinear interfaces, or future independent constructions."
            ),
            "rational_scope": (
                "The cited rational section is a numerical flat-middle statement, not evidence for a Type-B "
                "individual second exponent. No rational interface is asserted to exist or not to exist in general."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, saved-target decomposition, or global "
                "q,t-symmetry mechanism is constructed. The original problem remains unsolved."
            ),
        },
    }


def main() -> None:
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
