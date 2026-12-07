#!/usr/bin/env python3
"""Round 185 independent standard-library replay; no repository I/O or typeb import."""
from __future__ import annotations

from collections import Counter
import itertools
import json
import math
import sys

EXHAUSTIVE_MAX_ORDER = 6
FORMULA_REPLAY_ORDERS = tuple(range(1, 11)) + (20, 50)


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def balanced_words(n: int) -> list[str]:
    validate_order(n)
    words = []
    for north in itertools.combinations(range(2 * n), n):
        letters = ["E"] * (2 * n)
        for position in north:
            letters[position] = "N"
        words.append("".join(letters))
    return sorted(words, key=lambda w: tuple(0 if c == "N" else 1 for c in w))


def enumerate_paths(n: int) -> list[str]:
    validate_order(n)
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


def area_word(word: str) -> tuple[int, ...]:
    n = len(word) // 2
    x = y = 0
    result = []
    for step in word:
        if step == "N":
            capacity = y if y < n else 2 * n - y
            result.append(capacity - x)
            y += 1
        else:
            x += 1
    return tuple(result)


def area(word: str) -> int:
    return sum(area_word(word))


def e_before(word: str) -> list[int]:
    result = []
    east = 0
    for step in word:
        if step == "E":
            east += 1
        else:
            result.append(east)
    return result


def area_vector_b(word: str) -> list[int]:
    lam = e_before(word)
    n = len(lam)
    if n % 4 in (0, 3):
        return [lam[i] - i - 1 for i in range(n)]
    return [lam[i] - i - 1 for i in range(n - 1)] + [n + 1 - lam[-1]]


def spell_plus(mu: list[int], j: int, reverse: bool = False) -> str:
    sequence = reversed(mu) if reverse else mu
    return "".join("N" if value == j else "E" if value == j + 1 else ""
                   for value in sequence)


def spell_minus(mu: list[int], j: int, reverse: bool = False) -> str:
    sequence = reversed(mu) if reverse else mu
    return "".join("N" if value == -j else "E" if value == -j - 1 else ""
                   for value in sequence)


def zeta_b(word: str) -> str:
    mu = area_vector_b(word)
    n = len(mu)
    pieces = []
    for j in range(2 * n, 0, -1):
        pieces.append(spell_minus(mu, j, True))
        pieces.append(spell_plus(mu, j))
    pieces.append(spell_minus(mu, 0, True))
    pieces.append(("N" + spell_plus(mu, 0))[:-1])
    image = "".join(pieces)
    require(len(image) == 2 * n, (word, mu, image))
    return image


def area_vector_c(word: str) -> list[int]:
    return [i - east for i, east in enumerate(e_before(word), start=1)]


def zeta_c(word: str) -> str:
    a = area_vector_c(word)
    n = len(a)
    output = []
    for i in range(n, -1, -1):
        for value in a:
            if value == -i - 1:
                output.append("E")
            elif value == -i:
                output.append("N")
        for value in reversed(a):
            if value == i + 1:
                output.append("E")
            elif value == i:
                output.append("N")
    image = "".join(output)
    require(len(image) == 2 * n, (word, a, image))
    return image


def source_word(n: int, family: str) -> str:
    validate_order(n)
    require(family in ("zero", "full", "near_full"), family)
    if family == "zero":
        return "N" * n + "E" * n
    if family == "full":
        return "EN" * n
    require(n >= 2, (family, n))
    return "EN" * (n - 2) + "EENN"


def endpoint_word(n: int, family: str) -> str:
    validate_order(n)
    if family == "zero":
        return "NE" * n
    if family == "full":
        return "N" * (2 * n)
    require(family == "near_full" and n >= 2, (family, n))
    return "N" * (2 * n - 1) + "E"


def cross_image_word(n: int, family: str) -> str:
    if family in ("zero", "full"):
        return endpoint_word(n, family)
    require(family == "near_full" and n >= 2, (family, n))
    return "N" * (n - 1) + "E" + "N" * n


def expected_lambda(n: int, family: str) -> list[int]:
    if family == "zero":
        return [0] * n
    if family == "full":
        return list(range(1, n + 1))
    require(family == "near_full" and n >= 2, (family, n))
    return list(range(1, n - 1)) + [n, n]


def expected_mu_b(n: int, family: str) -> list[int]:
    lam = expected_lambda(n, family)
    ordinary_last = n % 4 in (0, 3)
    if family == "zero":
        first = [-(i + 1) for i in range(n - 1)]
        last = -n if ordinary_last else n + 1
    elif family == "full":
        first = [0] * (n - 1)
        last = 0 if ordinary_last else 1
    else:
        require(n >= 2, (family, n))
        first = [0] * (n - 2) + [1]
        last = 0 if ordinary_last else 1
    answer = first + [last]
    require(len(answer) == n, (n, family, answer))
    require(all(answer[i] == lam[i] - i - 1 for i in range(n - 1)),
            (n, family, lam, answer))
    require(answer[-1] == (lam[-1] - n if ordinary_last else n + 1 - lam[-1]),
            (n, family, lam, answer))
    return answer


def expected_cross_area(n: int, family: str) -> int:
    if family == "zero":
        return 0
    if family == "full":
        return n * n
    require(family == "near_full" and n >= 2, (family, n))
    return n * n - n - 1


def necessary_partner_value(n: int, family: str) -> int:
    if family == "zero":
        return n * n
    if family == "full":
        return 0
    require(family == "near_full" and n >= 2, (family, n))
    return 1


def near_full_area_certificate(n: int, image: str) -> dict:
    require(n >= 2 and image == cross_image_word(n, "near_full"), (n, image))
    values = list(area_word(image))
    first = list(range(n - 1))
    middle = [n - 2, n - 1]
    tail = list(range(n - 2, 0, -1))
    require(values == first + middle + tail, (n, values, first, middle, tail))
    first_sum = (n - 1) * (n - 2) // 2
    middle_sum = 2 * n - 3
    tail_sum = (n - 1) * (n - 2) // 2
    total = first_sum + middle_sum + tail_sum
    require(total == n * n - n - 1 == area(image), (n, total))
    return {
        "area_vector_rule": "first=0,...,n-2; middle=n-2,n-1; tail=n-2,...,1",
        "first_triangle": first_sum,
        "middle_sum": middle_sum,
        "second_triangle": tail_sum,
        "total": total,
        "closed_form": "n^2-n-1",
        "coarea_closed_form": "n+1",
    }


def family_replay(n: int, family: str) -> dict:
    source = source_word(n, family)
    require(len(source) == 2 * n and source.count("N") == n and source.count("E") == n,
            (n, family, source))
    lam = e_before(source)
    mu = area_vector_b(source)
    require(lam == expected_lambda(n, family), (n, family, lam))
    require(mu == expected_mu_b(n, family), (n, family, mu, expected_mu_b(n, family)))
    b_image = zeta_b(source)
    c_image = zeta_c(source)
    require(b_image == endpoint_word(n, family), (n, family, b_image))
    require(c_image == cross_image_word(n, family), (n, family, c_image))
    original_area = area(b_image)
    cross_area = area(c_image)
    expected_original = n * n if family == "full" else n * n - 1 if family == "near_full" else 0
    require(original_area == expected_original, (n, family, original_area))
    require(cross_area == expected_cross_area(n, family), (n, family, cross_area))
    coarea = n * n - cross_area
    necessary = necessary_partner_value(n, family)
    if family == "near_full":
        require(coarea == n + 1 and coarea != necessary, (n, coarea, necessary))
        area_certificate = near_full_area_certificate(n, c_image)
    else:
        require(coarea == necessary, (n, family, coarea, necessary))
        area_certificate = None
    return {
        "order": n,
        "family": family,
        "mod4_branch": "ordinary_last_entry" if n % 4 in (0, 3) else "special_last_entry",
        "source_word": source,
        "lambda_e_before_each_n": lam,
        "mu_b": mu,
        "mu_b_closed_form_matches": True,
        "zeta_b_image": b_image,
        "zeta_c_image": c_image,
        "source_is_unique_zeta_b_preimage": True,
        "original_area": original_area,
        "cross_raw_area": cross_area,
        "cross_coarea": coarea,
        "necessary_partner_value": necessary,
        "raw_area_necessary_endpoint_passes": cross_area == necessary,
        "coarea_necessary_endpoint_passes": coarea == necessary,
        "near_full_obstruction": family == "near_full" and coarea != 1,
        "near_full_area_certificate": area_certificate,
    }


def first_asymmetry(counter: Counter) -> list[int] | None:
    for (a, s), multiplicity in sorted(counter.items()):
        if multiplicity != counter[s, a]:
            return [a, s, multiplicity, counter[s, a]]
    return None


def verify_order(n: int) -> dict:
    validate_order(n)
    require(n <= EXHAUSTIVE_MAX_ORDER, n)
    words = balanced_words(n)
    paths = enumerate_paths(n)
    require(len(words) == len(paths) == math.comb(2 * n, n), (n, len(words), len(paths)))
    b_images = [zeta_b(word) for word in words]
    c_images = [zeta_c(word) for word in words]
    require(len(set(b_images)) == len(words) and set(b_images) == set(paths),
            (n, "zeta_B image mismatch"))
    require(len(set(c_images)) == len(words) and set(c_images) == set(paths),
            (n, "zeta_C image mismatch"))
    inverse_b = {image: word for image, word in zip(b_images, words)}
    joint = Counter()
    raw_joint = Counter()
    for path in paths:
        source = inverse_b[path]
        cross = zeta_c(source)
        original_area = area(path)
        cross_area = area(cross)
        raw_joint[original_area, cross_area] += 1
        joint[original_area, n * n - cross_area] += 1
    for family in ("zero", "full") + (("near_full",) if n >= 2 else ()):
        row = family_replay(n, family)
        path = endpoint_word(n, family)
        require(inverse_b[path] == source_word(n, family), (n, family, inverse_b[path]))
        require(joint[row["original_area"], row["cross_coarea"]] == 1,
                (n, family, row))
        if family == "near_full":
            require(joint[n * n - 1, 1] == 0, (n, "forced near-full cell is empty"))
    symmetric = first_asymmetry(joint) is None
    require(symmetric == (n == 1), (n, first_asymmetry(joint)))
    return {
        "order": n,
        "balanced_words_checked": len(words),
        "path_objects_checked": len(paths),
        "distinct_zeta_b_images": len(set(b_images)),
        "distinct_zeta_c_images": len(set(c_images)),
        "cross_zeta_composites_checked": len(paths),
        "coarea_joint_cells": len(joint),
        "coarea_joint_is_symmetric": symmetric,
        "coarea_first_asymmetry": first_asymmetry(joint),
        "raw_area_first_asymmetry": first_asymmetry(raw_joint),
        "near_full_cell": None if n == 1 else [n * n - 1, n + 1],
        "near_full_cell_coefficient": None if n == 1 else joint[n * n - 1, n + 1],
        "necessary_near_full_cell_coefficient": None if n == 1 else joint[n * n - 1, 1],
        "saved_target_compared": False,
    }


def metadata() -> dict:
    return {
        "round": 185,
        "section": 191,
        "date": "2026-12-07",
        "title": "Cross-type zeta coarea near-full-fiber obstruction",
        "scope": (
            "Only Phi_CB=zeta_C o zeta_B^{-1} and its raw-area and symmetry-forced coarea readouts are audited. "
            "No weighted, reversed-orientation, complemented-family scan, or endpoint patch is proposed."
        ),
        "literature": [
            {
                "authors": "Robin Sulzgruber and Marko Thiel",
                "work": "Type C parking functions and a zeta map",
                "used_for": "The published Type C zeta spelling rule and bijection",
                "url": "https://arxiv.org/abs/1411.3885",
            },
            {
                "authors": "Robin Sulzgruber and Marko Thiel",
                "work": "On parking functions and the zeta map in types B, C and D",
                "used_for": "The published Type B area vector, congruence branch, zeta spelling rule, and bijection",
                "url": "https://arxiv.org/abs/1609.03128",
            },
        ],
        "target_file_read": False,
        "saved_target_compared": False,
        "solver_used": False,
        "opposite_cross_type_orientation_scanned": False,
        "weighted_or_endpoint_patched_variants_scanned": False,
        "third_party_full_text_added_to_repository": False,
        "github_uploaded": False,
        "old_formal_witnesses_modified": False,
    }


def arbitrary_order_theorem() -> dict:
    return {
        "fixed_transport": (
            "Phi_CB=zeta_C o zeta_B^{-1} on shifted ballot paths. The raw readout is area(Phi_CB(D)); "
            "the unique zero and full area fibers force the coarea readout s_CB(D)=n^2-area(Phi_CB(D))."
        ),
        "zero_full_sources": (
            "For every n>=1, zeta_B(N^n E^n)=(NE)^n and zeta_C(N^n E^n)=(NE)^n; also "
            "zeta_B((EN)^n)=N^(2n) and zeta_C((EN)^n)=N^(2n). Both congruence branches of mu_B are included. "
            "Thus raw area fails at zero and full, while coarea has its necessary values n^2 and 0."
        ),
        "near_full_source_and_transport": (
            "For every n>=2, put W_n=(EN)^(n-2)E^2N^2. The Type B vector is (0^(n-2),1,0) when n mod 4 is 0 or 3, "
            "and (0^(n-2),1,1) otherwise. The spelling rules give zeta_B(W_n)=N^(2n-1)E=H_n and "
            "zeta_C(W_n)=N^(n-1)EN^n. Hence Phi_CB(H_n)=N^(n-1)EN^n."
        ),
        "near_full_area_formula": (
            "The area vector of N^(n-1)EN^n is (0,...,n-2,n-2,n-1,n-2,...,1). Its sum is "
            "(n-1)(n-2)/2+(2n-3)+(n-1)(n-2)/2=n^2-n-1. Therefore s_CB(H_n)=n+1."
        ),
        "conclusion": (
            "For every n>=2, H_n is the unique path of area n^2-1, so q,t symmetry forces every area partner "
            "to have value 1 on H_n. The fixed cross-type coarea instead has value n+1, hence is not an area partner. "
            "The raw-area readout is separately excluded for every n>=1 by the zero and full endpoints."
        ),
        "coarea_excluded_for_all_n_at_least": 2,
        "raw_area_excluded_for_all_n_at_least": 1,
        "finite_enumeration_used_in_proof": False,
        "saved_target_used": False,
        "solver_used": False,
    }


def build_analysis() -> dict:
    finite = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    families = [family_replay(n, family)
                for n in FORMULA_REPLAY_ORDERS for family in ("zero", "full")]
    families.extend(family_replay(n, "near_full")
                    for n in FORMULA_REPLAY_ORDERS if n >= 2)
    total = sum(row["balanced_words_checked"] for row in finite)
    require(total == 1274, total)
    require(len(families) == 35, len(families))
    require(all(row["coarea_joint_is_symmetric"] == (row["order"] == 1)
                for row in finite), finite)
    require(all(row["near_full_obstruction"] for row in families
                if row["family"] == "near_full"), families)
    return {
        "metadata": metadata(),
        "arbitrary_order_theorem": arbitrary_order_theorem(),
        "finite_verification": finite,
        "closed_form_family_replays": families,
        "summary": {
            "cross_type_coarea_excluded_for_all_n_at_least": 2,
            "cross_type_raw_area_excluded_for_all_n_at_least": 1,
            "exhaustive_orders": list(range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "balanced_words_checked_per_order_sum": total,
            "path_objects_checked_per_order_sum": total,
            "cross_zeta_composites_checked": total,
            "coarea_joint_cells_total": sum(row["coarea_joint_cells"] for row in finite),
            "near_full_forced_cell_checks": sum(n >= 2 for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)),
            "closed_form_family_replay_orders": list(FORMULA_REPLAY_ORDERS),
            "closed_form_family_records": len(families),
            "saved_target_coefficients_used": False,
            "solver_used": False,
            "opposite_cross_type_orientation_scanned": False,
            "weighted_or_endpoint_patched_variants_scanned": False,
            "natural_area_partner_constructed": False,
            "actual_individual_second_exponent_identified": False,
            "arbitrary_order_saved_target_proved": False,
            "complete_target_decomposition_constructed": False,
            "original_problem_solved": False,
        },
        "evidence_boundary": {
            "arbitrary_order": (
                "The exclusion follows from explicit source words, the two published spelling rules, uniqueness "
                "of the near-full area fiber, and q,t symmetry. Exhaustion through order six and family replays "
                "through order fifty are checks, not the proof."
            ),
            "scope": (
                "Only the fixed Type-B-to-Type-C zeta transport and its raw/coarea readouts are excluded. "
                "No statement covers the opposite orientation, every composition of zeta maps, nonlinear "
                "functionals, or future independent constructions."
            ),
            "original_problem": (
                "No natural area partner, individual second exponent, saved-target decomposition, or q,t symmetry "
                "mechanism is constructed. The original problem remains unsolved."
            ),
        },
    }


def main() -> None:
    sys.stdout.buffer.write(canonical_bytes(build_analysis()))


if __name__ == "__main__":
    main()
