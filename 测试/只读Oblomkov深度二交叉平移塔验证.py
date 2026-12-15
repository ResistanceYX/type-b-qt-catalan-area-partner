#!/usr/bin/env python3
"""Independent round-257 verifier; no project modules are imported.

Every balanced word is filtered and sorted independently.  Coordinates, dinv,
ordered crossings, the shifted Catalan recurrence, and its explicit Catalan
tail are rebuilt from their definitions.  The saved target is read only by
--verify after fresh construction, never to manufacture a formula.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import itertools
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-crossing-shift-tower.json"
ROUND = 257
SECTION = 263
SUFFIX_ORDERS = tuple(range(4))
WORD_ORDERS = tuple(range(7))
TAIL_EXTRA_LEVELS = 2
ELL_REPLAY_ORDERS = tuple(range(1, 9))


class VerificationError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def canonical_bytes(payload) -> bytes:
    return (json.dumps(payload, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


@lru_cache(maxsize=None)
def heights(word: str) -> tuple:
    value = 0
    answer = [0]
    for bit in word:
        value += 1 if bit == "1" else -1
        answer.append(value)
    return tuple(answer)


@lru_cache(maxsize=None)
def dyck_words(n: int) -> tuple:
    """Filter and sort every balanced binary word, independently of the project."""
    require(type(n) is int and n >= 0, n)
    if n == 0:
        return ("",)
    answer = []
    for bits in itertools.product("01", repeat=2 * n):
        if bits.count("1") != n:
            continue
        word = "".join(bits)
        path = heights(word)
        if path[-1] == 0 and min(path) >= 0:
            answer.append(word)
    return tuple(sorted(answer))


@lru_cache(maxsize=None)
def b_values(word: str) -> tuple:
    answer = []
    zeros = 0
    for bit in word:
        if bit == "0":
            zeros += 1
        else:
            answer.append(len(answer) + 1 - zeros)
    return tuple(answer)


@lru_cache(maxsize=None)
def dyck_components(word: str) -> tuple:
    path = heights(word)
    require(path[-1] == 0 and min(path) >= 0, word)
    cuts = [index for index, value in enumerate(path) if value == 0]
    return tuple(word[cuts[i]:cuts[i + 1]]
                 for i in range(len(cuts) - 1))


def components(word: str) -> int:
    return len(dyck_components(word))


def total_excess(word: str) -> int:
    return len(word) // 2 - components(word)


@lru_cache(maxsize=None)
def ell(word: str) -> int:
    coordinates = b_values(word)
    n = len(coordinates)
    dinv = sum(coordinates[i] - coordinates[j] in (0, 1)
               for i in range(n) for j in range(i + 1, n))
    return n * (n - 1) // 2 - dinv


def cross_words(left: str, right: str) -> int:
    a, b = b_values(left), b_values(right)
    dinv = sum(u - v in (0, 1) for u in a for v in b)
    return len(a) * len(b) - dinv


@lru_cache(maxsize=None)
def catalan(n: int) -> int:
    require(type(n) is int and n >= 0, n)
    return math.comb(2 * n, n) // (n + 1)


def height_counts(word: str):
    dyck_components(word)
    return collections.Counter(b_values(word))


def height_functional(word: str, weight) -> int:
    dyck_components(word)
    return sum(weight(t) for t in b_values(word))


def tail_level(Z: str) -> int:
    coordinates = b_values(Z)
    return max(coordinates, default=0) + 1


def schedule_values(Z: str, W: str, k: int = 0) -> tuple:
    require(type(k) is int and k >= 0, k)
    counts = height_counts(Z)
    hZ = len(Z) // 2
    excess = left = right = 0
    for t in b_values(W):
        excess += 1 - int(t + k == 1)
        left += hZ - counts[t + k] - counts[t + k + 1]
        right += hZ - counts[t + k] - counts[t + k - 1]
    require(min(excess, left, right) >= 0, (Z, W, k, excess, left, right))
    return excess, left, right


def sparse_polynomial(poly) -> list:
    return [list(row) for row in poly]


def polynomial_counter(poly):
    answer = collections.Counter()
    for e, x, y, coefficient in poly:
        require(type(coefficient) is int and coefficient > 0, poly)
        answer[(e, x, y)] += coefficient
    return answer


def canonical_polynomial(counter) -> tuple:
    rows = [(key[0], key[1], key[2], value)
            for key, value in counter.items() if value]
    return tuple(sorted(rows))


@lru_cache(maxsize=None)
def tower_polynomial(Z: str, k: int, n: int) -> tuple:
    dyck_components(Z)
    require(type(k) is int and k >= 0 and type(n) is int and n >= 0, (Z, k, n))
    hZ = len(Z) // 2
    if k >= tail_level(Z):
        return ((n, n * hZ, n * hZ, catalan(n)),)
    if n == 0:
        return ((0, 0, 0, 1),)
    counts = height_counts(Z)
    shift = (int(k > 0), hZ - counts[k + 1] - counts[k + 2],
             hZ - counts[k + 1] - counts[k])
    require(min(shift) >= 0, (Z, k, shift))
    answer = collections.Counter()
    for r in range(n):
        for left_key, left_coefficient in polynomial_counter(tower_polynomial(Z, k + 1, r)).items():
            for right_key, right_coefficient in polynomial_counter(tower_polynomial(Z, k, n - 1 - r)).items():
                key = tuple(left_key[i] + right_key[i] + shift[i] for i in range(3))
                answer[key] += left_coefficient * right_coefficient
    return canonical_polynomial(answer)


def enumerated_polynomial(Z: str, k: int, n: int) -> tuple:
    require(type(k) is int and k >= 0 and type(n) is int and n >= 0, (Z, k, n))
    answer = collections.Counter(schedule_values(Z, W, k) for W in dyck_words(n))
    return canonical_polynomial(answer)


def rotated_first_return_value(A: str) -> tuple:
    factors = dyck_components(A)
    require(factors, A)
    W = factors[0][1:-1]
    A0 = "".join(factors[1:])
    rotated = A0 + W
    return ell(rotated) + len(W) // 2 + total_excess(A0), W, A0, rotated


def crossing_tower_replay() -> dict:
    suffix_rows = []
    total_words = total_distributions = total_rows = 0
    total_tail_distributions = 0
    for hZ in SUFFIX_ORDERS:
        for Z in dyck_words(hZ):
            digest = hashlib.sha256()
            base_rows = []
            level_count = tail_level(Z) + TAIL_EXTRA_LEVELS + 1
            words_checked = distributions = row_count = tail_distributions = 0
            for k in range(level_count):
                for n in WORD_ORDERS:
                    direct = enumerated_polynomial(Z, k, n)
                    predicted = tower_polynomial(Z, k, n)
                    require(direct == predicted, (Z, k, n, direct, predicted))
                    require(sum(row[3] for row in direct) == catalan(n),
                            (Z, k, n, direct))
                    digest.update(canonical_bytes({
                        "Z": Z, "k": k, "n": n, "polynomial": direct,
                    }))
                    words_checked += len(dyck_words(n))
                    distributions += 1
                    row_count += len(direct)
                    tail_distributions += int(k >= tail_level(Z))
                    if k == 0:
                        for W in dyck_words(n):
                            values = schedule_values(Z, W)
                            require(values == (total_excess(W), cross_words(Z, W),
                                               cross_words(W, Z)),
                                    (Z, W, values))
                        base_rows.append({
                            "semilength": n,
                            "polynomial": sparse_polynomial(direct),
                        })
            suffix_rows.append({
                "Z": Z, "semilength": hZ,
                "maximum_coordinate": max(b_values(Z), default=0),
                "tail_level": tail_level(Z), "shift_levels": level_count,
                "word_checks": words_checked, "distribution_checks": distributions,
                "tail_distribution_checks": tail_distributions,
                "distribution_rows": row_count, "rows_sha256": digest.hexdigest(),
                "base_polynomials": base_rows,
            })
            total_words += words_checked
            total_distributions += distributions
            total_rows += row_count
            total_tail_distributions += tail_distributions
    return {
        "suffix_orders": list(SUFFIX_ORDERS), "word_orders": list(WORD_ORDERS),
        "tail_extra_levels": TAIL_EXTRA_LEVELS,
        "suffixes": len(suffix_rows), "word_checks": total_words,
        "distribution_checks": total_distributions,
        "tail_distribution_checks": total_tail_distributions,
        "distribution_rows": total_rows, "rows": suffix_rows,
        "all_height_linear_ordered_cross_values_match": True,
        "all_shift_tower_polynomials_match_direct_enumeration": True,
        "all_explicit_Catalan_tails_match_direct_enumeration": True,
        "finite_replay_not_the_proof_of_arbitrary_height_schedule_theorems": True,
    }


def rotated_ell_replay() -> dict:
    digest = hashlib.sha256()
    checks = 0
    for n in ELL_REPLAY_ORDERS:
        for A in dyck_words(n):
            predicted, W, A0, rotated = rotated_first_return_value(A)
            direct = ell(A)
            require(predicted == direct, (A, W, A0, rotated, direct, predicted))
            digest.update(canonical_bytes({
                "A": A, "W": W, "A0": A0, "rotated": rotated, "ell": direct,
            }))
            checks += 1
    return {
        "orders": list(ELL_REPLAY_ORDERS), "checks": checks,
        "rows_sha256": digest.hexdigest(),
        "all_rotated_first_return_values_match": True,
        "finite_replay_not_the_proof_of_arbitrary_rotated_ell_law": True,
    }


def height_multiset_obstruction() -> dict:
    left, right = "101100", "110010"
    b_left, b_right = b_values(left), b_values(right)
    ell_left, ell_right = ell(left), ell(right)
    require(sorted(b_left) == sorted(b_right), (b_left, b_right))
    require(ell_left != ell_right, (left, right, ell_left, ell_right))
    joint_rows = []
    for hZ in SUFFIX_ORDERS:
        for Z in dyck_words(hZ):
            values_left = schedule_values(Z, left)
            values_right = schedule_values(Z, right)
            require(values_left == values_right, (Z, values_left, values_right))
            joint_rows.append({"Z": Z, "joint_e_XZ_XR": list(values_left)})
    return {
        "words": [left, right],
        "coordinates": [list(b_left), list(b_right)],
        "sorted_coordinates_equal": True,
        "ell_values": [ell_left, ell_right],
        "joint_height_linear_values_checked": joint_rows,
        "ell_is_a_height_linear_functional": False,
        "reason": "Every height-linear functional has the same value on identical b-coordinate multisets, but ell differs.",
        "crossing_tower_does_not_close_full_ell_kernel": True,
        "does_not_negate_future_order_sensitive_or_cut_marked_recursion": True,
    }


def star_example(replay: dict) -> dict:
    row = next(item for item in replay["rows"] if item["Z"] == "10")
    polynomials = row["base_polynomials"]
    require(row["tail_level"] == 2, row)
    order_two = next(item["polynomial"] for item in polynomials
                     if item["semilength"] == 2)
    order_three = next(item["polynomial"] for item in polynomials
                       if item["semilength"] == 3)
    require(order_two == [[0, 0, 0, 1], [1, 1, 0, 1]], order_two)
    require(order_three == [[0, 0, 0, 1], [1, 1, 0, 2],
                            [2, 2, 0, 1], [2, 2, 1, 1]], order_three)
    return {
        "Z": "10", "tail_level": 2,
        "closed_form": "Theta_star=1/(1-z/(1-z*v*x*C(z*v*x*y)))",
        "Catalan_equation": "C(u)=1+u*C(u)^2",
        "order_two_factored": "z^2*(1+v*x)",
        "order_three_factored": "z^3*(1+2*v*x+v^2*x^2*(1+y))",
        "order_two_polynomial": order_two,
        "order_three_polynomial": order_three,
        "closed_form_is_for_h_e_and_ordered_crossings_not_ell": True,
    }


def build_analysis() -> dict:
    tower = crossing_tower_replay()
    rotated = rotated_ell_replay()
    obstruction = height_multiset_obstruction()
    star = star_example(tower)
    summary = {
        "ordered_crossings_are_height_linear_for_arbitrary_Z_W_proved": True,
        "joint_h_e_ordered_crossing_Catalan_shift_tower_proved": True,
        "finite_explicit_Catalan_tail_for_every_fixed_Z_proved": True,
        "rotated_first_return_ell_law_proved": True,
        "ell_is_height_linear": False,
        "full_ell_and_ordered_crossing_tower_closed": False,
        "full_source_actual_kernel_Catalan_recursion_proved": False,
        "cross_defect_Catalan_telescope_closed": False,
        "arbitrary_component_defect_vanishing_proved": False,
        "defect_seven_arbitrary_order_identity_or_closed_form_proved": False,
        "short_Gaussian_formula_proved": False,
        "tower_distribution_checks": tower["distribution_checks"],
        "tower_word_checks": tower["word_checks"],
        "original_problem_solved": False,
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {
        "schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "arbitrary height-linear ordered-crossing laws, a finite Catalan-tailed joint h/e/crossing generating recursion, rotated first-return ell law, and an exact order-sensitivity obstruction",
        "crossing_shift_tower_replay": tower,
        "rotated_first_return_ell_replay": rotated,
        "height_multiset_obstruction": obstruction,
        "star_closed_form_example": star,
        "summary": summary,
        "exact_formula": {
            "height_functional": "H_rho(W)=sum_(t in b(W)) rho(t); H_rho(1W0)=rho(1)+H_(rho+)(W), rho+(t)=rho(t+1)",
            "lambda": "lambda_Z(t)=h(Z)-N_Z(t)-N_Z(t+1); X(Z,W)=H_lambda_Z(W)",
            "mu": "mu_Z(t)=h(Z)-N_Z(t)-N_Z(t-1); X(W,Z)=H_mu_Z(W)",
            "excess": "epsilon(t)=1-1_(t=1); e(W)=H_epsilon(W)",
            "Theta": "Theta_Z,k=sum_W z^h(W) v^H_epsilon_k(W) x^H_lambda_Z,k(W) y^H_mu_Z,k(W)",
            "recursion": "Theta_Z,k=1+z*x^(lambda_Z(k+1))*y^(mu_Z(k+1))*v^(1-1_(k=0))*Theta_Z,k+1*Theta_Z,k",
            "tail": "k>=1+max b(Z) (or k>=1 for empty Z): Theta_Z,k=C(z*v*(x*y)^h(Z)), C(u)=1+u*C(u)^2",
            "rotated_ell": "A=(1W0)A0: ell(A)=ell(A0 W)+h(W)+e(A0)",
            "obstruction": "b(101100)=(1,1,2), b(110010)=(1,2,1), but ell values are 2 and 1",
        },
        "scope_boundary": [
            "The height-linear crossing formulas and the shifted Catalan recursion are proved for arbitrary Dyck words and every fixed suffix Z; finite rows are only replays.",
            "The base level k=0 tracks h(W), e(W), X(Z,W), and X(W,Z) jointly. Shifted levels are auxiliary schedule states, not claims about unshifted physical crossings.",
            "The recursion has an explicit ordinary Catalan tail after the finite height range of Z, so it is not merely an unbounded finite-grid fit.",
            "ell is order-sensitive and is not in the height-linear tower. The rotated ell law identifies a cut-marked concatenation state that remains to be coupled.",
            "No full source/actual kernel recursion, cross-defect Catalan telescope, arbitrary component-defect vanishing, defect-seven arbitrary-order closure, or short Gaussian formula is proved here.",
            "General fixed (j,a), fixed (j,a,S), global zero defect, the common target value, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, a natural area partner, and the original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 257)),
        "safety_and_honesty": [
            "Branch 01 and every round <=256 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only coordinates, explicit Catalan recurrences, and exact integer arithmetic are used.",
        ],
    }


def write_new(result: dict, path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    require(not path.exists(), f"refuse to overwrite existing witness: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(canonical_bytes(result))


def verify_witness(path=DEFAULT_WITNESS) -> None:
    path = Path(path)
    raw = path.read_bytes()
    saved = json.loads(raw)
    require(raw == canonical_bytes(saved), (str(path), "noncanonical witness"))
    require(saved == build_analysis(), (str(path), "witness differs from fresh construction"))


def main(argv=None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    args = parser.parse_args(argv)
    if args.verify:
        verify_witness(args.witness)
        return
    result = build_analysis()
    raw = canonical_bytes(result)
    if args.write:
        write_new(result, args.witness)
    sys.stdout.buffer.write(raw)


if __name__ == "__main__":
    main()
