#!/usr/bin/env python3
"""Round 160: primitive collisions after joint phase forgetting.

The legal return-phase area polynomial P_w and the unordered signed-height
Laurent polynomial U_w do not jointly determine a balanced word.  For every
n>=4, prepending (10)^(n-4) to either 11100100 or 11011000 gives two primitive
Dyck words with the same P_w and U_w but different phase-labeled orbits.

This module never reads saved q,t targets, never calls a solver, and never
overwrites an existing witness.  Arbitrary-order proofs and finite computation
are recorded separately in the JSON analysis.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-joint-phase-forgetting.json"
EXHAUSTIVE_MAX_ORDER = 8
FAMILY_MIN_ORDER = 4
FAMILY_MAX_ORDER = 50
CONCATENATION_MAX_ORDER = 3

Sparse = tuple[tuple[int, int], ...]
PhaseArea = tuple[tuple[int, int], ...]


class VerificationError(ValueError):
    """A height, phase, primitiveness, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def sparse_json(value: Sparse) -> list[list[int]]:
    return [[exponent, coefficient] for exponent, coefficient in value]


def phase_area_json(value: PhaseArea) -> list[list[int]]:
    return [[phase, area] for phase, area in value]


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_bits(n: int, word: str) -> None:
    validate_order(n)
    require(type(word) is str and len(word) == 2 * n and
            set(word) <= {"0", "1"} and word.count("1") == n, (n, word))


def rotate_left(word: str, amount: int = 1) -> str:
    require(bool(word), "empty rotation")
    amount %= len(word)
    return word[amount:] + word[:amount]


def height_profile(word: str) -> tuple[int, ...]:
    height = 0
    result = [0]
    for bit in word:
        require(bit in {"0", "1"}, word)
        height += 1 if bit == "1" else -1
        result.append(height)
    return tuple(result)


def balanced_words(n: int) -> list[str]:
    validate_order(n)
    result = []
    for ones in itertools.combinations(range(2 * n), n):
        bits = ["0"] * (2 * n)
        for position in ones:
            bits[position] = "1"
        result.append("".join(bits))
    result.sort()
    require(len(result) == math.comb(2 * n, n), n)
    return result


def is_dyck(word: str) -> bool:
    validate_bits(len(word) // 2, word)
    heights = height_profile(word)
    return heights[-1] == 0 and min(heights) >= 0


def dyck_area(word: str) -> int:
    require(is_dyck(word), ("not a Dyck word", word))
    n = len(word) // 2
    numerator = sum(height_profile(word)[:-1]) - n
    require(numerator % 2 == 0, (word, numerator))
    return numerator // 2


def minimum_cut_positions(word: str) -> tuple[int, ...]:
    validate_bits(len(word) // 2, word)
    heights = height_profile(word)
    minimum = min(heights)
    return tuple(phase for phase in range(len(word))
                 if heights[phase] == minimum)


def legal_phase_area_bruteforce(word: str) -> PhaseArea:
    validate_bits(len(word) // 2, word)
    result = []
    for phase in range(len(word)):
        rotated = rotate_left(word, phase)
        if is_dyck(rotated):
            result.append((phase, dyck_area(rotated)))
    return tuple(result)


def return_phase_area_terms(word: str) -> PhaseArea:
    """Return (c,alpha(R^-c w)) for c in the minimum-cut set C(w)."""
    validate_bits(len(word) // 2, word)
    result = []
    for cut in minimum_cut_positions(word):
        rotated = rotate_left(word, cut)
        require(is_dyck(rotated), (word, cut, rotated))
        result.append((cut, dyck_area(rotated)))
    return tuple(result)


def height_polynomial(word: str) -> Sparse:
    """Sparse V_w(z)=sum_(r=0)^(2n-1) z^(h_r)."""
    validate_bits(len(word) // 2, word)
    return tuple(sorted(Counter(height_profile(word)[:-1]).items()))


def merge_polynomials(*polynomials: Sparse) -> Sparse:
    total: Counter[int] = Counter()
    for polynomial in polynomials:
        for exponent, coefficient in polynomial:
            total[exponent] += coefficient
    return tuple(sorted((exponent, coefficient)
                        for exponent, coefficient in total.items() if coefficient))


def signed_orbit_direct(word: str) -> tuple[int, ...]:
    """Compute S(R^-r w) as the signed height sum of each left rotation."""
    validate_bits(len(word) // 2, word)
    return tuple(sum(height_profile(rotate_left(word, phase)))
                 for phase in range(len(word)))


def signed_orbit_from_profile(word: str) -> tuple[int, ...]:
    validate_bits(len(word) // 2, word)
    heights = height_profile(word)[:-1]
    total = sum(heights)
    return tuple(total - len(word) * height for height in heights)


def unordered_from_orbit(orbit: tuple[int, ...]) -> Sparse:
    require(bool(orbit), "empty orbit")
    return tuple(sorted(Counter(orbit).items()))


def unordered_from_height(word: str) -> Sparse:
    """Use U_w(y)=y^H V_w(y^(-2n))."""
    validate_bits(len(word) // 2, word)
    m = len(word)
    total = sum(height_profile(word)[:-1])
    return tuple(sorted((total - m * height, coefficient)
                        for height, coefficient in height_polynomial(word)))


def decode_signed_orbit(orbit: tuple[int, ...]) -> str:
    require(bool(orbit) and len(orbit) % 2 == 0, orbit)
    m = len(orbit)
    bits = []
    for phase, value in enumerate(orbit):
        difference = value - orbit[(phase + 1) % m]
        require(difference % m == 0, orbit)
        step = difference // m
        require(step in {-1, 1}, (orbit, step))
        bits.append("1" if step == 1 else "0")
    word = "".join(bits)
    validate_bits(m // 2, word)
    require(signed_orbit_from_profile(word) == orbit,
            ("decoded orbit mismatch", word, orbit))
    return word


def minimal_rotation_period(word: str) -> int:
    validate_bits(len(word) // 2, word)
    for period in range(1, len(word) + 1):
        if rotate_left(word, period) == word:
            require(len(word) % period == 0, (word, period))
            return period
    raise VerificationError(("missing rotation period", word))


def first_return_components(word: str) -> tuple[str, ...]:
    require(is_dyck(word), ("not a Dyck word", word))
    heights = height_profile(word)
    result = []
    start = 0
    for position in range(1, len(word) + 1):
        if heights[position] == 0:
            result.append(word[start:position])
            start = position
    require(start == len(word) and "".join(result) == word, word)
    return tuple(result)


def verify_order(n: int) -> dict:
    """Exhaustively cross-check definitions; this is finite evidence only."""
    words = balanced_words(n)
    records = hashlib.sha256()
    signed_terms = 0
    legal_terms = 0
    dyck_words = 0
    for word in words:
        direct_orbit = signed_orbit_direct(word)
        closed_orbit = signed_orbit_from_profile(word)
        require(direct_orbit == closed_orbit, word)
        require(decode_signed_orbit(direct_orbit) == word, word)
        height_poly = height_polynomial(word)
        unordered_orbit = unordered_from_orbit(direct_orbit)
        unordered_height = unordered_from_height(word)
        require(unordered_orbit == unordered_height, word)
        cuts = minimum_cut_positions(word)
        legal_direct = legal_phase_area_bruteforce(word)
        legal_cuts = return_phase_area_terms(word)
        require(legal_direct == legal_cuts, word)
        require(tuple(phase for phase, _ in legal_cuts) == cuts, word)
        if is_dyck(word):
            dyck_words += 1
            components = first_return_components(word)
            require(height_polynomial(word) == merge_polynomials(
                *(height_polynomial(component) for component in components)), word)
            require(sum(height_profile(word)[:-1]) == sum(
                sum(height_profile(component)[:-1]) for component in components), word)
        records.update(canonical_bytes([
            word, height_poly, unordered_orbit, legal_cuts, direct_orbit]))
        signed_terms += len(word)
        legal_terms += len(legal_cuts)
    return {
        "n": n,
        "balanced_words_checked": len(words),
        "dyck_words_checked": dyck_words,
        "signed_orbit_terms_checked": signed_terms,
        "unordered_laurent_identity_checks": len(words),
        "height_polynomial_checks": len(words),
        "legal_phase_area_terms_checked": legal_terms,
        "minimum_cut_bijection_checks": len(words),
        "phased_orbit_decode_checks": len(words),
        "records_sha256": records.hexdigest(),
    }


def concatenation_certificate() -> dict:
    """Check V_ab=V_a+V_b and H_ab=H_a+H_b without endpoint subtraction."""
    records = hashlib.sha256()
    pairs = 0
    concatenated_terms = 0
    coefficient_checks = 0
    for left_order in range(1, CONCATENATION_MAX_ORDER + 1):
        for right_order in range(1, CONCATENATION_MAX_ORDER + 1):
            for left in balanced_words(left_order):
                for right in balanced_words(right_order):
                    joined = left + right
                    expected = merge_polynomials(
                        height_polynomial(left), height_polynomial(right))
                    actual = height_polynomial(joined)
                    require(actual == expected, (left, right))
                    left_sum = sum(height_profile(left)[:-1])
                    right_sum = sum(height_profile(right)[:-1])
                    joined_sum = sum(height_profile(joined)[:-1])
                    require(joined_sum == left_sum + right_sum, (left, right))
                    require(unordered_from_height(joined) == unordered_from_orbit(
                        signed_orbit_from_profile(joined)), (left, right))
                    records.update(canonical_bytes([
                        left, right, actual, joined_sum,
                        unordered_from_height(joined)]))
                    pairs += 1
                    concatenated_terms += len(joined)
                    coefficient_checks += len(actual)
    example_left = "10"
    example_right = "10"
    example_joined = example_left + example_right
    require(height_polynomial(example_left) == ((0, 1), (1, 1)), "left example")
    require(height_polynomial(example_joined) == ((0, 2), (1, 2)), "joined example")
    return {
        "orders_on_each_side": [1, CONCATENATION_MAX_ORDER],
        "balanced_concatenation_pairs_checked": pairs,
        "concatenated_height_terms_checked": concatenated_terms,
        "merged_height_coefficients_checked": coefficient_checks,
        "height_sum_additivity_checks": pairs,
        "records_sha256": records.hexdigest(),
        "no_endpoint_subtraction_example": {
            "left": example_left,
            "right": example_right,
            "joined": example_joined,
            "left_height_polynomial": sparse_json(height_polynomial(example_left)),
            "joined_height_polynomial": sparse_json(height_polynomial(example_joined)),
            "formula": "V_10+V_10=V_1010=2+2z; no -1 term",
        },
    }


def family_words(n: int) -> tuple[str, str]:
    require(type(n) is int and n >= FAMILY_MIN_ORDER, n)
    prefix = "10" * (n - 4)
    return prefix + "11100100", prefix + "11011000"


def expected_family_height(n: int) -> Sparse:
    require(type(n) is int and n >= FAMILY_MIN_ORDER, n)
    return ((0, n - 3), (1, n - 1), (2, 3), (3, 1))


def expected_family_unordered(n: int) -> Sparse:
    require(type(n) is int and n >= FAMILY_MIN_ORDER, n)
    return tuple(sorted(((n + 8, n - 3), (8 - n, n - 1),
                         (8 - 3 * n, 3), (8 - 5 * n, 1))))


def expected_family_phase_area(n: int) -> PhaseArea:
    require(type(n) is int and n >= FAMILY_MIN_ORDER, n)
    return tuple((2 * j, 4) for j in range(n - 3))


def verify_family_order(n: int) -> dict:
    first, second = family_words(n)
    words = (first, second)
    expected_height = expected_family_height(n)
    expected_unordered = expected_family_unordered(n)
    expected_phase_area = expected_family_phase_area(n)
    orbits = []
    records = []
    for word in words:
        require(is_dyck(word) and dyck_area(word) == 4, (n, word))
        require(sum(height_profile(word)[:-1]) == n + 8, (n, word))
        require(height_polynomial(word) == expected_height, (n, word))
        direct_orbit = signed_orbit_direct(word)
        closed_orbit = signed_orbit_from_profile(word)
        require(direct_orbit == closed_orbit, (n, word))
        require(decode_signed_orbit(direct_orbit) == word, (n, word))
        require(unordered_from_orbit(direct_orbit) == expected_unordered, (n, word))
        require(unordered_from_height(word) == expected_unordered, (n, word))
        require(return_phase_area_terms(word) == expected_phase_area, (n, word))
        require(legal_phase_area_bruteforce(word) == expected_phase_area, (n, word))
        require(first_return_components(word) ==
                ("10",) * (n - 4) + (word[-8:],), (n, word))
        require(minimal_rotation_period(word) == 2 * n, (n, word))
        orbits.append(direct_orbit)
        records.append([word, direct_orbit, height_polynomial(word),
                        return_phase_area_terms(word), first_return_components(word)])
    require(first != second and orbits[0] != orbits[1], n)
    require(unordered_from_orbit(orbits[0]) ==
            unordered_from_orbit(orbits[1]), n)
    return {
        "n": n,
        "words": [first, second],
        "height_sum": n + 8,
        "ordinary_area": 4,
        "height_polynomial": sparse_json(expected_height),
        "unordered_laurent_polynomial": sparse_json(expected_unordered),
        "return_phase_area_terms": phase_area_json(expected_phase_area),
        "first_return_component_lengths": [2] * (n - 4) + [8],
        "minimum_rotation_periods": [2 * n, 2 * n],
        "primitive_words": True,
        "phased_orbits_distinguish": True,
        "unordered_orbits_collide": True,
        "joint_return_area_and_unordered_data_collide": True,
        "records_sha256": hashlib.sha256(canonical_bytes(records)).hexdigest(),
    }


def family_certificate() -> dict:
    rows = [verify_family_order(n)
            for n in range(FAMILY_MIN_ORDER, FAMILY_MAX_ORDER + 1)]
    return {
        "order_interval": [FAMILY_MIN_ORDER, FAMILY_MAX_ORDER],
        "orders_checked": len(rows),
        "primitive_word_pairs_checked": len(rows),
        "primitive_words_checked": 2 * len(rows),
        "word_bits_checked": sum(4 * n for n in range(FAMILY_MIN_ORDER,
                                                       FAMILY_MAX_ORDER + 1)),
        "signed_orbit_terms_checked": sum(4 * n for n in range(FAMILY_MIN_ORDER,
                                                                FAMILY_MAX_ORDER + 1)),
        "return_phase_area_terms_checked": sum(2 * (n - 3) for n in range(
            FAMILY_MIN_ORDER, FAMILY_MAX_ORDER + 1)),
        "joint_collision_pairs_checked": len(rows),
        "phased_orbit_distinction_checks": len(rows),
        "rows": rows,
    }


def detailed_examples() -> dict:
    first, second = family_words(4)
    first_orbit = signed_orbit_direct(first)
    second_orbit = signed_orbit_direct(second)
    require(first_orbit == (12, 4, -4, -12, -4, 4, -4, 4), first_orbit)
    require(second_orbit == (12, 4, -4, 4, -4, -12, -4, 4), second_orbit)
    require(tuple(a - b for a, b in zip(first_orbit, second_orbit)) ==
            (0, 0, 0, -16, 0, 16, 0, 0), "base orbit difference")
    require(height_polynomial(first) == height_polynomial(second) ==
            ((0, 1), (1, 3), (2, 3), (3, 1)), "base height collision")
    require(return_phase_area_terms(first) == return_phase_area_terms(second) ==
            ((0, 4),), "base legal phase collision")
    return {
        "fourth_order_base_collision": {
            "words": [first, second],
            "ordinary_areas": [4, 4],
            "height_sums": [12, 12],
            "height_polynomial": sparse_json(height_polynomial(first)),
            "height_polynomial_formula": "V_u(z)=V_v(z)=1+3z+3z^2+z^3=(1+z)^3",
            "unordered_laurent_polynomial": sparse_json(unordered_from_orbit(first_orbit)),
            "unordered_laurent_formula": "U_u(y)=U_v(y)=y^-12+3y^-4+3y^4+y^12",
            "return_phase_area_terms": [[0, 4]],
            "return_phase_area_formula": "P_u(x,q)=P_v(x,q)=q^4",
            "signed_orbits": [list(first_orbit), list(second_orbit)],
            "signed_orbit_difference": [a - b for a, b in zip(first_orbit, second_orbit)],
            "phased_orbits_distinguish": True,
            "joint_data_collide": True,
        },
        "fifth_order_prefixed_example": {
            "words": list(family_words(5)),
            "height_polynomial_formula": "2+4z+3z^2+z^3",
            "return_phase_area_formula": "q^4*(1+x^2)",
            "first_return_component_lengths": [2, 8],
            "minimum_rotation_period": 10,
        },
    }


def build_analysis() -> dict:
    exhaustive = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    concatenation = concatenation_certificate()
    family = family_certificate()
    examples = detailed_examples()
    summary = {
        "exhaustive_orders": EXHAUSTIVE_MAX_ORDER,
        "balanced_words_checked": sum(row["balanced_words_checked"] for row in exhaustive),
        "dyck_words_checked": sum(row["dyck_words_checked"] for row in exhaustive),
        "signed_orbit_terms_checked": sum(row["signed_orbit_terms_checked"]
                                          for row in exhaustive),
        "unordered_laurent_identity_checks": sum(
            row["unordered_laurent_identity_checks"] for row in exhaustive),
        "legal_phase_area_terms_checked": sum(row["legal_phase_area_terms_checked"]
                                              for row in exhaustive),
        "phased_orbit_decode_checks": sum(row["phased_orbit_decode_checks"]
                                          for row in exhaustive),
        "balanced_concatenation_pairs_checked":
            concatenation["balanced_concatenation_pairs_checked"],
        "concatenated_height_terms_checked":
            concatenation["concatenated_height_terms_checked"],
        "family_order_interval": [FAMILY_MIN_ORDER, FAMILY_MAX_ORDER],
        "family_orders_checked": family["orders_checked"],
        "family_primitive_words_checked": family["primitive_words_checked"],
        "family_word_bits_checked": family["word_bits_checked"],
        "family_signed_orbit_terms_checked": family["signed_orbit_terms_checked"],
        "family_return_phase_area_terms_checked":
            family["return_phase_area_terms_checked"],
        "joint_collision_pairs_checked": family["joint_collision_pairs_checked"],
        "target_file_read": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }
    return {
        "metadata": {
            "round": 160,
            "section": 166,
            "title": "合法返回面积与无序高度联合忘却的任意阶本原碰撞",
            "module": "src/typeb/transport/astb_joint_phase_forgetting.py",
            "witness": "见证/运输/astb-joint-phase-forgetting.json",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
            "literature_status": (
                "Balanced-word concatenation, first-return decomposition, and cyclic "
                "primitiveness are classical inputs. Public searches on 2026-12-05 did "
                "not locate this project-specific joint phase-forgetting family; no "
                "external first-discovery claim is made."
            ),
            "literature_reference": (
                "Classical lattice-path height, first-return decomposition, and cyclic "
                "word primitiveness; no new external theorem is used"
            ),
        },
        "definitions": {
            "origin_height_profile": (
                "h_0=0, h_(i+1)-h_i=2*w_(i+1)-1; H_w=sum_(r=0)^(2*n-1)h_r"
            ),
            "unordered_height_polynomial": "V_w(z)=sum_(r=0)^(2*n-1)z^(h_r)",
            "signed_height_orbit": "s_r=S(R^-r w)=H_w-2*n*h_r",
            "unordered_laurent_polynomial": (
                "U_w(y)=sum_(r=0)^(2*n-1)y^(s_r)=y^(H_w)V_w(y^(-2*n))"
            ),
            "return_phase_area_polynomial": (
                "P_w(x,q)=sum_(c in C(w))x^c*q^alpha(R^-c w), where C(w) is the "
                "minimum-cut set; sparse records list (c,alpha)"
            ),
            "joint_phase_forgetting_fiber": (
                "words are identified exactly when both P_w and U_w agree; the full "
                "phase-labeled orbit is not included in this joint key"
            ),
            "candidate_family": (
                "w_(n,1)=(10)^(n-4)11100100 and w_(n,2)=(10)^(n-4)11011000, n>=4"
            ),
        },
        "exhaustive_orders": exhaustive,
        "concatenation_certificate": concatenation,
        "family_certificate": family,
        "examples": examples,
        "summary": summary,
        "evidence_boundary": {
            "arbitrary_order_proved": [
                "For all balanced words a,b, V_(ab)=V_a+V_b and H_(ab)=H_a+H_b; both endpoints are excluded blockwise, so no subtraction is needed.",
                "For every balanced word, U_w(y)=y^(H_w)V_w(y^(-2*n)); hence the unordered height multiset and its total determine the unordered signed orbit.",
                "For every n>=4, both family words are Dyck words of area four and height sum n+8, with V=(n-3)+(n-1)z+3z^2+z^3.",
                "For every n>=4, both family words have U=(n-3)y^(n+8)+(n-1)y^(8-n)+3y^(8-3*n)+y^(8-5*n).",
                "For every n>=4, C={0,2,...,2*(n-4)} and P=q^4*sum_(j=0)^(n-4)x^(2*j) for both family words.",
                "The first-return components are n-4 copies of 10 followed by one eight-letter component; the unique length-eight component forces every word-preserving rotation to be trivial, so both words are primitive.",
                "The full phase-labeled signed orbits distinguish the two words by round-159 decoding, while the joint key (P,U) collides; therefore joint phase forgetting is not complete on primitive Dyck words in any order n>=4.",
            ],
            "finite_computation_only": [
                "Exhaustive direct-rotation, closed-orbit, unordered-height, minimum-cut, legal-area, and inverse-decoding checks are limited to orders one through eight.",
                "Balanced concatenation additivity is computationally cross-checked for left and right orders one through three only; its general proof is independent of these pairs.",
                "The explicit primitive collision family is computationally replayed through order fifty, including 94 words, all phased orbits, first-return components, and legal return-area terms.",
                "The fourth-order explicit orbit records and all stored digests are finite certificates and do not enlarge theorem scope.",
            ],
            "not_claimed": [
                "The collision does not assert that P_w or U_w is individually useless, nor that adding other phase-labeled information cannot decode a word.",
                "The full phase-labeled orbit remains a reversible re-encoding, not a natural integer statistic or a natural area partner.",
                "Primitiveness of the collision words is not canonical pointing and does not remove any stabilizer obstruction.",
                "Classical concatenation and first-return tools are not claimed as new; public non-detection is not an external first-discovery proof.",
                "No natural area partner, actual individual second exponent, arbitrary-order saved target, complete target decomposition, or original problem solution is claimed.",
            ],
            "original_problem_solved": False,
        },
    }


def verify_witness(path: str | Path = DEFAULT_WITNESS) -> dict:
    path = Path(path)
    raw_bytes = path.read_bytes()
    raw = json.loads(raw_bytes)
    rebuilt = build_analysis()
    require(raw == rebuilt, "field mismatch between witness and reconstruction")
    require(canonical_bytes(rebuilt) == raw_bytes,
            "byte mismatch in canonical serialization")
    return rebuilt


def write_new(result: dict, output: Path) -> None:
    require(not output.exists(), f"refuse to overwrite {output}")
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(canonical_bytes(result))


def main() -> None:
    if not __debug__:
        raise SystemExit("optimized mode is refused; use ordinary python3")
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--verify", action="store_true")
    group.add_argument("--output", type=Path)
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    args = parser.parse_args()
    if args.output is not None:
        result = build_analysis()
        write_new(result, args.output)
        print(json.dumps({"status": "written", "bytes": args.output.stat().st_size,
                          "sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
                          "summary": result["summary"]},
                         ensure_ascii=False, sort_keys=True, indent=2))
        return
    result = verify_witness(args.witness)
    raw = args.witness.read_bytes()
    print(json.dumps({"status": "ok", "round": 160,
                      "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                      "summary": result["summary"]},
                     ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
