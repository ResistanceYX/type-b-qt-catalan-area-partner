#!/usr/bin/env python3
"""Round 159: lossless decoding of the phased signed-height orbit.

For a balanced word w, the signed height sums s_r=S(R^-r w) satisfy
s_r=H-2n*h_r.  Adjacent differences recover every bit, while the sum of all
s_r vanishes.  The phased vector and its linear or Laurent polynomials are
complete coordinates, but only reversible re-encodings of the input word.
Phase integration and unordered phase forgetting are kept strictly separate.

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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-signed-height-orbit.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50


class VerificationError(ValueError):
    """A signed-orbit, decoding, root-filter, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def value_digest(value: object) -> str:
    return hashlib.sha256(json.dumps(
        value, ensure_ascii=False, sort_keys=True,
        separators=(",", ":")).encode("utf-8")).hexdigest()


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 1, n)


def validate_bits(n: int, word: str) -> None:
    validate_order(n)
    require(type(word) is str and len(word) == 2 * n and
            set(word) <= {"0", "1"} and word.count("1") == n, (n, word))


def rotate_right(word: str, amount: int = 1) -> str:
    require(bool(word), "empty rotation")
    amount %= len(word)
    return word[-amount:] + word[:-amount] if amount else word


def height_profile(word: str) -> tuple[int, ...]:
    height = 0
    result = [0]
    for bit in word:
        require(bit in {"0", "1"}, word)
        height += 1 if bit == "1" else -1
        result.append(height)
    return tuple(result)


def height_areas(word: str) -> tuple[int, int]:
    n = len(word) // 2
    validate_bits(n, word)
    heights = height_profile(word)
    return (-sum(min(height, 0) for height in heights),
            sum(max(height, 0) for height in heights))


def balanced_words(n: int) -> list[str]:
    validate_order(n)
    answer = []
    for ones in itertools.combinations(range(2 * n), n):
        bits = ["0"] * (2 * n)
        for position in ones:
            bits[position] = "1"
        answer.append("".join(bits))
    answer.sort()
    require(len(answer) == math.comb(2 * n, n), n)
    return answer


def minimal_rotation_period(word: str) -> int:
    validate_bits(len(word) // 2, word)
    for period in range(1, len(word) + 1):
        if rotate_right(word, period) == word:
            require(len(word) % period == 0, (word, period))
            return period
    raise VerificationError(("missing rotation period", word))


def primitive_block(word: str) -> tuple[str, int, int]:
    period = minimal_rotation_period(word)
    block = word[:period]
    lifts = len(word) // period
    require(block * lifts == word and minimal_rotation_period(block) == period,
            word)
    require(period % 2 == 0 and block.count("1") == period // 2, word)
    return block, period, lifts


def signed_orbit(word: str) -> tuple[int, ...]:
    """Return S(R^-r w), computed directly from positive and negative areas."""
    validate_bits(len(word) // 2, word)
    result = []
    for phase in range(len(word)):
        negative, positive = height_areas(rotate_right(word, -phase))
        result.append(positive - negative)
    return tuple(result)


def signed_orbit_from_profile(word: str) -> tuple[int, ...]:
    validate_bits(len(word) // 2, word)
    heights = height_profile(word)[:-1]
    total = sum(heights)
    return tuple(total - len(word) * height for height in heights)


def step_sequence(word: str) -> tuple[int, ...]:
    validate_bits(len(word) // 2, word)
    return tuple(2 * int(bit) - 1 for bit in word)


def cyclic_difference(orbit: tuple[int, ...]) -> tuple[int, ...]:
    require(bool(orbit) and len(orbit) % 2 == 0, orbit)
    return tuple(value - orbit[(phase + 1) % len(orbit)]
                 for phase, value in enumerate(orbit))


def recovered_height_profile(orbit: tuple[int, ...]) -> tuple[int, ...]:
    require(bool(orbit) and len(orbit) % 2 == 0, orbit)
    m = len(orbit)
    heights = []
    for value in orbit:
        require((orbit[0] - value) % m == 0, orbit)
        heights.append((orbit[0] - value) // m)
    heights.append(0)
    return tuple(heights)


def decode_signed_orbit(orbit: tuple[int, ...]) -> str:
    """Invert adjacent differences, then independently certify the source orbit."""
    require(bool(orbit) and len(orbit) % 2 == 0, orbit)
    m = len(orbit)
    bits = []
    for difference in cyclic_difference(orbit):
        require(difference % m == 0, orbit)
        step = difference // m
        require(step in {-1, 1}, (orbit, step))
        bits.append("1" if step == 1 else "0")
    word = "".join(bits)
    validate_bits(m // 2, word)
    require(signed_orbit_from_profile(word) == orbit,
            ("decoded orbit mismatch", word, orbit))
    require(recovered_height_profile(orbit) == height_profile(word), orbit)
    return word


def evaluate_orbit(orbit: tuple[int, ...], root: int) -> int:
    require(root in {-1, 1}, root)
    return sum(value * root ** phase for phase, value in enumerate(orbit))


def evaluate_at_i(orbit: tuple[int, ...]) -> list[int]:
    require(bool(orbit) and len(orbit) % 4 == 0, orbit)
    real_weights = (1, 0, -1, 0)
    imaginary_weights = (0, 1, 0, -1)
    return [sum(value * real_weights[phase % 4]
                for phase, value in enumerate(orbit)),
            sum(value * imaginary_weights[phase % 4]
                for phase, value in enumerate(orbit))]


def evaluate_steps_at_i(word: str) -> list[int]:
    return evaluate_at_i(step_sequence(word))


def multiply_one_plus_i(value: tuple[int, ...] | list[int]) -> list[int]:
    require(len(value) == 2, value)
    real, imaginary = value
    return [real - imaginary, real + imaginary]


def unphased_multiset(orbit: tuple[int, ...]) -> list[list[int]]:
    return [[value, count] for value, count in sorted(Counter(orbit).items())]


def complement(word: str) -> str:
    validate_bits(len(word) // 2, word)
    return "".join("1" if bit == "0" else "0" for bit in word)


def lift_signed_orbit(base: tuple[int, ...], period: int,
                      lifts: int) -> tuple[int, ...]:
    require(bool(base) and len(base) == period and lifts >= 1,
            (period, lifts))
    result = [0] * (period * lifts)
    for phase, value in enumerate(base):
        for lift in range(lifts):
            result[phase + lift * period] = lifts * value
    return tuple(result)


def verify_order(n: int) -> dict:
    validate_order(n)
    words = balanced_words(n)
    orbit_hasher = hashlib.sha256()
    periodic_hasher = hashlib.sha256()
    aggregate = [0] * (2 * n)
    nonprimitive = 0
    periodic_orbit_terms = 0
    for word in words:
        m = 2 * n
        direct = signed_orbit(word)
        closed = signed_orbit_from_profile(word)
        heights = height_profile(word)
        require(direct == closed, word)
        require(sum(closed) == 0 and closed[0] == sum(heights[:-1]), word)
        require(decode_signed_orbit(closed) == word, word)
        require(recovered_height_profile(closed) == heights, word)
        require(cyclic_difference(closed) ==
                tuple(m * step for step in step_sequence(word)), word)

        alternating_steps = sum(step * (-1) ** phase
                                for phase, step in enumerate(step_sequence(word)))
        alternating_ones = sum(int(bit) * (-1) ** phase
                               for phase, bit in enumerate(word))
        require(evaluate_orbit(closed, 1) == 0, word)
        require(2 * evaluate_orbit(closed, -1) == m * alternating_steps, word)
        require(evaluate_orbit(closed, -1) == m * alternating_ones, word)
        require(signed_orbit(complement(word)) == tuple(-x for x in closed), word)

        block, period, lifts = primitive_block(word)
        base = signed_orbit(block)
        require(base == signed_orbit_from_profile(block), word)
        require(lift_signed_orbit(base, period, lifts) == closed, word)
        for root in (1, -1):
            expected = (lifts * lifts * evaluate_orbit(base, root)
                        if root ** period == 1 else 0)
            require(evaluate_orbit(closed, root) == expected,
                    (word, root, period, lifts))
        for phase, value in enumerate(closed):
            aggregate[phase] += value
        orbit_hasher.update(canonical_bytes([
            word, closed, heights, period, lifts,
            evaluate_orbit(closed, -1)]))
        if lifts > 1:
            nonprimitive += 1
            periodic_orbit_terms += m
            periodic_hasher.update(canonical_bytes([
                word, block, period, lifts, base, closed]))
    require(aggregate == [0] * (2 * n), (n, aggregate))
    terms = sum(2 * n for _ in words)
    return {
        "n": n,
        "balanced_words_checked": len(words),
        "signed_orbit_terms_checked": terms,
        "height_sum_identity_checks": terms,
        "height_profile_recovery_checks": terms,
        "bit_decoding_checks": terms,
        "root_filter_coefficient_checks": terms,
        "zero_sum_checks": len(words),
        "minus_one_root_checks": len(words),
        "complement_involution_checks": len(words),
        "primitive_block_lifts_checked": len(words),
        "primitive_orbit_terms_checked": terms,
        "nonprimitive_words": nonprimitive,
        "periodic_orbit_terms_checked": periodic_orbit_terms,
        "aggregate_zero_coefficient_checks": 2 * n,
        "orbit_records_sha256": orbit_hasher.hexdigest(),
        "periodic_records_sha256": periodic_hasher.hexdigest(),
        "phased_orbit_lossless": True,
        "phase_integral_zero": True,
        "aggregate_signed_orbit_zero": True,
    }


def main_band_certificate() -> dict:
    records_hasher = hashlib.sha256()
    rotations_checked = 0
    terms_checked = 0
    minus_one_checks = 0
    for n in range(1, FORMULA_MAX_ORDER + 1):
        m = 2 * n
        base_word = "0" * n + "1" * n
        base = signed_orbit(base_word)
        expected_base = tuple(n * (2 * min(r, m - r) - n) for r in range(m))
        require(base == expected_base == signed_orbit_from_profile(base_word), n)
        require(sum(min(r, m - r) for r in range(m)) == n * n, n)
        for rotation in range(m):
            word = rotate_right(base_word, rotation)
            actual = signed_orbit(word)
            expected = tuple(base[(phase - rotation) % m] for phase in range(m))
            require(actual == expected == signed_orbit_from_profile(word),
                    (n, rotation))
            require(sum(actual) == 0, (n, rotation))
            expected_minus_one = ((-1) ** rotation) * n * ((-1) ** n - 1)
            require(evaluate_orbit(actual, -1) == expected_minus_one,
                    (n, rotation))
            records_hasher.update(canonical_bytes([n, rotation, actual]))
            rotations_checked += 1
            terms_checked += m
            minus_one_checks += 1
    return {
        "orders_checked": FORMULA_MAX_ORDER,
        "rotations_checked": rotations_checked,
        "orbit_terms_checked": terms_checked,
        "zero_sum_checks": rotations_checked,
        "minus_one_root_checks": minus_one_checks,
        "records_sha256": records_hasher.hexdigest(),
        "base_word": "z_0=0^n 1^n",
        "base_height_formula": "h_r=-min(r,2*n-r), H=-n^2",
        "base_signed_orbit_formula": "s_r=n*(2*min(r,2*n-r)-n)",
        "rotation_formula": "S_(R^r w)(x)=x^r*S_w(x) modulo x^(2*n)-1",
        "minus_one_base_formula": "S_(z_0)(-1)=n*((-1)^n-1)",
        "minus_one_rotation_formula": "S_(z_r)(-1)=(-1)^r*n*((-1)^n-1)",
    }


def collision_certificate() -> dict:
    first = "11100100"
    second = "11011000"
    first_orbit = signed_orbit(first)
    second_orbit = signed_orbit(second)
    expected_first = (12, 4, -4, -12, -4, 4, -4, 4)
    expected_second = (12, 4, -4, 4, -4, -12, -4, 4)
    require((first_orbit, second_orbit) == (expected_first, expected_second),
            (first_orbit, second_orbit))
    require(decode_signed_orbit(first_orbit) == first and
            decode_signed_orbit(second_orbit) == second, "collision decoding")
    require(first_orbit != second_orbit, "phased orbits must differ")
    require(unphased_multiset(first_orbit) == unphased_multiset(second_orbit) ==
            [[-12, 1], [-4, 3], [4, 3], [12, 1]], "unordered collision")
    legal_first = [(phase, *height_areas(rotate_right(first, -phase)))
                   for phase in range(8)
                   if height_areas(rotate_right(first, -phase))[0] == 0]
    legal_second = [(phase, *height_areas(rotate_right(second, -phase)))
                    for phase in range(8)
                    if height_areas(rotate_right(second, -phase))[0] == 0]
    require(legal_first == legal_second == [(0, 0, 12)],
            (legal_first, legal_second))
    difference = tuple(a - b for a, b in zip(first_orbit, second_orbit))
    require(difference == (0, 0, 0, -16, 0, 16, 0, 0), difference)
    require(evaluate_orbit(first_orbit, 1) == evaluate_orbit(second_orbit, 1) == 0,
            "root one collision")
    require(evaluate_orbit(first_orbit, -1) ==
            evaluate_orbit(second_orbit, -1) == 0, "root minus one collision")
    first_i = evaluate_at_i(first_orbit)
    second_i = evaluate_at_i(second_orbit)
    require(first_i == [16, 16] and second_i == [16, -16], (first_i, second_i))
    require(multiply_one_plus_i(first_i) ==
            [8 * x for x in evaluate_steps_at_i(first)], first)
    require(multiply_one_plus_i(second_i) ==
            [8 * x for x in evaluate_steps_at_i(second)], second)
    return {
        "words": [first, second],
        "legal_height_slices": ["v^12", "v^12"],
        "area_return_phase_polynomials": ["q^4", "q^4"],
        "signed_orbits": [list(first_orbit), list(second_orbit)],
        "signed_polynomial_difference": "S_first-S_second=16*x^3*(x^2-1)",
        "unphased_signed_multiset": unphased_multiset(first_orbit),
        "unphased_laurent_polynomial": "y^-12+3*y^-4+3*y^4+y^12",
        "root_one_evaluations": [0, 0],
        "root_minus_one_evaluations": [0, 0],
        "root_i_evaluations_real_imag": [first_i, second_i],
        "root_i_difference_real_imag": [0, 32],
        "phased_orbits_distinguish": True,
        "unordered_laurent_data_collide": True,
        "low_roots_collide": True,
        "fourth_root_distinguishes": True,
        "scope": "one exact fourth-order collision; no general single-root decoding claim",
    }


def detailed_examples() -> dict:
    collision = collision_certificate()
    base = "01"
    repeated = "0101"
    base_orbit = signed_orbit(base)
    repeated_orbit = signed_orbit(repeated)
    require(base_orbit == (-1, 1) and
            repeated_orbit == (-2, 2, -2, 2), (base_orbit, repeated_orbit))
    require(lift_signed_orbit(base_orbit, 2, 2) == repeated_orbit,
            "primitive parity example")
    require(evaluate_orbit(repeated_orbit, -1) == -8 ==
            4 * evaluate_orbit(base_orbit, -1), "k squared at compatible root")
    require(evaluate_at_i(repeated_orbit) == [0, 0], "incompatible fourth root")
    third = signed_orbit("000111")
    require(third == (-9, -3, 3, 9, 3, -3) and
            evaluate_orbit(third, -1) == -6, third)
    return {
        "fourth_order_phase_forgetting_collision": collision,
        "primitive_block_root_factor": {
            "base_word": base,
            "repeated_word": repeated,
            "base_orbit": list(base_orbit),
            "repeated_orbit": list(repeated_orbit),
            "factorization": "S_0101(x)=2*S_01(x)*(1+x^2)",
            "compatible_root_minus_one": "S_0101(-1)=4*S_01(-1)=-8",
            "incompatible_root_i": "S_0101(i)=0",
        },
        "third_order_main_band_base": {
            "word": "000111",
            "signed_orbit": list(third),
            "root_minus_one": -6,
        },
    }


def build_analysis() -> dict:
    exhaustive = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    main_band = main_band_certificate()
    examples = detailed_examples()
    summary = {
        "exhaustive_orders": EXHAUSTIVE_MAX_ORDER,
        "balanced_words_checked": sum(row["balanced_words_checked"]
                                      for row in exhaustive),
        "signed_orbit_terms_checked": sum(row["signed_orbit_terms_checked"]
                                          for row in exhaustive),
        "height_sum_identity_checks": sum(row["height_sum_identity_checks"]
                                          for row in exhaustive),
        "height_profile_recovery_checks": sum(row["height_profile_recovery_checks"]
                                              for row in exhaustive),
        "bit_decoding_checks": sum(row["bit_decoding_checks"]
                                   for row in exhaustive),
        "root_filter_coefficient_checks": sum(row["root_filter_coefficient_checks"]
                                              for row in exhaustive),
        "zero_sum_checks": sum(row["zero_sum_checks"] for row in exhaustive),
        "minus_one_root_checks": sum(row["minus_one_root_checks"]
                                     for row in exhaustive),
        "complement_involution_checks": sum(row["complement_involution_checks"]
                                            for row in exhaustive),
        "primitive_block_lifts_checked": sum(row["primitive_block_lifts_checked"]
                                             for row in exhaustive),
        "primitive_orbit_terms_checked": sum(row["primitive_orbit_terms_checked"]
                                             for row in exhaustive),
        "nonprimitive_words": sum(row["nonprimitive_words"] for row in exhaustive),
        "periodic_orbit_terms_checked": sum(row["periodic_orbit_terms_checked"]
                                            for row in exhaustive),
        "aggregate_zero_coefficient_checks":
            sum(row["aggregate_zero_coefficient_checks"] for row in exhaustive),
        "formula_orders": FORMULA_MAX_ORDER,
        "main_band_rotations_checked": main_band["rotations_checked"],
        "main_band_orbit_terms_checked": main_band["orbit_terms_checked"],
        "target_file_read": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }
    return {
        "metadata": {
            "round": 159,
            "section": 165,
            "title": "有符号高度轨道的无损解码、根滤波与相位忘却边界",
            "module": "src/typeb/transport/astb_signed_height_orbit.py",
            "witness": "见证/运输/astb-signed-height-orbit.json",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
            "literature_status": (
                "Signed lattice-walk area, summation by parts, and discrete Fourier "
                "inversion are classical inputs. Public searches did not locate this "
                "project-specific combination of AST_B signed-height-orbit decoding, "
                "primitive-block lifting, and phase-forgetting collision; no external "
                "first-discovery claim is made."
            ),
            "literature_reference": (
                "Classical signed lattice-walk area and discrete Fourier inversion; "
                "no new external theorem is used"
            ),
        },
        "definitions": {
            "origin_height_profile": (
                "h_0=0, h_(i+1)-h_i=2*w_(i+1)-1, h_(j+2*n)=h_j; "
                "H=sum_(r=0)^(2*n-1)h_r"
            ),
            "signed_height_orbit": (
                "s_r=S(R^-r w)=A^+(R^-r w)-A^-(R^-r w), 0<=r<2*n"
            ),
            "linear_signed_polynomial": (
                "S_w(x)=sum_(r=0)^(2*n-1)s_r*x^r in Z[x]/(x^(2*n)-1)"
            ),
            "laurent_signed_polynomial": (
                "L_w(x,y)=sum_r x^r*y^(s_r)=H_w(x,y^-1,y)"
            ),
            "unphased_laurent_polynomial": (
                "U_w(y)=L_w(1,y)=sum_r y^(s_r); this is not S_w(1)"
            ),
            "step_polynomial": (
                "A_w(x)=sum_(j=1)^(2*n)(2*w_j-1)*x^(j-1)"
            ),
            "geometric_lift": "G_(g,k)(x)=1+x^g+...+x^((k-1)*g)",
        },
        "exhaustive_orders": exhaustive,
        "main_band_certificate": main_band,
        "examples": examples,
        "summary": summary,
        "evidence_boundary": {
            "arbitrary_order_proved": [
                "For every balanced word, s_r=H-2*n*h_r, s_0=H, and h_r=(s_0-s_r)/(2*n).",
                "Adjacent differences satisfy s_r-s_(r+1)=2*n*(2*w_(r+1)-1), with cyclic indices, so the phased signed orbit decodes every bit and the full height profile.",
                "The linear polynomial S_w, Laurent polynomial L_w, and full height-area polynomial H_w are therefore complete phase-labeled coordinates of w.",
                "Every signed orbit has zero sum, so S_w(1)=0; this linear phase integral is distinct from the generally nonzero unordered Laurent polynomial U_w(y).",
                "In Z[x]/(x^(2*n)-1), (1-x^-1)S_w=2*n*A_w; hence at a nonprincipal root zeta, S_w(zeta)=0 exactly when the step Fourier sum A_w(zeta)=0.",
                "Complementing every bit negates each signed orbit, so the sum of S_w over all balanced words of each fixed order is the zero polynomial.",
                "If w=b^k with primitive rotation block b of length g, then S_w=k*S_b*G_(g,k); at a compatible root the value is k^2*S_b(zeta), and at an incompatible root it is zero.",
                "For z_0=0^n1^n, s_r=n*(2*min(r,2*n-r)-n), S_(z_0)(-1)=n*((-1)^n-1), and right rotation shifts the phase polynomial by x^r.",
            ],
            "finite_computation_only": [
                "Exhaustive direct-area, closed-form, inverse-decoding, root-filter, complement, and primitive-lift verification is limited to orders one through eight.",
                "Evaluations at 1 and -1 are exact finite checks; the general root-filter identity and primitive-root dichotomy are proved separately.",
                "Principal-band formulas are computationally checked through order fifty, including every rotation and every orbit coefficient.",
                "The two fourth-order words give an exact finite collision of legal slices, unordered Laurent data, and roots 1 and -1, while their phased orbits and root-i evaluations differ.",
                "Stored digests certify finite records only and do not enlarge theorem scope.",
            ],
            "not_claimed": [
                "Completeness of a phase-labeled vector is not compression, naturalness, or a natural integer area partner.",
                "S_w(1)=0 does not assert U_w(y)=0 or that every phase-forgotten representation is trivial; the exact collision only disproves universal completeness of U_w.",
                "The root-i separation of one pair is not a general claim that one fixed root decodes every balanced word.",
                "Primitive-block descent is not canonical pointing and does not remove the round-157 stabilizer obstruction.",
                "Signed lattice-walk area and discrete Fourier inversion are classical inputs; no external first-discovery claim is made.",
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
    print(json.dumps({"status": "ok", "round": 159,
                      "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                      "summary": result["summary"]},
                     ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
