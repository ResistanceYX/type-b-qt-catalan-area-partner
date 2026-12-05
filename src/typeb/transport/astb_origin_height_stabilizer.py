#!/usr/bin/env python3
"""Round 157: origin height areas and periodic stabilizer obstructions.

Positive/negative height areas give origin-sensitive coordinates on balanced
binary words.  Their one-step rotation laws and principal-band formulas are
proved for arbitrary order.  A nontrivial rotation stabilizer excludes every
equivariant canonical pointing and forces an exact geometric phase factor,
hence the stated root-of-unity vanishing.  No area-partner scalar is proposed.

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
from pathlib import Path


ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-origin-height-stabilizer.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
Areas = tuple[int, int, int, int, int, int]
Term = tuple[int, int, int]


class VerificationError(ValueError):
    """A height-area, stabilizer, phase-factor, or witness check failed."""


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


def height_areas(word: str) -> Areas:
    """Return A^-, A^+, signed S, absolute A, minimum, and maximum."""
    n = len(word) // 2
    validate_bits(n, word)
    heights = height_profile(word)
    negative = -sum(min(height, 0) for height in heights)
    positive = sum(max(height, 0) for height in heights)
    signed = sum(heights)
    absolute = sum(abs(height) for height in heights)
    result = (negative, positive, signed, absolute,
              min(heights), max(heights))
    require(signed == positive - negative and absolute == positive + negative,
            (word, result))
    return result


def complement(word: str) -> str:
    validate_bits(len(word) // 2, word)
    return "".join("0" if bit == "1" else "1" for bit in word)


def minimum_cut_positions(word: str) -> tuple[int, ...]:
    validate_bits(len(word) // 2, word)
    heights = height_profile(word)
    minimum = min(heights)
    return tuple(position for position in range(len(word))
                 if heights[position] == minimum)


def minimal_rotation_period(word: str) -> int:
    validate_bits(len(word) // 2, word)
    for period in range(1, len(word) + 1):
        if rotate_right(word, period) == word:
            require(len(word) % period == 0, (word, period))
            return period
    raise VerificationError(("missing rotation period", word))


def rotation_law_rhs(word: str) -> tuple[int, int, int]:
    """Exact right-rotation law for (A^-, A^+, S), without rotating twice."""
    n = len(word) // 2
    validate_bits(n, word)
    negative, positive, signed, _, _, _ = height_areas(word)
    heights = height_profile(word)
    prefix = heights[:-2]
    if word[-1] == "1":
        next_negative = negative - 1 - sum(h < 0 for h in prefix)
        next_positive = positive + sum(h >= 0 for h in prefix)
        next_signed = signed + 2 * n
    else:
        next_negative = negative + sum(h <= 0 for h in prefix)
        next_positive = positive - 1 - sum(h > 0 for h in prefix)
        next_signed = signed - 2 * n
    return next_negative, next_positive, next_signed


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


def height_orbit_terms(word: str) -> tuple[Term, ...]:
    """H_w=sum_r x^r u^(A^-(R^-r w)) v^(A^+(R^-r w))."""
    validate_bits(len(word) // 2, word)
    result = []
    for phase in range(len(word)):
        negative, positive, _, _, _, _ = height_areas(
            rotate_right(word, -phase))
        result.append((phase, negative, positive))
    return tuple(result)


def shift_terms(terms: tuple[Term, ...], amount: int = 1) -> tuple[Term, ...]:
    require(bool(terms), "empty terms")
    modulus = len(terms)
    return tuple(sorted(((phase + amount) % modulus, negative, positive)
                        for phase, negative, positive in terms))


def geometric_factor(phases: tuple[int, ...] | list[int],
                     period: int, modulus: int) -> dict:
    """Certify B(x)*(1+x^g+...+x^(m-g)) on a phase support."""
    ordered = tuple(sorted(phases))
    require(len(set(ordered)) == len(ordered), phases)
    require(1 <= period <= modulus and modulus % period == 0,
            (period, modulus))
    base = tuple(sorted({phase % period for phase in ordered}))
    lifts = modulus // period
    expected = tuple(sorted(base_phase + lift * period
                            for base_phase in base
                            for lift in range(lifts)))
    require(expected == ordered, (ordered, base, period, modulus))
    return {
        "period": period,
        "lifts": lifts,
        "base_phases": list(base),
        "nontrivial": lifts > 1,
        "factor": "B(x)*(1+x^g+...+x^(m-g))",
    }


def immediate_scalar_values(areas: Areas) -> dict[str, int]:
    negative, positive, signed, absolute, minimum, maximum = areas
    return {
        "negative_area": negative,
        "positive_area": positive,
        "signed_area": signed,
        "negated_signed_area": -signed,
        "absolute_signed_area": abs(signed),
        "absolute_area": absolute,
        "depth": -minimum,
        "height": maximum,
        "height_range": maximum - minimum,
    }


def verify_order(n: int) -> dict:
    validate_order(n)
    words = balanced_words(n)
    distribution: dict[tuple[int, int], int] = {}
    phase_distributions = [dict() for _ in range(2 * n)]
    orbit_hasher = hashlib.sha256()
    periodic_hasher = hashlib.sha256()
    nonprimitive = 0
    pair_changes = 0
    orbit_terms_checked = 0
    for word in words:
        areas = height_areas(word)
        negative, positive, signed, absolute, _, _ = areas
        distribution[(negative, positive)] = distribution.get(
            (negative, positive), 0) + 1
        rotated = rotate_right(word)
        rotated_areas = height_areas(rotated)
        require(rotated_areas[:3] == rotation_law_rhs(word), word)
        require(rotated_areas[2] - signed ==
                (2 * n if word[-1] == "1" else -2 * n), word)
        require(rotated_areas[2] % (2 * n) == signed % (2 * n), word)
        pair_changes += rotated_areas[:2] != areas[:2]

        terms = height_orbit_terms(word)
        require(len(terms) == 2 * n and
                tuple(term[0] for term in terms) == tuple(range(2 * n)), word)
        require(height_orbit_terms(rotated) == shift_terms(terms), word)
        complemented = complement(word)
        require(height_orbit_terms(complemented) == tuple(
            (phase, pos, neg) for phase, neg, pos in terms), word)
        for phase, neg, pos in terms:
            phase_distributions[phase][(neg, pos)] = \
                phase_distributions[phase].get((neg, pos), 0) + 1
        orbit_terms_checked += len(terms)
        orbit_hasher.update(canonical_bytes([word, terms]))

        period = minimal_rotation_period(word)
        require(rotate_right(word, period) == word, word)
        require(shift_terms(terms, period) == terms, word)
        cuts = minimum_cut_positions(word)
        return_factor = geometric_factor(cuts, period, 2 * n)
        height_factor = geometric_factor(list(range(2 * n)), period, 2 * n)
        require(return_factor["lifts"] == height_factor["lifts"], word)
        if period < 2 * n:
            nonprimitive += 1
            require(period % (2 * n) != 0, word)
            periodic_hasher.update(canonical_bytes([
                word, period, cuts, return_factor["base_phases"]]))

    require(all(row == distribution for row in phase_distributions), n)
    require(sum(count * (pos - neg)
                for (neg, pos), count in distribution.items()) == 0, n)
    require(distribution == {(pos, neg): count
                             for (neg, pos), count in distribution.items()}, n)
    return {
        "n": n,
        "balanced_words_checked": len(words),
        "height_orbit_terms_checked": orbit_terms_checked,
        "rotation_law_checks": len(words),
        "signed_area_residue_checks": len(words),
        "rotation_covariance_checks": len(words),
        "complement_covariance_checks": len(words),
        "phase_aggregation_coefficients_checked":
            2 * n * len(distribution),
        "area_pair_rotation_changes": pair_changes,
        "nonprimitive_words": nonprimitive,
        "equivariant_pointing_obstructions": nonprimitive,
        "geometric_factorizations_checked": 2 * len(words),
        "nontrivial_geometric_factorizations": 2 * nonprimitive,
        "area_distribution": [[neg, pos, count]
                              for (neg, pos), count in sorted(distribution.items())],
        "orbit_records_sha256": orbit_hasher.hexdigest(),
        "periodic_records_sha256": periodic_hasher.hexdigest(),
        "all_phase_slices_equal_global_distribution": True,
        "signed_area_global_sum_zero": True,
    }


def main_band_certificate() -> dict:
    records = []
    boundary_records = []
    positions = 0
    scalar_names = list(immediate_scalar_values(height_areas("01")))
    for n in range(2, FORMULA_MAX_ORDER + 1):
        base = "0" * n + "1" * n
        require(minimal_rotation_period(base) == 2 * n, n)
        base_terms = []
        for phase in range(2 * n):
            d = min(phase, 2 * n - phase)
            base_terms.append((phase, (n - d) ** 2, d ** 2))
        require(height_orbit_terms(base) == tuple(base_terms), n)
        boundary = {}
        for r in range(2 * n):
            word = rotate_right(base, r)
            areas = height_areas(word)
            negative, positive, signed, absolute, minimum, maximum = areas
            d = min(r, 2 * n - r)
            expected = ((n - d) ** 2, d ** 2,
                        n * (2 * d - n), (n - d) ** 2 + d ** 2,
                        -(n - d), d)
            require(areas == expected, (n, r, areas, expected))
            require(height_orbit_terms(word) ==
                    shift_terms(tuple(base_terms), r), (n, r))
            records.append([n, r, word, *areas])
            positions += 1
            if r in {0, 2 * n - 1, 2 * n - 2}:
                boundary[r] = areas
        required = [n ** 2, 0, 1]
        ordered = [boundary[0], boundary[2 * n - 1], boundary[2 * n - 2]]
        values = {name: [immediate_scalar_values(areas)[name]
                         for areas in ordered]
                  for name in scalar_names}
        require(all(row != required for row in values.values()), (n, values))
        boundary_records.append({"n": n, "required": required,
                                 "scalar_values": values})
    return {
        "orders_checked": FORMULA_MAX_ORDER - 1,
        "positions_checked": positions,
        "records_sha256": value_digest(records),
        "boundary_records_sha256": value_digest(boundary_records),
        "distance": "d=min(r,2n-r)",
        "area_formula": "(A^-,A^+)=((n-d)^2,d^2)",
        "signed_formula": "S=n(2d-n)",
        "absolute_formula": "A=(n-d)^2+d^2",
        "extrema_formula": "(min h,max h)=(-(n-d),d)",
        "base_orbit_polynomial": (
            "B_n=u^(n^2)+x^n*v^(n^2)+sum_(1<=d<n)"
            "(x^d+x^(2n-d))*u^((n-d)^2)*v^(d^2)"
        ),
        "rotation_formula": "H_(z_r)=x^r*B_n mod (x^(2n)-1)",
        "immediate_scalarizations_all_fail": True,
        "scalarizations_tested": scalar_names,
    }


def alternating_period_certificate() -> dict:
    records = []
    for n in range(2, FORMULA_MAX_ORDER + 1):
        word = "10" * n
        require(minimal_rotation_period(word) == 2, n)
        cuts = minimum_cut_positions(word)
        require(cuts == tuple(range(0, 2 * n, 2)), n)
        return_factor = geometric_factor(cuts, 2, 2 * n)
        require(return_factor["base_phases"] == [0] and
                return_factor["lifts"] == n, n)
        terms = height_orbit_terms(word)
        require(terms[0] == (0, 0, n) and terms[1] == (1, n, 0), n)
        height_factor = geometric_factor(list(range(2 * n)), 2, 2 * n)
        require(height_factor["base_phases"] == [0, 1] and
                height_factor["lifts"] == n, n)
        records.append([n, word, cuts, terms[:2]])
    return {
        "orders_checked": FORMULA_MAX_ORDER - 1,
        "records_sha256": value_digest(records),
        "return_phase_factor": "Pi_((10)^n)=1+x^2+...+x^(2n-2)",
        "height_phase_factor": (
            "H_((10)^n)=(v^n+x*u^n)*(1+x^2+...+x^(2n-2))"
        ),
        "root_vanishing": "H(zeta,u,v)=Pi(zeta)=0 whenever zeta^2 != 1",
        "pointing_contradiction": "kappa(w)=kappa(R^2 w)=kappa(w)+2 mod 2n",
    }


def detailed_examples() -> dict:
    word = "0011"
    rotated = rotate_right(word)
    periodic = "101010"
    period = minimal_rotation_period(periodic)
    cuts = minimum_cut_positions(periodic)
    factor = geometric_factor(cuts, period, 6)
    height_terms = height_orbit_terms(periodic)
    require((word, rotated) == ("0011", "1001"), rotated)
    require(period == 2 and cuts == (0, 2, 4), (period, cuts))
    require(factor["base_phases"] == [0] and factor["lifts"] == 3, factor)
    require(height_terms[:2] == ((0, 0, 3), (1, 3, 0)), height_terms)
    base3 = "000111"
    base3_terms = height_orbit_terms(base3)
    expected3 = ((0, 9, 0), (1, 4, 1), (2, 1, 4),
                 (3, 0, 9), (4, 1, 4), (5, 4, 1))
    require(base3_terms == expected3, base3_terms)
    return {
        "rotation_noninvariance": {
            "word": word,
            "areas_Aminus_Aplus_signed_absolute_min_max": list(height_areas(word)),
            "right_rotation": rotated,
            "rotated_areas": list(height_areas(rotated)),
            "signed_change": height_areas(rotated)[2] - height_areas(word)[2],
        },
        "periodic_third_order_example": {
            "word": periodic,
            "minimal_period": period,
            "minimum_cuts": list(cuts),
            "return_phase_factorization": "Pi=1+x^2+x^4",
            "height_orbit_factorization": "H=(v^3+x*u^3)*(1+x^2+x^4)",
            "forced_vanishing": "at every sixth root zeta with zeta^2 != 1",
            "no_equivariant_pointing": "2=0 mod 6 would be necessary",
        },
        "third_order_main_band_base_terms": [list(term) for term in base3_terms],
        "third_order_main_band_polynomial": (
            "u^9+x^3*v^9+(x+x^5)*u^4*v+(x^2+x^4)*u*v^4"
        ),
    }


def build_analysis() -> dict:
    exhaustive = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    main_band = main_band_certificate()
    alternating = alternating_period_certificate()
    examples = detailed_examples()
    summary = {
        "exhaustive_orders": EXHAUSTIVE_MAX_ORDER,
        "balanced_words_checked": sum(row["balanced_words_checked"]
                                      for row in exhaustive),
        "height_orbit_terms_checked": sum(row["height_orbit_terms_checked"]
                                          for row in exhaustive),
        "rotation_law_checks": sum(row["rotation_law_checks"]
                                   for row in exhaustive),
        "rotation_covariance_checks": sum(row["rotation_covariance_checks"]
                                          for row in exhaustive),
        "complement_covariance_checks": sum(row["complement_covariance_checks"]
                                            for row in exhaustive),
        "nonprimitive_words": sum(row["nonprimitive_words"] for row in exhaustive),
        "geometric_factorizations_checked":
            sum(row["geometric_factorizations_checked"] for row in exhaustive),
        "nontrivial_geometric_factorizations":
            sum(row["nontrivial_geometric_factorizations"] for row in exhaustive),
        "formula_orders": FORMULA_MAX_ORDER,
        "main_band_positions_checked": main_band["positions_checked"],
        "alternating_period_orders_checked": alternating["orders_checked"],
        "target_file_read": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }
    return {
        "metadata": {
            "round": 157,
            "section": 163,
            "title": "原点高度面积剖面与周期稳定子障碍",
            "module": "src/typeb/transport/astb_origin_height_stabilizer.py",
            "witness": "见证/运输/astb-origin-height-stabilizer.json",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
            "literature_status": (
                "Path area and the stabilizer argument are classical inputs. "
                "Public searches did not locate this project-specific combination "
                "of origin area laws, principal-band formulas, and AST_B phase "
                "obstructions; no external first-discovery claim is made."
            ),
            "literature_reference": (
                "Cyril Banderier and Bernhard Gittenberger, Analytic Combinatorics "
                "of Lattice Paths: Enumeration and Asymptotics for the Area, "
                "DMTCS (general path-area background)"
            ),
        },
        "definitions": {
            "height": "h_i=#ones(w_1...w_i)-#zeros(w_1...w_i), h_0=0",
            "negative_area": "A^-(w)=-sum_i min(h_i,0)",
            "positive_area": "A^+(w)=sum_i max(h_i,0)",
            "signed_area": "S(w)=sum_i h_i=A^+(w)-A^-(w)",
            "absolute_area": "A(w)=sum_i |h_i|=A^-(w)+A^+(w)",
            "height_orbit_polynomial": (
                "H_w(x,u,v)=sum_(r=0)^(2n-1)x^r*u^(A^-(R^-r w))*v^(A^+(R^-r w))"
            ),
            "return_phase_polynomial": "Pi_w(x)=sum_(c in C(w))x^c",
        },
        "exhaustive_orders": exhaustive,
        "main_band_certificate": main_band,
        "alternating_period_certificate": alternating,
        "examples": examples,
        "summary": summary,
        "evidence_boundary": {
            "arbitrary_order_proved": [
                "The exact one-step laws for A^-, A^+, and S hold for every balanced word.",
                "S(Rw)-S(w)=+2n for last bit 1 and -2n for last bit 0; S mod 2n is rotation invariant.",
                "A nontrivial rotation stabilizer excludes every equivariant canonical pointing.",
                "Every nonprimitive word gives an exact geometric phase factor and forced root-of-unity vanishing.",
                "The principal-band height areas, extrema, and base orbit polynomial have the stated closed forms.",
                "Complement swaps A^- and A^+, and aggregation over every phase slice gives the same global distribution.",
            ],
            "finite_computation_only": [
                "Exhaustive balanced-word and full-orbit verification is limited to orders one through eight.",
                "Principal-band and alternating-family certificates through order fifty are finite checks of separately proved formulas.",
                "Stored digests certify finite records only and do not enlarge theorem scope.",
            ],
            "not_claimed": [
                "A^-, A^+, S, |S|, absolute area, depth, height, and range are not claimed as partners; their immediate scalarizations fail the three principal-band necessary values.",
                "No natural integer scalarization, natural area partner, or actual individual second exponent is constructed.",
                "The phase polynomial is not a complete coordinate and covariance does not imply decodability.",
                "No arbitrary-order saved target, complete target decomposition, or original problem solution is claimed.",
                "Classical path-area and group-stabilizer inputs are not claimed as external first discoveries.",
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
    print(json.dumps({"status": "ok", "round": 157,
                      "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                      "summary": result["summary"]},
                     ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
