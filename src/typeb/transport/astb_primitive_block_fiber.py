#!/usr/bin/env python3
"""Round 158: primitive-block descent and the legal height-area fiber.

For a balanced word w=u^k with rotationally primitive u, the full origin
height-area orbit, minimum-cut fiber, return number, and cyclic area all lift
with explicit factors.  Root filters descend exactly to u.  On the legal fiber,
A^-=0 and A^+=2*alpha^circ+n, so the u^0 slice of H_w collapses to the old
return-phase polynomial.  No area-partner scalar is proposed.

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
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-primitive-block-fiber.json"
EXHAUSTIVE_MAX_ORDER = 8
FORMULA_MAX_ORDER = 50
Term = tuple[int, int, int]


class VerificationError(ValueError):
    """A primitive-block, legal-fiber, root-filter, or witness check failed."""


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
    """Return the origin-anchored negative and positive height areas."""
    n = len(word) // 2
    validate_bits(n, word)
    heights = height_profile(word)
    return (-sum(min(height, 0) for height in heights),
            sum(max(height, 0) for height in heights))


def minimum_cut_positions(word: str) -> tuple[int, ...]:
    validate_bits(len(word) // 2, word)
    heights = height_profile(word)
    minimum = min(heights)
    return tuple(position for position in range(len(word))
                 if heights[position] == minimum)


def dyck_area(word: str) -> int:
    """Ordinary Dyck area, requiring a nonnegative balanced height profile."""
    n = len(word) // 2
    validate_bits(n, word)
    heights = height_profile(word)
    require(min(heights) >= 0 and heights[-1] == 0, word)
    return sum(heights[i - 1] for i, bit in enumerate(word, 1) if bit == "1")


def return_count(word: str) -> int:
    n = len(word) // 2
    area = dyck_area(word)
    require(area >= 0, word)
    heights = height_profile(word)
    return sum(height == 0 for height in heights[1:])


def cyclic_area(word: str) -> int:
    cuts = minimum_cut_positions(word)
    require(bool(cuts), word)
    areas = tuple(dyck_area(rotate_right(word, -cut)) for cut in cuts)
    require(len(set(areas)) == 1, (word, cuts, areas))
    return areas[0]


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
    """Return (primitive u, period g, repetition k), with w=u^k."""
    validate_bits(len(word) // 2, word)
    period = minimal_rotation_period(word)
    block = word[:period]
    lifts = len(word) // period
    require(block * lifts == word, word)
    require(minimal_rotation_period(block) == period, word)
    require(period % 2 == 0 and block.count("1") == period // 2, word)
    require((len(word) // 2) == lifts * (period // 2), word)
    return block, period, lifts


def orbit_terms(word: str) -> tuple[Term, ...]:
    validate_bits(len(word) // 2, word)
    result = []
    for phase in range(len(word)):
        negative, positive = height_areas(rotate_right(word, -phase))
        result.append((phase, negative, positive))
    return tuple(result)


def lifted_terms(base_terms: tuple[Term, ...], period: int,
                 lifts: int) -> tuple[Term, ...]:
    require(bool(base_terms) and period == len(base_terms) and lifts >= 1,
            (period, lifts))
    require(tuple(term[0] for term in base_terms) == tuple(range(period)),
            base_terms)
    return tuple(sorted((phase + lift * period, lifts * negative,
                         lifts * positive)
                        for phase, negative, positive in base_terms
                        for lift in range(lifts)))


def lifted_phases(phases: tuple[int, ...], period: int,
                  lifts: int) -> tuple[int, ...]:
    require(bool(phases) and lifts >= 1, (phases, lifts))
    return tuple(sorted(phase + lift * period for phase in phases
                        for lift in range(lifts)))


def evaluated_terms(terms: tuple[Term, ...], root: int,
                    exponent_scale: int = 1,
                    coefficient_scale: int = 1) -> tuple[list[int], ...]:
    """Exact evaluation at root=1 or -1, with sparse area coefficients."""
    require(root in {-1, 1} and exponent_scale >= 1 and coefficient_scale >= 1,
            (root, exponent_scale, coefficient_scale))
    coefficients: dict[tuple[int, int], int] = {}
    for phase, negative, positive in terms:
        key = (exponent_scale * negative, exponent_scale * positive)
        coefficients[key] = coefficients.get(key, 0) + \
            coefficient_scale * (root ** phase)
    return tuple([negative, positive, coefficient]
                 for (negative, positive), coefficient
                 in sorted(coefficients.items()))


def evaluated_phases(phases: tuple[int, ...], root: int) -> int:
    require(root in {-1, 1}, root)
    return sum(root ** phase for phase in phases)


def legal_slice(terms: tuple[Term, ...]) -> tuple[Term, ...]:
    require(bool(terms), "empty orbit")
    return tuple(term for term in terms if term[1] == 0)


def verify_order(n: int) -> dict:
    validate_order(n)
    words = balanced_words(n)
    orbit_hasher = hashlib.sha256()
    periodic_hasher = hashlib.sha256()
    nonprimitive = 0
    periodic_orbit_terms = 0
    legal_terms_checked = 0
    legal_rotation_block_checks = 0
    for word in words:
        terms = orbit_terms(word)
        cuts = minimum_cut_positions(word)
        legal = legal_slice(terms)
        require(tuple(term[0] for term in legal) == cuts, word)
        cyclic = cyclic_area(word)
        for phase, negative, positive in legal:
            rotated = rotate_right(word, -phase)
            require(negative == 0 and
                    positive == 2 * dyck_area(rotated) + n == 2 * cyclic + n,
                    (word, phase))
        legal_terms_checked += len(legal)

        block, period, lifts = primitive_block(word)
        base_terms = orbit_terms(block)
        base_cuts = minimum_cut_positions(block)
        base_cyclic = cyclic_area(block)
        require(lifted_terms(base_terms, period, lifts) == terms, word)
        require(lifted_phases(base_cuts, period, lifts) == cuts, word)
        require(len(cuts) == lifts * len(base_cuts), word)
        require(cyclic == lifts * base_cyclic, word)
        require(2 * cyclic + n == lifts * (2 * base_cyclic + period // 2), word)
        for cut in base_cuts:
            legal_base = rotate_right(block, -cut)
            legal_lift = rotate_right(word, -cut)
            require(legal_lift == legal_base * lifts, word)
            require(dyck_area(legal_lift) == lifts * dyck_area(legal_base), word)
            require(return_count(legal_lift) == lifts * return_count(legal_base)
                    == len(cuts), word)
            require(return_count(legal_base) == len(base_cuts), word)
        legal_rotation_block_checks += len(base_cuts)

        for root in (1, -1):
            require(evaluated_terms(terms, root) ==
                    evaluated_terms(base_terms, root, lifts, lifts), word)
            require(evaluated_phases(cuts, root) ==
                    lifts * evaluated_phases(base_cuts, root), word)
        orbit_hasher.update(canonical_bytes([
            word, period, lifts, terms, cuts, cyclic]))
        if lifts > 1:
            nonprimitive += 1
            periodic_orbit_terms += len(terms)
            periodic_hasher.update(canonical_bytes([
                word, block, period, lifts, base_cuts, cuts, base_cyclic, cyclic]))
    return {
        "n": n,
        "balanced_words_checked": len(words),
        "height_orbit_terms_checked": sum(2 * n for _ in words),
        "legal_fiber_terms_checked": legal_terms_checked,
        "dyck_height_area_identity_checks": legal_terms_checked,
        "primitive_block_lifts_checked": len(words),
        "nonprimitive_words": nonprimitive,
        "periodic_orbit_terms_checked": periodic_orbit_terms,
        "legal_rotation_block_checks": legal_rotation_block_checks,
        "compatible_root_filter_checks": 2 * len(words),
        "nontrivial_compatible_root_filter_checks": 2 * nonprimitive,
        "orbit_records_sha256": orbit_hasher.hexdigest(),
        "periodic_records_sha256": periodic_hasher.hexdigest(),
        "zero_negative_support_equals_minimum_cuts": True,
        "legal_slice_has_constant_positive_area": True,
    }


def main_band_certificate() -> dict:
    records = []
    positions = 0
    for n in range(2, FORMULA_MAX_ORDER + 1):
        base = "0" * n + "1" * n
        for r in range(2 * n):
            word = rotate_right(base, r)
            terms = orbit_terms(word)
            legal = legal_slice(terms)
            phase = (n + r) % (2 * n)
            require(legal == ((phase, 0, n * n),), (n, r, legal))
            require(cyclic_area(word) == n * (n - 1) // 2, (n, r))
            require(minimum_cut_positions(word) == (phase,), (n, r))
            records.append([n, r, phase, n * n])
            positions += 1
    return {
        "orders_checked": FORMULA_MAX_ORDER - 1,
        "positions_checked": positions,
        "records_sha256": value_digest(records),
        "legal_slice_formula": "[u^0]H_(z_r)=x^(n+r)*v^(n^2)",
        "return_phase_formula": "P_(z_r)=x^(n+r)*q^(binomial(n,2))",
        "collapse_identity": "v^n*P_(z_r)(x,v^2)=x^(n+r)*v^(n^2)",
    }


def mountain_block_certificate() -> dict:
    records = []
    pairs = 0
    for a in range(1, FORMULA_MAX_ORDER + 1):
        base = "0" * a + "1" * a
        base_terms = orbit_terms(base)
        base_cyclic = cyclic_area(base)
        require(base_cyclic == a * (a - 1) // 2, a)
        require(minimum_cut_positions(base) == (a,), a)
        for lifts in range(1, FORMULA_MAX_ORDER // a + 1):
            n = a * lifts
            period = 2 * a
            word = base * lifts
            block, actual_period, actual_lifts = primitive_block(word)
            require((block, actual_period, actual_lifts) ==
                    (base, period, lifts), (a, lifts))
            cuts = tuple(a + lift * period for lift in range(lifts))
            require(minimum_cut_positions(word) == cuts, (a, lifts))
            require(cyclic_area(word) == lifts * base_cyclic, (a, lifts))
            positive = lifts * a * a
            legal = legal_slice(orbit_terms(word))
            require(legal == tuple((phase, 0, positive) for phase in cuts),
                    (a, lifts, legal))
            require(orbit_terms(word) ==
                    lifted_terms(base_terms, period, lifts), (a, lifts))
            for root in (1, -1):
                require(evaluated_phases(cuts, root) ==
                        lifts * (root ** a), (a, lifts, root))
            records.append([a, lifts, n, period, cuts,
                            lifts * base_cyclic, positive])
            pairs += 1
    return {
        "orders_through": FORMULA_MAX_ORDER,
        "block_pairs_checked": pairs,
        "records_sha256": value_digest(records),
        "family": "w=(0^a 1^a)^k, n=a*k, g=2*a",
        "cuts": "C(w)={a+2*a*j:0<=j<k}",
        "cyclic_area": "alpha_circ(w)=k*binomial(a,2)",
        "return_phase": "Pi_w=x^a*(1+x^(2*a)+...+x^(2*a*(k-1)))",
        "legal_height_slice": "[u^0]H_w=v^(k*a^2)*Pi_w",
        "root_at_minus_one": "Pi_w(-1)=k*(-1)^a",
    }


def detailed_examples() -> dict:
    block = "110010"
    lifts = 2
    word = block * lifts
    period = minimal_rotation_period(word)
    base_cuts = minimum_cut_positions(block)
    cuts = minimum_cut_positions(word)
    base_area = cyclic_area(block)
    area = cyclic_area(word)
    base_terms = orbit_terms(block)
    terms = orbit_terms(word)
    require((period, base_cuts, cuts) == (6, (0, 4), (0, 4, 6, 10)),
            (period, base_cuts, cuts))
    require((base_area, area) == (1, 2), (base_area, area))
    require(height_areas(block) == (0, 5) and height_areas(word) == (0, 10),
            (height_areas(block), height_areas(word)))
    require(return_count(block) == 2 and return_count(word) == 4, word)
    require(orbit_terms(word) == lifted_terms(base_terms, period, lifts), word)
    require(evaluated_phases(cuts, -1) == 4 and
            lifts * evaluated_phases(base_cuts, -1) == 4, cuts)
    return {
        "two_return_primitive_block": {
            "primitive_block": block,
            "repetition": lifts,
            "word": word,
            "period": period,
            "base_cuts": list(base_cuts),
            "lifted_cuts": list(cuts),
            "base_cyclic_area": base_area,
            "lifted_cyclic_area": area,
            "base_return_count": return_count(block),
            "lifted_return_count": return_count(word),
            "base_height_areas": list(height_areas(block)),
            "lifted_height_areas": list(height_areas(word)),
            "return_phase_factorization": "Pi_w=(1+x^4)*(1+x^6)",
            "legal_height_slice": "[u^0]H_w=v^10*(1+x^4+x^6+x^10)",
            "compatible_root_example": "Pi_w(-1)=2*Pi_u(-1)=4",
            "noncompatible_root_vanishing": "Pi_w(zeta)=0 whenever zeta^6 != 1",
            "full_root_descent": (
                "H_w(zeta,U,V)=2*H_u(zeta,U^2,V^2) when zeta^6=1; "
                "otherwise H_w(zeta,U,V)=0"
            ),
        },
        "third_order_main_band": {
            "word": "000111",
            "legal_phase": 3,
            "legal_slice": "x^3*v^9",
            "cyclic_area": 3,
            "identity_check": "9=2*3+3",
        },
    }


def build_analysis() -> dict:
    exhaustive = [verify_order(n) for n in range(1, EXHAUSTIVE_MAX_ORDER + 1)]
    main_band = main_band_certificate()
    mountain = mountain_block_certificate()
    examples = detailed_examples()
    summary = {
        "exhaustive_orders": EXHAUSTIVE_MAX_ORDER,
        "balanced_words_checked": sum(row["balanced_words_checked"]
                                      for row in exhaustive),
        "height_orbit_terms_checked": sum(row["height_orbit_terms_checked"]
                                          for row in exhaustive),
        "legal_fiber_terms_checked": sum(row["legal_fiber_terms_checked"]
                                         for row in exhaustive),
        "dyck_height_area_identity_checks":
            sum(row["dyck_height_area_identity_checks"] for row in exhaustive),
        "primitive_block_lifts_checked": len(exhaustive) and
            sum(row["primitive_block_lifts_checked"] for row in exhaustive),
        "nonprimitive_words": sum(row["nonprimitive_words"] for row in exhaustive),
        "periodic_orbit_terms_checked":
            sum(row["periodic_orbit_terms_checked"] for row in exhaustive),
        "legal_rotation_block_checks":
            sum(row["legal_rotation_block_checks"] for row in exhaustive),
        "compatible_root_filter_checks":
            sum(row["compatible_root_filter_checks"] for row in exhaustive),
        "nontrivial_compatible_root_filter_checks":
            sum(row["nontrivial_compatible_root_filter_checks"]
                for row in exhaustive),
        "formula_orders": FORMULA_MAX_ORDER,
        "main_band_positions_checked": main_band["positions_checked"],
        "mountain_block_pairs_checked": mountain["block_pairs_checked"],
        "target_file_read": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }
    return {
        "metadata": {
            "round": 158,
            "section": 164,
            "title": "旋转本原块提升、根滤波下降与合法高度纤维坍缩",
            "module": "src/typeb/transport/astb_primitive_block_fiber.py",
            "witness": "见证/运输/astb-primitive-block-fiber.json",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
            "literature_status": (
                "The Dyck identity S=2*alpha+n is reproduced from the literature; "
                "primitive-word periodicity and the cycle lemma are classical inputs. "
                "Public searches did not locate this project-specific combination "
                "of AST_B primitive-block orbit descent and legal-fiber collapse; "
                "no external first-discovery claim is made."
            ),
            "literature_reference": (
                "A. L. Owczarek and T. Prellberg, Enumeration of area-weighted "
                "Dyck paths with restricted height, arXiv:1004.1699v2 "
                "(the identity n+2m for total step heights)"
            ),
        },
        "definitions": {
            "primitive_decomposition": (
                "w=u^k, where g=len(u) is the minimal positive rotation period "
                "of w and k=2*n/g; u is balanced and rotationally primitive"
            ),
            "height_orbit_polynomial": (
                "H_w(x,u,v)=sum_(r=0)^(2*n-1)x^r*u^(A^-(R^-r w))*v^(A^+(R^-r w))"
            ),
            "return_phase_polynomial": "Pi_w(x)=sum_(c in C(w))x^c",
            "area_return_phase_polynomial": (
                "P_w(x,q)=sum_(c in C(w))x^c*q^(alpha(R^-c w))"
            ),
            "legal_height_slice": "[u^0]H_w=sum_(c in C(w))x^c*v^(A^+(R^-c w))",
            "geometric_lift": "G_(g,k)(x)=1+x^g+...+x^((k-1)*g)",
        },
        "exhaustive_orders": exhaustive,
        "main_band_certificate": main_band,
        "mountain_block_certificate": mountain,
        "examples": examples,
        "summary": summary,
        "evidence_boundary": {
            "arbitrary_order_proved": [
                "For every Dyck word of semilength n, total height area equals 2*alpha+n.",
                "The zero-negative-area support of H_w is exactly the minimum-cut fiber C(w).",
                "On C(w), A^+=2*alpha_circ+n, so [u^0]H_w=v^n*P_w(x,v^2)=v^(2*alpha_circ+n)*Pi_w.",
                "If w=u^k has primitive rotation block u of length g, then every phase rotation is (R^-c u)^k and both height areas scale by k.",
                "Minimum cuts, return number, and cyclic area scale by k; H_w=H_u(x,u^k,v^k)*G_(g,k)(x).",
                "At a 2n-th root zeta, H_w(zeta,u,v) is zero when zeta^g != 1 and is k*H_u(zeta,u^k,v^k) when zeta^g=1.",
                "The same root-filter dichotomy holds for Pi_w, with k*Pi_u(zeta) in the compatible case.",
            ],
            "finite_computation_only": [
                "Exhaustive balanced-word, legal-fiber, and full-orbit verification is limited to orders one through eight.",
                "Compatible-root evaluations at 1 and -1 are exact finite checks; the general root-filter dichotomy is proved separately.",
                "Principal-band and repeated-mountain certificates through order fifty are finite checks of separately proved formulas.",
                "Stored digests certify finite records only and do not enlarge theorem scope.",
            ],
            "not_claimed": [
                "The Dyck total-height identity is a literature reproduction, not an external first discovery.",
                "Primitive-block descent is not a canonical pointing and does not remove the round-157 stabilizer obstruction.",
                "The legal slice is a collapse to an older polynomial, not a new complete coordinate or natural integer scalarization.",
                "No natural area partner, actual individual second exponent, arbitrary-order saved target, complete target decomposition, or original problem solution is claimed.",
                "Nonvanishing at a compatible root is not asserted without a separate base evaluation.",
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
    print(json.dumps({"status": "ok", "round": 158,
                      "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                      "summary": result["summary"]},
                     ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
