#!/usr/bin/env python3
"""Independent standard-library replay for round 158.

No typeb import, saved-target read, file write, solver, or floating point is
used.  Balanced words are generated recursively, phase rotations use left
slices, Dyck area uses one-position sums, and minimal periods use doubled-string
search.  Sparse evaluations and independent block checks reconstruct the whole
witness field by field and byte by byte.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-primitive-block-fiber.json"
MAX_ORDER = 8
FORMULA_ORDER = 50
Term = tuple[int, int, int]


class VerificationError(ValueError):
    pass


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def serialized(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def digest(value: object) -> str:
    return hashlib.sha256(json.dumps(
        value, ensure_ascii=False, sort_keys=True,
        separators=(",", ":")).encode("utf-8")).hexdigest()


def validate(n: int, word: str | None = None) -> None:
    require(type(n) is int and n >= 1, n)
    if word is not None:
        require(type(word) is str and len(word) == 2 * n and
                set(word) <= {"0", "1"} and word.count("1") == n, (n, word))


def rotate(word: str, amount: int = 1) -> str:
    require(bool(word), word)
    amount %= len(word)
    return word[-amount:] + word[:-amount] if amount else word


def left_rotate(word: str, amount: int) -> str:
    require(bool(word), word)
    amount %= len(word)
    return word[amount:] + word[:amount]


def profile(word: str) -> tuple[int, ...]:
    running = 0
    answer = [0]
    for letter in word:
        require(letter in {"0", "1"}, word)
        running += 1 if letter == "1" else -1
        answer.append(running)
    return tuple(answer)


def areas(word: str) -> tuple[int, int]:
    validate(len(word) // 2, word)
    negative = 0
    positive = 0
    for value in profile(word):
        if value < 0:
            negative -= value
        elif value > 0:
            positive += value
    return negative, positive


def cuts(word: str) -> tuple[int, ...]:
    validate(len(word) // 2, word)
    heights = profile(word)
    low = min(heights)
    return tuple(index for index in range(len(word)) if heights[index] == low)


def dyck_area(word: str) -> int:
    """Independent formula alpha=sum_k(2k-1-p_k), with a Dyck check."""
    n = len(word) // 2
    validate(n, word)
    heights = profile(word)
    require(min(heights) >= 0 and heights[-1] == 0, word)
    positions = [index for index, letter in enumerate(word, 1) if letter == "1"]
    require(len(positions) == n, word)
    return sum(2 * k - 1 - position
               for k, position in enumerate(positions, 1))


def returns(word: str) -> int:
    dyck_area(word)
    return sum(value == 0 for value in profile(word)[1:])


def cycle_area(word: str) -> int:
    positions = cuts(word)
    values = [dyck_area(left_rotate(word, position)) for position in positions]
    require(values and all(value == values[0] for value in values), word)
    return values[0]


def words_recursive(n: int) -> list[str]:
    validate(n)
    answer = []

    def visit(prefix: str, ones: int, zeros: int) -> None:
        if len(prefix) == 2 * n:
            if ones == zeros == n:
                answer.append(prefix)
            return
        if ones < n:
            visit(prefix + "1", ones + 1, zeros)
        if zeros < n:
            visit(prefix + "0", ones, zeros + 1)

    visit("", 0, 0)
    answer.sort()
    require(len(answer) == math.comb(2 * n, n), n)
    return answer


def period(word: str) -> int:
    validate(len(word) // 2, word)
    answer = (word + word).find(word, 1)
    require(1 <= answer <= len(word) and rotate(word, answer) == word,
            (word, answer))
    require(all(rotate(word, smaller) != word
                for smaller in range(1, answer)), (word, answer))
    return answer


def primitive(word: str) -> tuple[str, int, int]:
    g = period(word)
    block = word[:g]
    k = len(word) // g
    require(block * k == word and period(block) == g, word)
    require(g % 2 == 0 and block.count("1") == g // 2, word)
    require(len(word) // 2 == k * (g // 2), word)
    return block, g, k


def orbit_terms(word: str) -> tuple[Term, ...]:
    validate(len(word) // 2, word)
    result = []
    for phase in range(len(word)):
        negative, positive = areas(left_rotate(word, phase))
        result.append((phase, negative, positive))
    return tuple(result)


def lift_terms(base: tuple[Term, ...], g: int, k: int) -> tuple[Term, ...]:
    require(base and len(base) == g and k >= 1, (g, k))
    require([term[0] for term in base] == list(range(g)), base)
    sparse = [(phase + j * g, k * negative, k * positive)
              for phase, negative, positive in base for j in range(k)]
    return tuple(sorted(sparse))


def lift_phases(phases: tuple[int, ...], g: int, k: int) -> tuple[int, ...]:
    require(phases and k >= 1, (phases, k))
    return tuple(sorted(phase + j * g for phase in phases for j in range(k)))


def evaluate(terms: tuple[Term, ...], root: int,
             exponent_scale: int = 1,
             coefficient_scale: int = 1) -> tuple[list[int], ...]:
    require(root in (-1, 1) and exponent_scale >= 1 and coefficient_scale >= 1,
            (root, exponent_scale, coefficient_scale))
    sparse = {}
    for phase, negative, positive in terms:
        key = (exponent_scale * negative, exponent_scale * positive)
        sparse[key] = sparse.get(key, 0) + coefficient_scale * root ** phase
    return tuple([negative, positive, coefficient]
                 for (negative, positive), coefficient in sorted(sparse.items()))


def evaluate_phases(phases: tuple[int, ...], root: int) -> int:
    require(root in (-1, 1), root)
    return sum(root ** phase for phase in phases)


def zero_negative(terms: tuple[Term, ...]) -> tuple[Term, ...]:
    require(bool(terms), terms)
    return tuple(term for term in terms if term[1] == 0)


def verify_order(n: int) -> dict:
    validate(n)
    words = words_recursive(n)
    orbit_hasher = hashlib.sha256()
    periodic_hasher = hashlib.sha256()
    nonprimitive = 0
    periodic_orbit_terms = 0
    legal_terms_checked = 0
    legal_rotation_block_checks = 0
    for word in words:
        terms = orbit_terms(word)
        positions = cuts(word)
        legal = zero_negative(terms)
        require(tuple(term[0] for term in legal) == positions, word)
        circular_area = cycle_area(word)
        for phase, negative, positive in legal:
            rotated = left_rotate(word, phase)
            require(negative == 0 and
                    positive == 2 * dyck_area(rotated) + n == 2 * circular_area + n,
                    (word, phase))
        legal_terms_checked += len(legal)

        block, g, k = primitive(word)
        base_terms = orbit_terms(block)
        base_cuts = cuts(block)
        base_area = cycle_area(block)
        require(lift_terms(base_terms, g, k) == terms, word)
        require(lift_phases(base_cuts, g, k) == positions, word)
        require(len(positions) == k * len(base_cuts), word)
        require(circular_area == k * base_area, word)
        require(2 * circular_area + n == k * (2 * base_area + g // 2), word)
        for cut in base_cuts:
            base_dyck = left_rotate(block, cut)
            lifted_dyck = left_rotate(word, cut)
            require(lifted_dyck == base_dyck * k, word)
            require(dyck_area(lifted_dyck) == k * dyck_area(base_dyck), word)
            require(returns(lifted_dyck) == k * returns(base_dyck)
                    == len(positions), word)
            require(returns(base_dyck) == len(base_cuts), word)
        legal_rotation_block_checks += len(base_cuts)

        for root in (1, -1):
            require(evaluate(terms, root) == evaluate(base_terms, root, k, k), word)
            require(evaluate_phases(positions, root) ==
                    k * evaluate_phases(base_cuts, root), word)
        orbit_hasher.update(serialized([
            word, g, k, terms, positions, circular_area]))
        if k > 1:
            nonprimitive += 1
            periodic_orbit_terms += len(terms)
            periodic_hasher.update(serialized([
                word, block, g, k, base_cuts, positions, base_area, circular_area]))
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
    for n in range(2, FORMULA_ORDER + 1):
        base = "0" * n + "1" * n
        for r in range(2 * n):
            word = rotate(base, r)
            terms = orbit_terms(word)
            legal = zero_negative(terms)
            phase = (n + r) % (2 * n)
            require(legal == ((phase, 0, n * n),), (n, r, legal))
            require(cycle_area(word) == n * (n - 1) // 2, (n, r))
            require(cuts(word) == (phase,), (n, r))
            records.append([n, r, phase, n * n])
            positions += 1
    return {
        "orders_checked": FORMULA_ORDER - 1,
        "positions_checked": positions,
        "records_sha256": digest(records),
        "legal_slice_formula": "[u^0]H_(z_r)=x^(n+r)*v^(n^2)",
        "return_phase_formula": "P_(z_r)=x^(n+r)*q^(binomial(n,2))",
        "collapse_identity": "v^n*P_(z_r)(x,v^2)=x^(n+r)*v^(n^2)",
    }


def mountain_block_certificate() -> dict:
    records = []
    pairs = 0
    for a in range(1, FORMULA_ORDER + 1):
        base = "0" * a + "1" * a
        base_terms = orbit_terms(base)
        base_cyclic = cycle_area(base)
        require(base_cyclic == a * (a - 1) // 2, a)
        require(cuts(base) == (a,), a)
        for lifts in range(1, FORMULA_ORDER // a + 1):
            n = a * lifts
            g = 2 * a
            word = base * lifts
            block, actual_period, actual_lifts = primitive(word)
            require((block, actual_period, actual_lifts) ==
                    (base, g, lifts), (a, lifts))
            positions = tuple(a + lift * g for lift in range(lifts))
            require(cuts(word) == positions, (a, lifts))
            require(cycle_area(word) == lifts * base_cyclic, (a, lifts))
            positive = lifts * a * a
            legal = zero_negative(orbit_terms(word))
            require(legal == tuple((phase, 0, positive) for phase in positions),
                    (a, lifts, legal))
            require(orbit_terms(word) == lift_terms(base_terms, g, lifts),
                    (a, lifts))
            for root in (1, -1):
                require(evaluate_phases(positions, root) ==
                        lifts * (root ** a), (a, lifts, root))
            records.append([a, lifts, n, g, positions,
                            lifts * base_cyclic, positive])
            pairs += 1
    return {
        "orders_through": FORMULA_ORDER,
        "block_pairs_checked": pairs,
        "records_sha256": digest(records),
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
    g = period(word)
    base_cuts = cuts(block)
    positions = cuts(word)
    base_area = cycle_area(block)
    area = cycle_area(word)
    base_terms = orbit_terms(block)
    terms = orbit_terms(word)
    require((g, base_cuts, positions) == (6, (0, 4), (0, 4, 6, 10)),
            (g, base_cuts, positions))
    require((base_area, area) == (1, 2), (base_area, area))
    require(areas(block) == (0, 5) and areas(word) == (0, 10),
            (areas(block), areas(word)))
    require(returns(block) == 2 and returns(word) == 4, word)
    require(orbit_terms(word) == lift_terms(base_terms, g, lifts), word)
    require(evaluate_phases(positions, -1) == 4 and
            lifts * evaluate_phases(base_cuts, -1) == 4, positions)
    return {
        "two_return_primitive_block": {
            "primitive_block": block,
            "repetition": lifts,
            "word": word,
            "period": g,
            "base_cuts": list(base_cuts),
            "lifted_cuts": list(positions),
            "base_cyclic_area": base_area,
            "lifted_cyclic_area": area,
            "base_return_count": returns(block),
            "lifted_return_count": returns(word),
            "base_height_areas": list(areas(block)),
            "lifted_height_areas": list(areas(word)),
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
    exhaustive = [verify_order(n) for n in range(1, MAX_ORDER + 1)]
    main_band = main_band_certificate()
    mountain = mountain_block_certificate()
    examples = detailed_examples()
    summary = {
        "exhaustive_orders": MAX_ORDER,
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
        "formula_orders": FORMULA_ORDER,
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


def replay(path: str | Path = DEFAULT_WITNESS,
           expected_hash: str | None = None) -> dict:
    path = Path(path)
    raw_bytes = path.read_bytes()
    actual_hash = hashlib.sha256(raw_bytes).hexdigest()
    if expected_hash is not None:
        require(actual_hash == expected_hash,
                ("sha256 mismatch", actual_hash, expected_hash))
    raw = json.loads(raw_bytes)
    rebuilt = build_analysis()
    require(raw == rebuilt,
            "field mismatch between witness and independent reconstruction")
    require(serialized(rebuilt) == raw_bytes,
            "byte mismatch in canonical serialization")
    return rebuilt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", type=Path, default=DEFAULT_WITNESS)
    parser.add_argument("--sha256")
    args = parser.parse_args()
    result = replay(args.witness, args.sha256)
    raw = args.witness.read_bytes()
    print(json.dumps({
        "status": "independent-ok", "round": 158, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
