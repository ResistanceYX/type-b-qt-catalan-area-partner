#!/usr/bin/env python3
"""Independent standard-library replay for round 157.

No typeb import, saved-target read, file write, solver, or floating point is
used.  Words are recursively generated, orbit rotations use left slices, the
minimal period uses a doubled-string search, and area distributions use sparse
dictionaries.  The committed witness is compared field by field and byte by byte.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-origin-height-stabilizer.json"
MAX_ORDER = 8
FORMULA_ORDER = 50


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
    amount %= len(word)
    return word[amount:] + word[:amount]


def profile(word: str) -> tuple[int, ...]:
    running = 0
    answer = [0]
    for letter in word:
        running += 1 if letter == "1" else -1
        answer.append(running)
    return tuple(answer)


def areas(word: str) -> tuple[int, int, int, int, int, int]:
    validate(len(word) // 2, word)
    h = profile(word)
    neg = 0
    pos = 0
    for value in h:
        if value < 0:
            neg -= value
        elif value > 0:
            pos += value
    signed = 0
    absolute = 0
    for value in h:
        signed += value
        absolute += value if value >= 0 else -value
    require((signed, absolute) == (pos - neg, pos + neg), word)
    return neg, pos, signed, absolute, min(h), max(h)


def swapped(word: str) -> str:
    validate(len(word) // 2, word)
    table = str.maketrans("01", "10")
    return word.translate(table)


def cuts(word: str) -> tuple[int, ...]:
    h = profile(word)
    low = min(h)
    answer = []
    for index in range(len(word)):
        if h[index] == low:
            answer.append(index)
    return tuple(answer)


def period(word: str) -> int:
    validate(len(word) // 2, word)
    answer = (word + word).find(word, 1)
    require(1 <= answer <= len(word) and rotate(word, answer) == word,
            (word, answer))
    require(all(rotate(word, smaller) != word
                for smaller in range(1, answer)), (word, answer))
    return answer


def rotation_formula(word: str) -> tuple[int, int, int]:
    n = len(word) // 2
    neg, pos, signed, _, _, _ = areas(word)
    h = profile(word)
    truncated = h[:2 * n - 1]
    if word.endswith("1"):
        return (neg - 1 - len([v for v in truncated if v < 0]),
                pos + len([v for v in truncated if v >= 0]), signed + 2 * n)
    return (neg + len([v for v in truncated if v <= 0]),
            pos - 1 - len([v for v in truncated if v > 0]), signed - 2 * n)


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


def orbit_terms(word: str) -> tuple[tuple[int, int, int], ...]:
    answer = []
    for phase in range(len(word)):
        neg, pos, _, _, _, _ = areas(left_rotate(word, phase))
        answer.append((phase, neg, pos))
    return tuple(answer)


def shifted(terms: tuple[tuple[int, int, int], ...], amount: int = 1):
    modulus = len(terms)
    return tuple(sorted(((phase + amount) % modulus, neg, pos)
                        for phase, neg, pos in terms))


def factor(phases, g: int, modulus: int) -> dict:
    ordered = tuple(sorted(phases))
    require(len(set(ordered)) == len(ordered), phases)
    require(modulus % g == 0 and 1 <= g <= modulus, (g, modulus))
    base = tuple(sorted({phase % g for phase in ordered}))
    count = modulus // g
    sparse_expected = {base_phase + j * g
                       for base_phase in base for j in range(count)}
    require(tuple(sorted(sparse_expected)) == ordered,
            (ordered, base, g, modulus))
    return {"period": g, "lifts": count, "base_phases": list(base),
            "nontrivial": count > 1,
            "factor": "B(x)*(1+x^g+...+x^(m-g))"}


def scalars(values) -> dict[str, int]:
    neg, pos, signed, absolute, low, high = values
    return {
        "negative_area": neg,
        "positive_area": pos,
        "signed_area": signed,
        "negated_signed_area": -signed,
        "absolute_signed_area": -signed if signed < 0 else signed,
        "absolute_area": absolute,
        "depth": -low,
        "height": high,
        "height_range": high - low,
    }


def verify_order(n: int) -> dict:
    words = words_recursive(n)
    distribution = {}
    slices = [dict() for _ in range(2 * n)]
    orbit_hash = hashlib.sha256()
    periodic_hash = hashlib.sha256()
    nonprimitive = 0
    pair_changes = 0
    term_count = 0
    for word in words:
        current = areas(word)
        neg, pos, signed, _, _, _ = current
        distribution[(neg, pos)] = distribution.get((neg, pos), 0) + 1
        rotated = rotate(word)
        following = areas(rotated)
        require(following[:3] == rotation_formula(word), word)
        delta = 2 * n if word[-1] == "1" else -2 * n
        require(following[2] == signed + delta, word)
        require((following[2] - signed) % (2 * n) == 0, word)
        pair_changes += following[:2] != current[:2]

        terms = orbit_terms(word)
        require(orbit_terms(rotated) == shifted(terms), word)
        require(orbit_terms(swapped(word)) ==
                tuple((phase, pos2, neg2) for phase, neg2, pos2 in terms), word)
        require([term[0] for term in terms] == list(range(2 * n)), word)
        for phase, neg2, pos2 in terms:
            key = (neg2, pos2)
            slices[phase][key] = slices[phase].get(key, 0) + 1
        term_count += len(terms)
        orbit_hash.update(serialized([word, terms]))

        g = period(word)
        require(shifted(terms, g) == terms, word)
        cut_positions = cuts(word)
        f1 = factor(cut_positions, g, 2 * n)
        f2 = factor(range(2 * n), g, 2 * n)
        require(f1["lifts"] == f2["lifts"], word)
        if g != 2 * n:
            nonprimitive += 1
            periodic_hash.update(serialized([
                word, g, cut_positions, f1["base_phases"]]))

    require(all(row == distribution for row in slices), n)
    signed_sum = sum((pos - neg) * count
                     for (neg, pos), count in distribution.items())
    require(signed_sum == 0, n)
    require(all(count == distribution.get((pos, neg))
                for (neg, pos), count in distribution.items()), n)
    return {
        "n": n,
        "balanced_words_checked": len(words),
        "height_orbit_terms_checked": term_count,
        "rotation_law_checks": len(words),
        "signed_area_residue_checks": len(words),
        "rotation_covariance_checks": len(words),
        "complement_covariance_checks": len(words),
        "phase_aggregation_coefficients_checked": 2 * n * len(distribution),
        "area_pair_rotation_changes": pair_changes,
        "nonprimitive_words": nonprimitive,
        "equivariant_pointing_obstructions": nonprimitive,
        "geometric_factorizations_checked": 2 * len(words),
        "nontrivial_geometric_factorizations": 2 * nonprimitive,
        "area_distribution": [[neg, pos, count]
                              for (neg, pos), count in sorted(distribution.items())],
        "orbit_records_sha256": orbit_hash.hexdigest(),
        "periodic_records_sha256": periodic_hash.hexdigest(),
        "all_phase_slices_equal_global_distribution": True,
        "signed_area_global_sum_zero": True,
    }


def main_band_certificate() -> dict:
    records = []
    boundary_records = []
    positions = 0
    scalar_names = list(scalars(areas("01")))
    for n in range(2, FORMULA_ORDER + 1):
        base = "0" * n + "1" * n
        require(period(base) == 2 * n, n)
        base_terms = tuple(
            (phase, (n - min(phase, 2 * n - phase)) ** 2,
             min(phase, 2 * n - phase) ** 2)
            for phase in range(2 * n))
        require(orbit_terms(base) == base_terms, n)
        boundary = {}
        for r in range(2 * n):
            word = rotate(base, r)
            current = areas(word)
            d = min(r, 2 * n - r)
            expected = ((n - d) ** 2, d ** 2, n * (2 * d - n),
                        (n - d) ** 2 + d ** 2, d - n, d)
            require(current == expected, (n, r, current, expected))
            require(orbit_terms(word) == shifted(base_terms, r), (n, r))
            records.append([n, r, word, *current])
            positions += 1
            if r in (0, 2 * n - 1, 2 * n - 2):
                boundary[r] = current
        required = [n * n, 0, 1]
        ordered = [boundary[0], boundary[2 * n - 1], boundary[2 * n - 2]]
        values = {name: [scalars(current)[name] for current in ordered]
                  for name in scalar_names}
        require(all(row != required for row in values.values()), (n, values))
        boundary_records.append({"n": n, "required": required,
                                 "scalar_values": values})
    return {
        "orders_checked": FORMULA_ORDER - 1,
        "positions_checked": positions,
        "records_sha256": digest(records),
        "boundary_records_sha256": digest(boundary_records),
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
    for n in range(2, FORMULA_ORDER + 1):
        word = "10" * n
        require(period(word) == 2, n)
        cut_positions = cuts(word)
        require(cut_positions == tuple(range(0, 2 * n, 2)), n)
        f1 = factor(cut_positions, 2, 2 * n)
        require(f1["base_phases"] == [0] and f1["lifts"] == n, n)
        terms = orbit_terms(word)
        require(terms[:2] == ((0, 0, n), (1, n, 0)), n)
        f2 = factor(range(2 * n), 2, 2 * n)
        require(f2["base_phases"] == [0, 1] and f2["lifts"] == n, n)
        records.append([n, word, cut_positions, terms[:2]])
    return {
        "orders_checked": FORMULA_ORDER - 1,
        "records_sha256": digest(records),
        "return_phase_factor": "Pi_((10)^n)=1+x^2+...+x^(2n-2)",
        "height_phase_factor": (
            "H_((10)^n)=(v^n+x*u^n)*(1+x^2+...+x^(2n-2))"
        ),
        "root_vanishing": "H(zeta,u,v)=Pi(zeta)=0 whenever zeta^2 != 1",
        "pointing_contradiction": "kappa(w)=kappa(R^2 w)=kappa(w)+2 mod 2n",
    }


def detailed_examples() -> dict:
    word = "0011"
    rotated = rotate(word)
    periodic_word = "101010"
    g = period(periodic_word)
    cut_positions = cuts(periodic_word)
    f = factor(cut_positions, g, 6)
    terms = orbit_terms(periodic_word)
    require((word, rotated) == ("0011", "1001"), rotated)
    require((g, cut_positions) == (2, (0, 2, 4)), (g, cut_positions))
    require(f["base_phases"] == [0] and f["lifts"] == 3, f)
    require(terms[:2] == ((0, 0, 3), (1, 3, 0)), terms)
    base3_terms = orbit_terms("000111")
    expected3 = ((0, 9, 0), (1, 4, 1), (2, 1, 4),
                 (3, 0, 9), (4, 1, 4), (5, 4, 1))
    require(base3_terms == expected3, base3_terms)
    return {
        "rotation_noninvariance": {
            "word": word,
            "areas_Aminus_Aplus_signed_absolute_min_max": list(areas(word)),
            "right_rotation": rotated,
            "rotated_areas": list(areas(rotated)),
            "signed_change": areas(rotated)[2] - areas(word)[2],
        },
        "periodic_third_order_example": {
            "word": periodic_word,
            "minimal_period": g,
            "minimum_cuts": list(cut_positions),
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
    exhaustive = [verify_order(n) for n in range(1, MAX_ORDER + 1)]
    main_band = main_band_certificate()
    alternating = alternating_period_certificate()
    examples = detailed_examples()
    summary = {
        "exhaustive_orders": MAX_ORDER,
        "balanced_words_checked": sum(row["balanced_words_checked"] for row in exhaustive),
        "height_orbit_terms_checked": sum(row["height_orbit_terms_checked"] for row in exhaustive),
        "rotation_law_checks": sum(row["rotation_law_checks"] for row in exhaustive),
        "rotation_covariance_checks": sum(row["rotation_covariance_checks"] for row in exhaustive),
        "complement_covariance_checks": sum(row["complement_covariance_checks"] for row in exhaustive),
        "nonprimitive_words": sum(row["nonprimitive_words"] for row in exhaustive),
        "geometric_factorizations_checked": sum(row["geometric_factorizations_checked"] for row in exhaustive),
        "nontrivial_geometric_factorizations": sum(row["nontrivial_geometric_factorizations"] for row in exhaustive),
        "formula_orders": FORMULA_ORDER,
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
        "status": "independent-ok", "round": 157, "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "summary": result["summary"],
    }, ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
