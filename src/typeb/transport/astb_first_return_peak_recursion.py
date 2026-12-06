#!/usr/bin/env python3
"""Round 161: first-return closure of Dyck peak/valley statistics.

For d=1u0v, with k=|u|/2+1, ordinary area alpha, peak count p,
peak-position major M, and peak-height excess H=sum_peaks(ht-1) obey

    alpha=alpha_u+alpha_v+k-1,
    p=p_u+p_v+[k=1],
    M=M_u+p_u+M_v+2*k*p_v+[k=1],
    H=H_u+H_v+p_u.

Valleys add no independent coordinate on a nonempty Dyck word:
l=p-1 and N=M-n.  The four-variable joint generating function is checked
against direct enumeration.  Explicit families separate area, M, and H.
All these are statistics of a legal Dyck representative.  Forgetting the
original balanced-word phase makes every such statistic rotation invariant;
the zero and full Type B endpoints share 1^n0^n but require different second
exponents.  Thus this closure is not a natural area partner.  No saved target
file or solver is read.  The major/des and sumpeaks/npea recursions have a
literature precedent in Cheng--Elizalde--Kasraoui--Sagan, arXiv:1112.6014.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from collections import Counter
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "astb-first-return-peak-recursion.json"
EXHAUSTIVE_MAX_ORDER = 8
FAMILY_MIN_ORDER = 4
AREA_FAMILY_MIN_ORDER = 5
HEIGHT_FAMILY_MIN_ORDER = 6
FORMULA_MAX_ORDER = 50
Stat = tuple[int, int, int, int, int, int]  # alpha,p,M,H,l,N
Poly = tuple[tuple[int, int, int, int, int], ...]  # alpha,M,p,H,coefficient


class VerificationError(ValueError):
    """A Dyck statistic, recursion, separation, or witness check failed."""


def require(condition: bool, message: object) -> None:
    if not condition:
        raise VerificationError(message)


def canonical_bytes(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       separators=(",", ":")) + "\n").encode("utf-8")


def digest_update(digest: "hashlib._Hash", value: object) -> None:
    digest.update(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())
    digest.update(b"\n")


def validate_order(n: int) -> None:
    require(type(n) is int and n >= 0, n)


def height_profile(word: str) -> tuple[int, ...]:
    require(type(word) is str and set(word) <= {"0", "1"}, word)
    height = 0
    result = [0]
    for bit in word:
        height += 1 if bit == "1" else -1
        result.append(height)
    return tuple(result)


def validate_dyck(word: str) -> None:
    require(type(word) is str and len(word) % 2 == 0 and
            set(word) <= {"0", "1"}, word)
    n = len(word) // 2
    require(word.count("1") == n, (word, "unbalanced"))
    heights = height_profile(word)
    require(not heights or (heights[-1] == 0 and min(heights) >= 0),
            (word, "not Dyck"))


def rotate_left(word: str, amount: int) -> str:
    require(type(word) is str and bool(word), word)
    amount %= len(word)
    return word[amount:] + word[:amount]


def dyck_words(n: int) -> list[str]:
    validate_order(n)
    answer: list[str] = []

    def visit(prefix: str, ones: int, zeros: int, height: int) -> None:
        if len(prefix) == 2 * n:
            require(ones == zeros == n and height == 0, (n, prefix))
            answer.append(prefix)
            return
        if ones < n:
            visit(prefix + "1", ones + 1, zeros, height + 1)
        if zeros < n and height > 0:
            visit(prefix + "0", ones, zeros + 1, height - 1)

    visit("", 0, 0, 0)
    answer.sort()
    require(len(answer) == math.comb(2 * n, n) // (n + 1), n)
    return answer


def first_return_split(word: str) -> tuple[str, str, int]:
    validate_dyck(word)
    require(bool(word), "empty word has no first-return split")
    heights = height_profile(word)
    position = next(i for i in range(1, len(word) + 1) if heights[i] == 0)
    require(position % 2 == 0, (word, position))
    k = position // 2
    u, v = word[1:position - 1], word[position:]
    require(word == "1" + u + "0" + v, (word, u, v))
    validate_dyck(u)
    validate_dyck(v)
    require(len(u) == 2 * (k - 1), (word, k, u))
    return u, v, k


def direct_statistics(word: str) -> Stat:
    validate_dyck(word)
    heights = height_profile(word)
    area = sum(heights[i] for i, bit in enumerate(word) if bit == "1")
    peaks = tuple(i for i in range(len(word) - 1) if word[i:i + 2] == "10")
    valleys = tuple(i for i in range(len(word) - 1) if word[i:i + 2] == "01")
    major = sum(i + 1 for i in peaks)
    valley_major = sum(i + 1 for i in valleys)
    # At a peak 10, the pre-up height heights[i] equals ht(peak)-1.
    peak_excess = sum(heights[i] for i in peaks)
    return area, len(peaks), major, peak_excess, len(valleys), valley_major


@lru_cache(maxsize=None)
def recursive_statistics(word: str) -> Stat:
    validate_dyck(word)
    if not word:
        return (0, 0, 0, 0, 0, 0)
    u, v, k = first_return_split(word)
    left = recursive_statistics(u)
    right = recursive_statistics(v)
    outer = int(k == 1)
    tail = int(bool(v))
    area = left[0] + right[0] + k - 1
    peaks = left[1] + right[1] + outer
    major = left[2] + left[1] + right[2] + 2 * k * right[1] + outer
    peak_excess = left[3] + right[3] + left[1]
    valleys = left[4] + right[4] + tail
    valley_major = (left[5] + left[4] + right[5] +
                    2 * k * right[4] + 2 * k * tail)
    return area, peaks, major, peak_excess, valleys, valley_major


def stat_json(stat: Stat) -> list[int]:
    return list(stat)


def poly_add(left: Counter, right: Counter) -> Counter:
    answer = Counter(left)
    answer.update(right)
    return +answer


def poly_substitute(poly: Poly, major_per_peak: int,
                    height_per_peak: int) -> Counter:
    """Replace z by t^major_per_peak*y^height_per_peak*z."""
    answer: Counter = Counter()
    for area, major, peaks, excess, coefficient in poly:
        answer[(area, major + major_per_peak * peaks, peaks,
                excess + height_per_peak * peaks)] += coefficient
    return +answer


def poly_product(left: Counter, right: Counter, area_shift: int,
                 outer_peak: bool) -> Counter:
    answer: Counter = Counter()
    for (a, m, p, h), c in left.items():
        for (b, n, q, g), d in right.items():
            answer[(a + b + area_shift, m + n + int(outer_peak),
                    p + q + int(outer_peak), h + g)] += c * d
    return +answer


def poly_tuple(value: Counter) -> Poly:
    return tuple(sorted((a, m, p, h, int(c))
                        for (a, m, p, h), c in value.items() if c))


@lru_cache(maxsize=None)
def joint_polynomial(n: int) -> Poly:
    """F_n(q,t,z,y)=sum_d q^alpha(d)t^M(d)z^p(d)y^H(d)."""
    validate_order(n)
    if n == 0:
        return ((0, 0, 0, 0, 1),)
    result: Counter = Counter()
    for k in range(1, n + 1):
        # Left: z -> t*z*y.  Right: z -> t^(2*k)*z.
        left = poly_substitute(joint_polynomial(k - 1), 1, 1)
        right = poly_substitute(joint_polynomial(n - k), 2 * k, 0)
        result = poly_add(result, poly_product(left, right, k - 1, k == 1))
    answer = poly_tuple(result)
    require(sum(term[-1] for term in answer) ==
            math.comb(2 * n, n) // (n + 1), n)
    return answer


def direct_polynomial(n: int) -> Poly:
    result: Counter = Counter()
    for word in dyck_words(n):
        area, peaks, major, excess, _, _ = direct_statistics(word)
        result[(area, major, peaks, excess)] += 1
    return poly_tuple(result)


def polynomial_digest(poly: Poly) -> str:
    text = ";".join(",".join(map(str, term)) for term in poly)
    return hashlib.sha256(text.encode("ascii")).hexdigest()


def verify_order(n: int) -> dict:
    words = dyck_words(n)
    records = hashlib.sha256()
    recursive_checks = identity_checks = 0
    for word in words:
        direct = direct_statistics(word)
        recursive = recursive_statistics(word)
        require(direct == recursive, (n, word, direct, recursive))
        recursive_checks += 1
        if word:
            require(direct[1] == direct[4] + 1 and
                    direct[2] == direct[5] + n, (n, word, direct))
            identity_checks += 1
            u, v, k = first_return_split(word)
            require(len(u) // 2 + len(v) // 2 + 1 == n and
                    1 <= k <= n, (n, word, u, v, k))
        digest_update(records, [word, stat_json(direct)])
    direct_poly = direct_polynomial(n)
    recursive_poly = joint_polynomial(n)
    require(direct_poly == recursive_poly,
            (n, "joint polynomial mismatch", direct_poly, recursive_poly))
    return {
        "order": n,
        "dyck_words_checked": len(words),
        "direct_recursive_statistic_checks": recursive_checks,
        "peak_valley_identity_checks": identity_checks,
        "joint_polynomial_matches_direct_enumeration": True,
        "joint_polynomial_term_count": len(direct_poly),
        "joint_polynomial_coefficient_sum": sum(t[-1] for t in direct_poly),
        "joint_polynomial_sha256": polynomial_digest(direct_poly),
        "records_sha256": records.hexdigest(),
    }


def prefixed_word(prefix: int, core: str) -> str:
    require(type(prefix) is int and prefix >= 0, prefix)
    validate_dyck(core)
    return "10" * prefix + core


def expected_prefix_stat(prefix: int, core: str) -> tuple[int, int, int, int]:
    area, peaks, major, excess, _, _ = direct_statistics(core)
    return (area, peaks + prefix,
            major + prefix * prefix + 2 * prefix * peaks, excess)


def family_words(n: int) -> tuple[str, str, str, str]:
    require(type(n) is int and n >= FAMILY_MIN_ORDER, n)
    return (prefixed_word(n - 4, "11100010"),
            prefixed_word(n - 4, "11010100"),
            prefixed_word(n - 3, "110010"),
            prefixed_word(n - 3, "101100"))


def area_family_words(n: int) -> tuple[str, str]:
    require(type(n) is int and n >= AREA_FAMILY_MIN_ORDER, n)
    return (prefixed_word(n - 5, "1101100010"),
            prefixed_word(n - 5, "1100110100"))


def height_family_words(n: int) -> tuple[str, str]:
    require(type(n) is int and n >= HEIGHT_FAMILY_MIN_ORDER, n)
    return (prefixed_word(n - 6, "111010001100"),
            prefixed_word(n - 6, "101111000010"))


def verify_family_order(n: int) -> dict:
    words = family_words(n)
    cores = ("11100010", "11010100", "110010", "101100")
    prefixes = (n - 4, n - 4, n - 3, n - 3)
    stats = tuple(direct_statistics(word) for word in words)
    for word, stat, core, prefix in zip(words, stats, cores, prefixes):
        require(stat == recursive_statistics(word), (n, word))
        require(stat[:4] == expected_prefix_stat(prefix, core), (n, word, stat))
        require(stat[1] == stat[4] + 1 and stat[2] == stat[5] + n,
                (n, word, stat))
    expected = (
        (3, n - 2, n * n - 4 * n + 10, 2),
        (3, n - 1, n * n - 2 * n + 4, 3),
        (1, n - 1, n * n - 2 * n + 4, 1),
        (1, n - 1, n * n - 2 * n + 2, 1),
    )
    require(tuple(stat[:4] for stat in stats) == expected, (n, stats, expected))
    a, b, c, d = stats
    require(a[0] == b[0] and (a[1], a[3]) != (b[1], b[3]), n)
    require((b[1], b[2]) == (c[1], c[2]) and b[0] != c[0], n)
    require((c[0], c[1], c[3]) == (d[0], d[1], d[3]) and c[2] != d[2], n)
    return {
        "order": n,
        "words": list(words),
        "statistics_alpha_p_M_H": [list(stat[:4]) for stat in stats],
        "same_area_peak_and_height_separation": True,
        "area_not_determined_by_p_M": True,
        "major_not_determined_by_area_p_H": True,
    }


def verify_area_family_order(n: int) -> dict:
    words = area_family_words(n)
    stats = tuple(direct_statistics(word) for word in words)
    for word, stat, core in zip(words, stats,
                                ("1101100010", "1100110100")):
        require(stat == recursive_statistics(word), (n, word))
        require(stat[:4] == expected_prefix_stat(n - 5, core), (n, word, stat))
        require(stat[1] == stat[4] + 1 and stat[2] == stat[5] + n,
                (n, word, stat))
    shared = (n - 2, n * n - 4 * n + 11, 3)
    require(tuple(stat[1:4] for stat in stats) == (shared, shared),
            (n, stats, shared))
    require(tuple(stat[0] for stat in stats) == (4, 3), (n, stats))
    return {
        "order": n,
        "words": list(words),
        "area_values": [4, 3],
        "shared_p_M_H": list(shared),
        "area_not_determined_by_p_M_H": True,
    }


def verify_height_family_order(n: int) -> dict:
    words = height_family_words(n)
    stats = tuple(direct_statistics(word) for word in words)
    for word in words:
        stat = direct_statistics(word)
        require(stat == recursive_statistics(word), (n, word))
        require(stat[1] == stat[4] + 1 and stat[2] == stat[5] + n,
                (n, word, stat))
    expected = (6, n - 3, n * n - 6 * n + 18)
    require(tuple(stat[:3] for stat in stats) == (expected, expected),
            (n, stats, expected))
    require(tuple(stat[3] for stat in stats) == (5, 3), (n, stats))
    return {
        "order": n,
        "words": list(words),
        "shared_alpha_p_M": list(expected),
        "peak_height_excess_values": [5, 3],
        "peak_height_excess_not_determined_by_alpha_p_M": True,
    }


def family_certificate() -> dict:
    rows = [verify_family_order(n) for n in range(FAMILY_MIN_ORDER,
                                                  FORMULA_MAX_ORDER + 1)]
    area_rows = [verify_area_family_order(n)
                 for n in range(AREA_FAMILY_MIN_ORDER, FORMULA_MAX_ORDER + 1)]
    height_rows = [verify_height_family_order(n)
                   for n in range(HEIGHT_FAMILY_MIN_ORDER,
                                  FORMULA_MAX_ORDER + 1)]
    return {
        "area_major_family_range": [FAMILY_MIN_ORDER, FORMULA_MAX_ORDER],
        "area_major_orders_checked": len(rows),
        "area_major_words_checked": 4 * len(rows),
        "area_major_rows": rows,
        "area_height_family_range": [AREA_FAMILY_MIN_ORDER, FORMULA_MAX_ORDER],
        "area_height_orders_checked": len(area_rows),
        "area_height_words_checked": 2 * len(area_rows),
        "area_height_rows": area_rows,
        "height_family_range": [HEIGHT_FAMILY_MIN_ORDER, FORMULA_MAX_ORDER],
        "height_orders_checked": len(height_rows),
        "height_words_checked": 2 * len(height_rows),
        "height_rows": height_rows,
        "prefix_formula": (
            "for d'=(10)^r d: alpha'=alpha, p'=p+r, "
            "M'=M+r^2+2*r*p, H'=H"
        ),
    }


def phase_obstruction_certificate() -> dict:
    rows = []
    for n in range(2, FORMULA_MAX_ORDER + 1):
        zero = "0" * n + "1" * n
        full = "0" * (n - 1) + "1" * n + "0"
        zero_dyck = rotate_left(zero, n)
        full_dyck = rotate_left(full, n - 1)
        representative = "1" * n + "0" * n
        require(zero_dyck == full_dyck == representative, n)
        stat = direct_statistics(representative)
        expected = (n * (n - 1) // 2, 1, n, n - 1, 0, 0)
        require(stat == expected == recursive_statistics(representative),
                (n, stat, expected))
        rows.append({
            "order": n,
            "zero_balanced_word": zero,
            "full_balanced_word": full,
            "zero_legal_rotation": n,
            "full_legal_rotation": n - 1,
            "shared_dyck_representative": representative,
            "shared_alpha_p_M_H_l_N": stat_json(stat),
            "required_zero_second_exponent": n * n,
            "required_full_second_exponent": 0,
            "representative_only_statistic_can_distinguish_endpoints": False,
        })
    return {
        "formula_range": [2, FORMULA_MAX_ORDER],
        "orders_checked": len(rows),
        "shared_representative_formula": "1^n0^n",
        "shared_statistics_formula": (
            "alpha=binomial(n,2), p=1, M=n, H=n-1, l=N=0"
        ),
        "scope": (
            "excludes every statistic depending only on a legal Dyck representative; "
            "does not exclude statistics defined directly on the original balanced word"
        ),
        "rows": rows,
    }


def build_analysis() -> dict:
    exhaustive = [verify_order(n) for n in range(EXHAUSTIVE_MAX_ORDER + 1)]
    family = family_certificate()
    phase = phase_obstruction_certificate()
    summary = {
        "exhaustive_order_interval": [0, EXHAUSTIVE_MAX_ORDER],
        "nonempty_dyck_words_checked": sum(row["dyck_words_checked"]
                                           for row in exhaustive if row["order"] > 0),
        "empty_dyck_word_checked": True,
        "direct_recursive_statistic_checks": sum(
            row["direct_recursive_statistic_checks"] for row in exhaustive),
        "peak_valley_identity_checks": sum(row["peak_valley_identity_checks"]
                                           for row in exhaustive),
        "joint_polynomials_matched": len(exhaustive),
        "joint_polynomial_terms_checked": sum(row["joint_polynomial_term_count"]
                                               for row in exhaustive),
        "family_order_interval": [FAMILY_MIN_ORDER, FORMULA_MAX_ORDER],
        "family_orders_checked": family["area_major_orders_checked"],
        "family_words_checked": family["area_major_words_checked"],
        "area_height_family_order_interval": [AREA_FAMILY_MIN_ORDER,
                                              FORMULA_MAX_ORDER],
        "area_height_family_orders_checked": family["area_height_orders_checked"],
        "area_height_family_words_checked": family["area_height_words_checked"],
        "height_family_order_interval": [HEIGHT_FAMILY_MIN_ORDER,
                                         FORMULA_MAX_ORDER],
        "height_family_orders_checked": family["height_orders_checked"],
        "height_family_words_checked": family["height_words_checked"],
        "phase_obstruction_order_interval": [2, FORMULA_MAX_ORDER],
        "phase_obstruction_orders_checked": phase["orders_checked"],
        "target_file_read": False,
        "natural_area_partner_constructed": False,
        "original_problem_solved": False,
    }
    return {
        "metadata": {
            "round": 161,
            "section": 167,
            "module": "src/typeb/transport/astb_first_return_peak_recursion.py",
            "witness": "见证/运输/astb-first-return-peak-recursion.json",
            "target_file_read": False,
            "solver_used": False,
            "natural_area_partner_constructed": False,
            "original_problem_solved": False,
            "literature_status": (
                "major/des and sumpeaks/npea first-return recursions are literature "
                "reproduction; no external first-discovery claim"
            ),
            "literature_reference": (
                "Cheng--Elizalde--Kasraoui--Sagan, Inversion polynomials for "
                "321-avoiding permutations, arXiv:1112.6014, sections 4 and 6"
            ),
        },
        "definitions": {
            "first_return": "d=1u0v, k=|u|/2+1",
            "statistics": (
                "alpha=ordinary Dyck area; p=number of 10 peaks; "
                "M=sum of one-based 10 positions; H=sum_peaks(height-1); "
                "l=number of 01 valleys; N=sum of one-based 01 positions"
            ),
            "recursions": (
                "alpha=alpha_u+alpha_v+k-1; p=p_u+p_v+[k=1]; "
                "M=M_u+p_u+M_v+2*k*p_v+[k=1]; H=H_u+H_v+p_u"
            ),
            "valley_identities": "for nonempty d: l=p-1 and N=M-n",
            "joint_generating_function": (
                "F_n(q,t,z,y)=sum_(d in D_n)q^alpha(d)t^M(d)z^p(d)y^H(d); "
                "F_0=1 and F_n=sum_(k=1)^n q^(k-1)(tz)^[k=1] "
                "F_(k-1)(q,t,tzy,y)F_(n-k)(q,t,t^(2k)z,y)"
            ),
        },
        "exhaustive_orders": exhaustive,
        "family_certificate": family,
        "phase_obstruction": phase,
        "examples": {
            "fourth_order_area_major_height": verify_family_order(4),
            "fifth_order_area_separation_with_p_M_H_fixed": verify_area_family_order(5),
            "sixth_order_peak_height_separation": verify_height_family_order(6),
        },
        "summary": summary,
        "evidence_boundary": {
            "arbitrary_order_proved": [
                "The first-return recursions for alpha,p,M,H and for l,N hold for every Dyck word.",
                "Every nonempty Dyck word of semilength n satisfies l=p-1 and N=M-n, so valley count and valley-position major are redundant.",
                "The four-variable joint generating function satisfies the displayed first-return recurrence with the stated variable specializations.",
                "For every n>=4, the explicit A,B,C,D families give the stated closed formulas; B,C share p,M but have different area, while C,D share area,p,H but have different M.",
                "For every n>=5, the two explicit area-family words share p,M,H but have areas four and three respectively.",
                "For every n>=6, the two explicit height-family words share area,p,M but have H=5 and H=3 respectively.",
                "For every n>=2, the zero and full original endpoints have legal Dyck representative 1^n0^n; every representative-only statistic is rotation invariant and cannot give their distinct required second exponents n^2 and 0.",
            ],
            "finite_computation_only": [
                "Direct enumeration, recursive statistics, valley identities, and four-variable polynomial comparison cover orders zero through eight only.",
                "The area/major/height separation formulas are computationally replayed through order fifty; this does not replace their arbitrary-order prefix proof.",
                "The common-representative endpoint certificate is computationally replayed for orders two through fifty; the general obstruction is proved directly.",
            ],
            "not_claimed": [
                "The major/des and sumpeaks/npea recursions are literature reproduction, not external first discoveries.",
                "The joint four-variable formula and separation families do not construct a natural integer area partner.",
                "The phase obstruction excludes only statistics of a legal Dyck representative, not direct statistics on the original balanced word or original Type B path.",
                "No arbitrary linear combination of alpha,p,M,H is selected or fitted, and no saved target polynomial is read.",
                "No actual individual second exponent, arbitrary-order saved target, complete target decomposition, or original problem solution is claimed.",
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
    print(json.dumps({"status": "ok", "round": 161,
                      "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                      "summary": result["summary"]},
                     ensure_ascii=False, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
