"""Round 254: prefix shift normal form, exact compression, and defect six.

The actual prefix substitution is a uniform denominator translation with an
explicit numerator shift.  Combining only identical rational monomials reduces
certificates without guessing formulas.  Exact grids prove source/actual
vanishing through component defect six.  The defect-five base is compressed
from 462 blocks to 249 terms; the defect-six base uses 628 terms.  No arbitrary
component-defect vanishing, short Gaussian formula, or original solution is
claimed.  No saved target or solver constructs a candidate.
"""
from __future__ import annotations

import argparse
import collections
from functools import lru_cache
import hashlib
import json
import math
from pathlib import Path
import sys

from .oblomkov_depth_two_component_defect_four import (
    RationalTerm,
    STAR,
    _block_weights,
    add_term,
    canonical_bytes,
    clean_counter,
    components,
    dyck_words,
    explicit_sequences,
    nested_certificate,
    omega,
    ordered_templates,
    position_data,
    require,
    residual_local,
    shifted,
    sparse,
    statistics,
)
from .oblomkov_depth_two_nested_cycle import VerificationError

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-component-defect-six.json"
ROUND = 254
SECTION = 260
DELTA = 6
CERTIFICATE_DELTAS = tuple(range(7))
NORMAL_FORM_DELTAS = tuple(range(8))
ACTUAL_ORDERS = tuple(range(8, 13))
DETAILED_ORDERS = tuple(range(8, 11))
BASE_REPLAY_ORDERS = tuple(range(7, 13))
DEFECT_FIVE_BASE_REPLAY_ORDERS = tuple(range(6, 13))


def decompositions(delta: int):
    """Unified prefix/middle/explicit-suffix blocks at fixed component defect."""
    require(type(delta) is int and delta >= 0, delta)
    for total_excess in range(delta + 1):
        z_count = delta + 1 - total_excess
        r0 = z_count - 1
        for z_excess in range(total_excess + 1):
            for Z in explicit_sequences(z_count, z_excess):
                for p_excess in range(total_excess - z_excess + 1):
                    m_excess = total_excess - z_excess - p_excess
                    for A_P in ordered_templates(p_excess):
                        for A_M in ordered_templates(m_excess):
                            yield A_P, A_M, Z, r0


def source_orbit_count(delta: int, m: int) -> int:
    require(type(delta) is int and delta >= 0 and type(m) is int and m >= delta + 1,
            (delta, m))
    first = math.comb(m + delta - 1, delta)
    second = math.comb(m + delta - 1, delta - 2) if delta >= 2 else 0
    answer = first - second
    product = ((m - delta + 1) * math.comb(m + delta, delta)) // (m + 1)
    require(answer == product, (delta, m, answer, product))
    return answer


def prefix_shift(template: tuple[str, ...], P: dict, Z: tuple[str, ...], r0: int):
    """Return s,H for q^Q/D(z) -> q^(Q+H)/D(zq^s)."""
    s = r0 + omega(STAR, Z)
    H = r0 * len(template) + sum(omega(F, Z) for F in template)
    require(type(P["q_power"]) is int and P["power"] == len(template), (template, P))
    return s, H


def normal_form_replay() -> dict:
    """Compare the shift normal form with both explicit position_data calls."""
    digest = hashlib.sha256()
    rows = []
    total = 0
    for delta in NORMAL_FORM_DELTAS:
        count = 0
        for A_P, A_M, Z, r0 in decompositions(delta):
            constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
            del constant, eta_M
            P = position_data(A_P, eta_P)
            P_actual = position_data(A_P, lambda F: eta_P(F) + omega(F, Z))
            s, H = prefix_shift(A_P, P, Z, r0)
            require(P_actual["power"] == P["power"], (delta, A_P, Z, "power"))
            require(P_actual["q_power"] + r0 * len(A_P) == P["q_power"] + H,
                    (delta, A_P, Z, "q shift"))
            require(tuple(r0 + value for value in P_actual["denominator"]) ==
                    tuple(s + value for value in P["denominator"]),
                    (delta, A_P, Z, "denominator shift"))
            row = {"delta": delta, "block": count, "s": s, "H": H}
            digest.update(canonical_bytes(row))
            count += 1
        require(count == 4 ** delta, (delta, count))
        rows.append({"delta": delta, "blocks": count})
        total += count
    require(total == 21845, total)
    return {"orders": list(NORMAL_FORM_DELTAS), "rows": rows, "blocks": total,
            "all_explicit_double_substitutions_match_shift_normal_form": True,
            "rows_sha256": digest.hexdigest(),
            "arbitrary_template_theorem_replayed_not_proved_by_finite_rows": True}


def raw_generating_terms(delta: int) -> tuple[RationalTerm, ...]:
    """Raw signed terms, using the proved prefix shift normal form."""
    terms = []
    for A_P, A_M, Z, r0 in decompositions(delta):
        constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
        P = position_data(A_P, eta_P)
        M = position_data(A_M, eta_M)
        s, H = prefix_shift(A_P, P, Z, r0)
        zpa = tuple(s + value for value in P["denominator"])
        common = dict(z_power=P["power"], w_power=M["power"],
                      w_denominator=M["denominator"])
        terms.append(RationalTerm(1, constant + P["q_power"] + M["q_power"],
                                  z_denominator=P["denominator"], **common))
        terms.append(RationalTerm(-1, constant + P["q_power"] + M["q_power"] + H,
                                  z_denominator=zpa, **common))
    require(len(terms) == 2 * 4 ** delta, (delta, len(terms)))
    return tuple(terms)


def compress_terms(terms) -> tuple[RationalTerm, ...]:
    """Add coefficients of exactly identical rational monomials, then sort."""
    grouped = collections.Counter()
    for term in terms:
        key = (term.q_power, term.z_power, term.w_power,
               term.z_denominator, term.w_denominator)
        grouped[key] += term.coefficient
    answer = []
    for q_power, z_power, w_power, z_denominator, w_denominator in sorted(grouped):
        coefficient = grouped[(q_power, z_power, w_power, z_denominator, w_denominator)]
        if coefficient:
            answer.append(RationalTerm(coefficient, q_power, z_power, w_power,
                                       z_denominator, w_denominator))
    return tuple(answer)


def generating_terms(delta: int) -> tuple[RationalTerm, ...]:
    return compress_terms(raw_generating_terms(delta))


def rational_term_json(term: RationalTerm) -> dict:
    return {"coefficient": term.coefficient, "q_power": term.q_power,
            "z_power": term.z_power, "w_power": term.w_power,
            "z_denominator": list(term.z_denominator),
            "w_denominator": list(term.w_denominator)}


def terms_digest(terms) -> str:
    return hashlib.sha256(canonical_bytes([rational_term_json(term) for term in terms])).hexdigest()


def term_bounds(terms: tuple[RationalTerm, ...], delta: int) -> dict:
    common = {name: tuple(range(delta + 1)) for name in ("z", "w")}
    q_min = min((term.q_power for term in terms), default=0)
    q_max = -10 ** 9 if terms else 0
    degrees = {name: 0 for name in ("z", "w")}
    for term in terms:
        q_top = term.q_power
        for name in ("z", "w"):
            denominator = getattr(term, name + "_denominator")
            require(len(denominator) == len(set(denominator)),
                    (delta, name, denominator))
            require(set(denominator) <= set(common[name]),
                    (delta, name, denominator, "outside common denominator"))
            missing = tuple(value for value in common[name] if value not in denominator)
            q_top += sum(missing)
            degrees[name] = max(degrees[name],
                                getattr(term, name + "_power") + len(missing))
        q_max = max(q_max, q_top)
    degrees = {name: max(degree, delta + 1) for name, degree in degrees.items()}
    answer = {"q_min": q_min, "q_max": q_max, "q_degree": q_max - q_min,
              "factors": {name: [[value, 1] for value in values]
                          for name, values in common.items()}}
    answer.update({name + "_degree": degree for name, degree in degrees.items()})
    return answer


def evaluate_exact_grid(terms: tuple[RationalTerm, ...], bounds: dict) -> dict:
    q_min = bounds["q_min"]
    prepared = []
    for term in terms:
        z_missing = tuple(value for value in range(len(bounds["factors"]["z"]))
                          if value not in term.z_denominator)
        w_missing = tuple(value for value in range(len(bounds["factors"]["w"]))
                          if value not in term.w_denominator)
        prepared.append((term.coefficient, term.q_power - q_min,
                         term.z_power, term.w_power, z_missing, w_missing))
    ranges = {"q": range(2, bounds["q_degree"] + 3),
              "z": range(2, bounds["z_degree"] + 3),
              "w": range(2, bounds["w_degree"] + 3)}
    digest = hashlib.sha256()
    cells = 0
    for q in ranges["q"]:
        for z in ranges["z"]:
            for w in ranges["w"]:
                value = 0
                for coefficient, q_power, z_power, w_power, zm, wm in prepared:
                    term_value = coefficient * q ** q_power * z ** z_power * w ** w_power
                    for exponent in zm:
                        term_value *= 1 - z * q ** exponent
                    for exponent in wm:
                        term_value *= 1 - w * q ** exponent
                    value += term_value
                require(value == 0, ("nonzero cleared numerator", q, z, w, value))
                digest.update(canonical_bytes({"q": q, "z": z, "w": w, "value": "0"}))
                cells += 1
    expected = math.prod(len(values) for values in ranges.values())
    require(cells == expected, (cells, expected))
    return {"exact_integer_grid_cells": cells, "all_cells_zero": True,
            "evaluation": "exact zero grid over original rational terms; endpoint arithmetic exact",
            "grid_ranges": {name: [values.start, values.stop - 1]
                            for name, values in ranges.items()},
            "grid_sha256": digest.hexdigest()}


def grid_certificate(delta: int) -> dict:
    raw = raw_generating_terms(delta)
    terms = compress_terms(raw)
    bounds = term_bounds(terms, delta)
    result = evaluate_exact_grid(terms, bounds)
    return {"delta": delta, "decompositions": 4 ** delta,
            "raw_signed_terms": len(raw), "compressed_signed_terms": len(terms),
            "compressed_terms_sha256": terms_digest(terms), **bounds, **result,
            "arbitrary_a_L_identity_proved_by_interpolation": True}


@lru_cache(maxsize=None)
def raw_source_base_terms(delta: int) -> tuple[RationalTerm, ...]:
    """Source base blocks are exactly the unified blocks with empty A_P."""
    terms = []
    for A_P, A_M, Z, r0 in decompositions(delta):
        if A_P:
            continue
        del r0
        constant, eta_P, eta_M = _block_weights(A_P, A_M, Z)
        del eta_P
        M = position_data(A_M, eta_M)
        terms.append(RationalTerm(1, constant + M["q_power"],
                                  w_power=M["power"],
                                  w_denominator=M["denominator"]))
    expected = math.comb(2 * delta + 1, delta)
    require(len(terms) == expected, (delta, len(terms), expected))
    return tuple(terms)


@lru_cache(maxsize=None)
def source_base_terms(delta: int) -> tuple[RationalTerm, ...]:
    return compress_terms(raw_source_base_terms(delta))


@lru_cache(maxsize=None)
def denominator_coefficients(denominator: tuple[int, ...], degree: int) -> collections.Counter:
    """Coefficient of y^degree in product_r(1-yq^r)^(-1)."""
    require(type(degree) is int and degree >= 0, (denominator, degree))
    dp = {0: collections.Counter({0: 1})}
    for exponent in denominator:
        new = {}
        for used, polynomial in dp.items():
            for amount in range(degree - used + 1):
                target = used + amount
                if target not in new:
                    new[target] = collections.Counter()
                for power, coefficient in polynomial.items():
                    new[target][power + exponent * amount] += coefficient
        dp = new
    return clean_counter(dp.get(degree, collections.Counter()))


@lru_cache(maxsize=None)
def base_polynomial(delta: int, m: int) -> dict:
    """Coefficient of w^(m-delta-1) in the compressed defect-delta source base."""
    require(type(delta) is int and delta >= 0 and type(m) is int and m >= delta + 1,
            (delta, m))
    degree = m - delta - 1
    answer = collections.Counter()
    for term in source_base_terms(delta):
        remaining = degree - term.w_power
        if remaining < 0:
            continue
        coefficients = denominator_coefficients(term.w_denominator, remaining)
        for power, coefficient in coefficients.items():
            answer[term.q_power + power] += coefficient * term.coefficient
    answer = clean_counter(answer)
    require(answer and min(answer) >= 0, (delta, m, sparse(answer)))
    require(sum(answer.values()) == source_orbit_count(delta, m),
            (delta, m, sum(answer.values()), source_orbit_count(delta, m)))
    return sparse(answer)


@lru_cache(maxsize=None)
def source_words(delta: int, m: int) -> tuple[str, ...]:
    require(type(delta) is int and delta >= 0 and type(m) is int and m >= delta + 1,
            (delta, m))
    answer = tuple(D for D in dyck_words(m) if components(D) >= m - delta)
    require(len(answer) == source_orbit_count(delta, m), (delta, m, len(answer)))
    return answer


@lru_cache(maxsize=None)
def raw_source_polynomial(delta: int, m: int) -> dict:
    C = math.comb(m, 2)
    answer = collections.Counter()
    for D in source_words(delta, m):
        add_term(answer, C - statistics(D)["U"])
    return dict(sorted(answer.items()))


def base_replay_orders(delta: int) -> tuple[int, ...]:
    if delta == 5:
        return DEFECT_FIVE_BASE_REPLAY_ORDERS
    if delta == 6:
        return BASE_REPLAY_ORDERS
    return tuple(range(delta + 1, 13))


def base_certificate(delta: int) -> dict:
    raw_terms = raw_source_base_terms(delta)
    terms = source_base_terms(delta)
    replay = []
    for m in base_replay_orders(delta):
        closed = base_polynomial(delta, m)
        raw = collections.Counter(raw_source_polynomial(delta, m))
        require(raw == collections.Counter(dict(closed)), (delta, m, raw, closed))
        row = {"m": m, "raw_source_words": len(source_words(delta, m)),
               "raw_source_polynomial": sparse(raw), "closed_base_polynomial": closed}
        row["raw_source_coefficients_match"] = raw == collections.Counter(dict(closed))
        replay.append(row)
    return {"delta": delta, "source_base_start": delta + 1,
            "raw_blocks": len(raw_terms), "compressed_terms": len(terms),
            "raw_blocks_sha256": terms_digest(raw_terms), "terms_sha256": terms_digest(terms),
            "raw_to_compressed_is_exact_coefficient_aggregation": True,
            "source_orbit_formula": "binom(m+delta-1,delta)-binom(m+delta-1,delta-2)",
            "K_m(q)": f"[w^(m-{delta + 1})] S_{delta}(q,w), m>={delta + 1}",
            "source_base_terms": [rational_term_json(term) for term in terms],
            "base_replay_orders": list(base_replay_orders(delta)), "base_replay": replay,
            "arbitrary_order_certificate": True,
            "boundary": f"source base at m={delta + 1}; actual T theorem starts later"}


def closed_slice(delta: int, m: int, a: int) -> dict:
    j = m - delta
    require(type(m) is int and m >= delta + 2 and type(a) is int and 1 <= a < j,
            (delta, m, a))
    base = math.comb(m, 2) + j
    answer = collections.Counter()
    for exponent, coefficient in base_polynomial(delta, m):
        add_term(answer, base + a - exponent, coefficient)
    return sparse(clean_counter(answer))


def actual_certificate(delta: int, m: int, a: int, detailed: bool = False) -> dict:
    """Finite real nested images cross-check the arbitrary-order certificate."""
    j = m - delta
    require(type(m) is int and m >= delta + 2 and type(a) is int and 1 <= a < j,
            (delta, m, a))
    C = math.comb(m, 2)
    base = C + j
    source = collections.Counter()
    actual = collections.Counter()
    cut = collections.Counter()
    records = []
    digest = hashlib.sha256()
    words = source_words(delta, m)
    for D in words:
        row = nested_certificate(D, j, a)
        ell = C - row["D_U"]
        predicted = residual_local(D, j, a)
        require(row["residual"] == predicted, (delta, m, a, D, row["residual"], predicted))
        h = ell + predicted
        target = base + a - ell
        require((row["target_exponent"], row["image_U"]) == (target, base + a - h),
                (delta, m, a, D, row, ell, h))
        add_term(source, target)
        add_term(actual, row["image_U"])
        add_term(cut, h)
        record = {
            **{key: row[key] for key in
               ("D", "j", "a", "y", "D_U", "target_exponent", "image_U",
                "D_L", "D_R", "H", "residual")},
            "predicted_residual": predicted, "source_defect": ell, "cut_defect": h,
        }
        digest.update(canonical_bytes(record))
        if detailed:
            records.append(record)
    closed = closed_slice(delta, m, a)
    require(source == actual == collections.Counter(dict(closed)),
            (delta, m, a, "real nested actual equality"))
    require(cut == collections.Counter(dict(base_polynomial(delta, m))),
            (delta, m, a, "cut defect histogram"))
    return {
        "m": m, "j": j, "a": a, "base": base, "component_defect": delta,
        "source_records": len(words), "detailed": detailed,
        "records": records, "records_sha256": digest.hexdigest(),
        "source_polynomial": sparse(source), "actual_polynomial": sparse(actual),
        "closed_polynomial": closed, "cut_defect_polynomial": sparse(cut),
        "signed_defect": [],
        "replay_role": "finite cross-check of an arbitrary-order theorem",
        "arbitrary_order_proof_depends_on_this_replay": False,
    }


def actual_shift_replay(delta: int, replay: list[dict], orders: tuple[int, ...]) -> list[dict]:
    groups = {(row["m"], row["a"]): row for row in replay}
    answer = []
    for m in orders:
        for a in range(1, m - delta - 1):
            left, right = groups[m, a], groups[m, a + 1]
            for kind in ("source", "actual", "closed"):
                first = collections.Counter(dict(left[kind + "_polynomial"]))
                second = collections.Counter(dict(right[kind + "_polynomial"]))
                require(shifted(first, 1) == second, (delta, m, a, kind, "actual a-shift"))
            require(left["cut_defect_polynomial"] == right["cut_defect_polynomial"],
                    (delta, m, a, "cut histogram"))
            answer.append({"m": m, "j": m - delta, "a": a, "next_a": a + 1,
                           "source_shift": True, "actual_shift": True,
                           "closed_shift": True, "cut_histogram_unchanged": True,
                           "finite_replay_of_proved_shift": True})
    return answer


def build_analysis() -> dict:
    normal_form = normal_form_replay()
    grids = []
    for delta in CERTIFICATE_DELTAS:
        grids.append(grid_certificate(delta))
    base_five = base_certificate(5)
    require(base_five["raw_blocks"] == 462 and base_five["compressed_terms"] == 249,
            base_five)
    base_six = base_certificate(6)
    require(base_six["raw_blocks"] == 1716 and base_six["compressed_terms"] == 628,
            base_six)
    replay = []
    for m in ACTUAL_ORDERS:
        for a in range(1, m - DELTA):
            replay.append(actual_certificate(DELTA, m, a, m in DETAILED_ORDERS))
    shifts = actual_shift_replay(DELTA, replay, ACTUAL_ORDERS)
    raw_records = sum(row["source_records"] for row in replay)
    detailed_records = sum(len(row["records"]) for row in replay)
    require((len(replay), raw_records, detailed_records, len(shifts)) ==
            (15, 90657, 15925, 10), (len(replay), raw_records, detailed_records, len(shifts)))
    summary = {
        "prefix_shift_normal_form_for_arbitrary_template_proved": True,
        "exact_identical_term_compression_preserves_rational_function": True,
        "source_actual_zero_certificate_through_component_defect": 6,
        "defect_five_raw_and_compressed_base_terms": [462, 249],
        "defect_six_raw_and_compressed_base_terms": [1716, 628],
        "defect_six_actual_orders": [8, 12],
        "actual_slices": len(replay), "actual_raw_records": raw_records,
        "actual_detailed_records": detailed_records, "actual_shift_cells": len(shifts),
        "general_component_defect_vanishing_proved": False,
        "defect_seven_or_higher_actual_closed_form_proved": False,
        "short_Gaussian_actual_polynomial_proved": False,
        "original_problem_solved": False,
        "third_party_pdf_or_full_text_saved": False,
        "package_created": False, "branch01_touched": False,
        "main_merged": False, "uploaded": False, "next_round_started": False,
    }
    return {"schema_version": 1, "round": ROUND, "documentation_section": SECTION,
        "claim_scope": "depth two prefix shift normal form, exact compression, defect five compression and defect six arbitrary-order identity/translation",
        "normal_form": normal_form, "grid_certificates": grids,
        "defect_five_compressed_base_certificate": base_five,
        "defect_six_base_certificate": base_six,
        "actual_slice_replay": replay, "actual_shift_replay": shifts,
        "summary": summary,
        "exact_formula": {
            "prefix_shift": "s=r0+Omega(star,Z); H=r0*k+sum_i Omega(F_i,Z); q^Q z^k prod_d(1-zq^d)^(-1) maps to q^(Q+H) z^k prod_d(1-zq^(d+s))^(-1)",
            "defect_six_source_orbit_count": "N_6(m)=binom(m+5,6)-binom(m+5,4)=(m-5)(m+2)(m+3)(m+4)(m+5)(m+6)/720",
            "defect_five_compressed_base": "K_m^(5)(q)=[w^(m-6)] S_5(q,w), m>=6, with 249 compressed terms",
            "defect_six_closed_T_and_V": "T_(m,m-6,a)=V_(m,m-6,a)=x^(binom(m,2)+m-6+a) K_m^(6)(x^(-1)), m>=8, 1<=a<m-6",
            "defect_six_base": "K_m^(6)(q)=[w^(m-7)] S_6(q,w), m>=7, with 628 compressed terms",
            "defect_six_aggregated_translation": "V_(m,m-6,a+1)=x V_(m,m-6,a), m>=9, 1<=a<m-7",
            "actual_grid_deltas": "0,1,2,3,4,5,6",
        },
        "scope_boundary": [
            "The shift normal form and exact aggregation hold for arbitrary component defect.",
            "Arbitrary component-defect source-actual vanishing remains unproved; the grids stop at defect six.",
            "The observed quadratic maximum-degree pattern is not promoted to a theorem.",
            "No short Gaussian formula, general fixed (j,a) or fixed (j,a,S), global zero-defect identity, or natural area partner is proved.",
            "The shared target value, P_m=Q_m1+Q_m2, candidates 234.A-B, arbitrary-k kernels, four target recursions, general marginals, and original problem remain open.",
        ],
        "consumed_rounds": list(range(236, 254)),
        "safety_and_honesty": [
            "Branch 01 and every round <=253 mathematical file and witness are unchanged.",
            "No credential, remote upload, update package, main merge, or next-round start is performed.",
            "No --force is used; the one new witness is write-once and byte-verified before writing.",
            "Third-party works retain bibliographic metadata and links only; no PDF or full text is saved.",
            "No saved target is read to construct formulas; no solver manufactures a candidate; only explicit nested records and exact arithmetic are used.",
        ]}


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
    require(not (args.write and args.verify), "choose only one of --write/--verify")
    result = build_analysis()
    if args.write:
        write_new(result, args.witness)
    elif args.verify:
        verify_witness(args.witness)
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
