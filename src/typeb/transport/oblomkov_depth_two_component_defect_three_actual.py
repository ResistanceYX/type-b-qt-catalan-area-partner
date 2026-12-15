"""Round 251: arbitrary-order actual closure at component defect three.

The fourteen explicit source orbits of round 250 receive an exact residual
formula at j=m-3.  Five grouped geometric sums telescope in the inner mark.
The algebraic a=0 extension is only a proof device: it is not a nested-cycle
record.  At a=0 every residual is zero, so the base is the proved source
polynomial.  Consequently the actual slice and its adjacent-a shift are
arbitrary-order theorems.  General fixed marks, defect four and above, global
vanishing, and the common target value remain open.  No saved target or solver
is used to construct the actual polynomials.
"""
from __future__ import annotations

import argparse
import collections
import hashlib
import json
from pathlib import Path
import sys

from .oblomkov_depth_two_component_defect_three import (
    PRIMITIVE_4,
    VerificationError,
    add_term,
    canonical_bytes,
    clean_counter,
    closed_defect_polynomial,
    closed_slice,
    components,
    convolve,
    json_position,
    nested_certificate,
    q_integer,
    raw_source_defect_polynomial,
    require,
    shifted,
    source_orbits,
    sparse,
    statistics,
)

ROOT = Path(__file__).resolve().parents[3]
DEFAULT_WITNESS = ROOT / "见证" / "运输" / "oblomkov-depth-two-component-defect-three-actual.json"
ROUND = 251
SECTION = 257
ALGEBRA_ORDERS = tuple(range(2, 33))       # n=m-3, hence m=5..35
DETAILED_ORDERS = tuple(range(2, 11))      # fifty-four fully displayed cells
ACTUAL_ORDERS = tuple(range(5, 13))        # real nested images, m=5..12
RESIDUAL_ORDERS = tuple(range(5, 19))      # residual-table digest, m=5..18
GROUPS = ("X", "Y", "Z", "U", "V")
PRIMITIVE_WEIGHT = dict(zip(PRIMITIVE_4, (3, 3, 3, 3, 2)))


def orbit_residual(family: str, position, n: int, a: int) -> int:
    """Exact round-251 residual table, algebraically extended to a=0."""
    require(type(n) is int and n >= 2 and type(a) is int and 0 <= a < n,
            (family, position, n, a))

    def marked(value: int) -> int:
        return int(value <= a)

    if family == "star":
        return 3 * a
    if family == "single_1100":
        return 2 * a - marked(position)
    if family == "single_110100":
        return a - 2 * marked(position)
    if family == "single_111000":
        return a - 3 * marked(position)
    if family == "double_1100":
        p, q = position
        return a - marked(q) - marked(p) * int(q < n)
    if family.startswith("single_") and family[7:] in PRIMITIVE_WEIGHT:
        return -PRIMITIVE_WEIGHT[family[7:]] * marked(position)
    if family == "mixed_110100_1100":
        u, v = position
        return (-2 * marked(u) - marked(v)
                + 2 * int(v == n) * marked(u)
                + 2 * int(u == n) * marked(v))
    if family in ("ordered_1100_111000", "ordered_111000_1100"):
        p, q = position
        first, second = ((1, 2) if family == "ordered_1100_111000" else (2, 1))
        return (-first * marked(p) - second * marked(q)
                + int(q == n) * marked(p))
    require(family == "triple_1100", family)
    p, q, r = position
    return (-marked(p) - marked(q) - marked(r)
            + int(r == n) * (marked(p) + marked(q)))


def orbit_group(family: str) -> str:
    if family in ("star", "single_1100"):
        return "X"
    if family in ("single_110100", "single_11010100", "mixed_110100_1100"):
        return "Y"
    if family in ("single_111000", "single_11011000", "single_11100100"):
        return "Z"
    if family in ("single_11101000", "single_11110000"):
        return "U"
    require(family in ("double_1100", "ordered_1100_111000",
                       "ordered_111000_1100", "triple_1100"), family)
    return "V"


def cut_blocks(n: int, a: int) -> dict[str, collections.Counter]:
    """Construct X,Y,Z,U,V only from the orbit and residual tables."""
    require(type(n) is int and n >= 2 and type(a) is int and 0 <= a < n, (n, a))
    answer = {name: collections.Counter() for name in GROUPS}
    for family, position, ell, _ in source_orbits(n + 3):
        h = ell + orbit_residual(family, position, n, a)
        require(h >= 0, (n, a, family, position, h))
        add_term(answer[orbit_group(family)], h)
    return answer


def signed_difference(left: collections.Counter, right: collections.Counter) -> collections.Counter:
    answer = collections.Counter(left)
    answer.subtract(right)
    return clean_counter(answer)


def total_polynomial(blocks: dict[str, collections.Counter]) -> collections.Counter:
    require(tuple(blocks) == GROUPS, tuple(blocks))
    answer = collections.Counter()
    for name in GROUPS:
        answer.update(blocks[name])
    return clean_counter(answer)


def multiply(*polynomials: collections.Counter) -> collections.Counter:
    answer = collections.Counter({0: 1})
    for polynomial in polynomials:
        answer = convolve(answer, polynomial)
    return answer


def negate(polynomial: collections.Counter) -> collections.Counter:
    return collections.Counter({key: -value for key, value in polynomial.items() if value})


def combine(*polynomials: collections.Counter) -> collections.Counter:
    """Signed addition; Counter's '+' operator would discard negative terms."""
    answer = collections.Counter()
    for polynomial in polynomials:
        answer.update(polynomial)
    return clean_counter(answer)


def telescope_quotients(n: int, a: int) -> dict[str, collections.Counter]:
    """Q with block(n,a+1)-block(n,a)=(q-1)Q, for 0<=a<n-1."""
    require(type(n) is int and n >= 2 and type(a) is int and 0 <= a < n - 1,
            (n, a))
    X = shifted(multiply(q_integer(2), q_integer(n + 3)), 2 * a)
    Y = combine(
        shifted(q_integer(3), 2 * n + a),
        negate(shifted(multiply(q_integer(2), q_integer(n)), 2 * a)),
    )
    cube = multiply(q_integer(2), q_integer(2), q_integer(2))
    Z = combine(
        shifted(q_integer(a), n + a),
        shifted(q_integer(n - a), n + 2 * a + 4),
        negate(shifted(cube, n + 2 * a)),
    )
    U = negate(shifted(collections.Counter({0: 1, 1: 1, 2: 2, 3: 1}), 2 * n + a))
    V = combine(
        negate(shifted(q_integer(a), n + a)),
        shifted(q_integer(2), n + 2 * a + 1),
        negate(shifted(q_integer(n - a - 2), n + 2 * a + 4)),
    )
    answer = {"X": X, "Y": Y, "Z": Z, "U": clean_counter(U), "V": V}
    require(combine(*answer.values()) == {},
            (n, a, "five telescope quotients must sum to zero"))
    return answer


def divide_by_q_minus_one(polynomial: collections.Counter) -> collections.Counter:
    """Exact synthetic division, including signed intermediate polynomials."""
    polynomial = clean_counter(polynomial)
    if not polynomial:
        return collections.Counter()
    answer = collections.Counter()
    previous = 0
    for exponent in range(min(polynomial), max(polynomial) + 2):
        current = previous - polynomial.get(exponent, 0)
        if current:
            answer[exponent] = current
        previous = current
    require(previous == 0, ("not divisible by q-1", sparse(polynomial)))
    return clean_counter(answer)


def closed_polynomial(n: int) -> collections.Counter:
    require(type(n) is int and n >= 2, n)
    return closed_defect_polynomial(n + 3)


def algebra_order_replay(n: int) -> tuple[dict, list[dict]]:
    """One n-row; every cell is constructed before comparison with K_(n+3)."""
    require(type(n) is int and n >= 2, n)
    closed = closed_polynomial(n)
    raw_source = raw_source_defect_polynomial(n + 3)
    require(raw_source == closed, (n, "round-250 source base"))
    current = cut_blocks(n, 0)
    digest = hashlib.sha256()
    examples = []
    term_count = sum(closed.values())
    for a in range(n):
        polynomial = total_polynomial(current)
        require(polynomial == closed, (n, a, "actual cut polynomial"))
        if a == 0:
            require(polynomial == raw_source, (n, "algebraic zero-mark base"))
        following = None
        quotients = None
        if a < n - 1:
            following = cut_blocks(n, a + 1)
            quotients = telescope_quotients(n, a)
            for name in GROUPS:
                difference = signed_difference(following[name], current[name])
                require(divide_by_q_minus_one(difference) == quotients[name],
                        (n, a, name, "group telescope"))
            require(total_polynomial(following) == polynomial,
                    (n, a, "summed telescope"))
        cell = {
            "n": n, "m": n + 3, "a": a,
            "algebraic_extension_only": a == 0,
            "term_count": term_count,
            "block_polynomials": {name: sparse(current[name]) for name in GROUPS},
            "cut_polynomial": sparse(polynomial),
            "matches_source_base": a == 0,
            "matches_closed_defect_polynomial": True,
            "next_difference_quotients": (
                {name: sparse(quotients[name]) for name in GROUPS}
                if quotients is not None else None),
            "five_quotients_sum_to_zero": True if quotients is not None else None,
        }
        digest.update(canonical_bytes(cell))
        if n in DETAILED_ORDERS:
            examples.append(cell)
        if following is not None:
            current = following
    row = {
        "n": n, "m": n + 3, "cells": n, "telescope_cells": n - 1,
        "records_per_cell": term_count,
        "orbit_evaluations": n * term_count,
        "all_cells_match_closed_polynomial": True,
        "all_grouped_telescopes_pass": True,
        "a_zero_is_source_base_not_nested_record": True,
        "cells_sha256": digest.hexdigest(),
    }
    return row, examples


def algebra_replay() -> tuple[list[dict], list[dict], str]:
    rows = []
    examples = []
    digest = hashlib.sha256()
    for n in ALGEBRA_ORDERS:
        row, new_examples = algebra_order_replay(n)
        rows.append(row)
        examples.extend(new_examples)
        digest.update(canonical_bytes(row))
    return rows, examples, digest.hexdigest()


def actual_certificate(m: int, a: int) -> dict:
    """Real nested images cross-check the arbitrary-order residual formula."""
    n = m - 3
    require(type(m) is int and m >= 5 and type(a) is int and 1 <= a < n, (m, a))
    C = m * (m - 1) // 2
    base = C + n
    source = collections.Counter()
    actual = collections.Counter()
    cut = collections.Counter()
    predicted_cut = cut_blocks(n, a)
    records = []
    for family, position, ell, D in source_orbits(m):
        row = nested_certificate(D, n, a)
        predicted = orbit_residual(family, position, n, a)
        require(row["residual"] == predicted,
                (m, a, family, position, row["residual"], predicted))
        h = ell + predicted
        target = base + a - ell
        require((row["D_U"], row["target_exponent"], row["image_U"]) ==
                (C - ell, target, base + a - h),
                (m, a, family, position, row, ell, h))
        add_term(source, target)
        add_term(actual, row["image_U"])
        add_term(cut, h)
        records.append({
            "family": family, "position": json_position(position),
            **{key: row[key] for key in
               ("D", "j", "a", "y", "D_U", "target_exponent", "image_U",
                "D_L", "D_R", "H", "residual")},
            "predicted_residual": predicted,
            "source_defect": ell, "cut_defect": h,
        })
    closed = closed_slice(m, a)
    require(source == actual == closed, (m, a, "real nested actual equality"))
    require(cut == total_polynomial(predicted_cut) == closed_polynomial(n),
            (m, a, "real and tabulated cut polynomials"))
    return {
        "m": m, "n": n, "j": n, "a": a, "base": base,
        "records": records,
        "source_polynomial": sparse(source),
        "actual_polynomial": sparse(actual),
        "closed_polynomial": sparse(closed),
        "cut_defect_polynomial": sparse(cut),
        "block_polynomials": {name: sparse(predicted_cut[name]) for name in GROUPS},
        "signed_defect": [],
        "replay_role": "finite cross-check of an arbitrary-order theorem",
        "arbitrary_order_proof_depends_on_this_replay": False,
    }


def actual_shift_replay(replay: list[dict]) -> list[dict]:
    groups = {(row["m"], row["a"]): row for row in replay}
    answer = []
    for m in ACTUAL_ORDERS:
        n = m - 3
        for a in range(1, n - 1):
            left = groups[m, a]
            right = groups[m, a + 1]
            for kind in ("source", "actual", "closed"):
                first = collections.Counter(dict(left[kind + "_polynomial"]))
                second = collections.Counter(dict(right[kind + "_polynomial"]))
                require(shifted(first, 1) == second, (m, a, kind, "actual a-shift"))
            require(left["cut_defect_polynomial"] == right["cut_defect_polynomial"],
                    (m, a, "cut histogram"))
            answer.append({
                "m": m, "n": n, "a": a, "next_a": a + 1,
                "source_shift": True, "actual_shift": True, "closed_shift": True,
                "cut_histogram_unchanged": True,
                "finite_replay_of_proved_shift": True,
            })
    return answer


def residual_formula_replay() -> dict:
    """Digest real coordinate residuals beyond the full-image replay orders."""
    digest = hashlib.sha256()
    groups = records = 0
    for m in RESIDUAL_ORDERS:
        n = m - 3
        for a in range(1, n):
            groups += 1
            for family, position, ell, D in source_orbits(m):
                row = nested_certificate(D, n, a)
                predicted = orbit_residual(family, position, n, a)
                require(row["residual"] == predicted,
                        (m, a, family, position, row, predicted))
                compact = {
                    "m": m, "a": a, "family": family,
                    "position": json_position(position), "D": D,
                    "D_L": row["D_L"], "D_R": row["D_R"], "H": row["H"],
                    "actual_residual": row["residual"],
                    "predicted_residual": predicted,
                    "cut_defect": ell + predicted,
                }
                digest.update(canonical_bytes(compact))
                records += 1
    return {
        "orders": list(RESIDUAL_ORDERS), "groups": groups, "records": records,
        "all_real_coordinate_residuals_match_table": True,
        "records_sha256": digest.hexdigest(),
        "finite_replay_is_not_the_arbitrary_order_proof": True,
    }


def build_analysis() -> dict:
    algebra, examples, algebra_digest = algebra_replay()
    actual = [actual_certificate(m, a)
              for m in ACTUAL_ORDERS for a in range(1, m - 3)]
    shifts = actual_shift_replay(actual)
    residual = residual_formula_replay()
    summary = {
        "algebra_orders_n": [min(ALGEBRA_ORDERS), max(ALGEBRA_ORDERS)],
        "algebra_orders_m": [min(ALGEBRA_ORDERS) + 3, max(ALGEBRA_ORDERS) + 3],
        "algebra_cells": sum(row["cells"] for row in algebra),
        "grouped_telescope_cells": sum(row["telescope_cells"] for row in algebra),
        "algebra_orbit_evaluations": sum(row["orbit_evaluations"] for row in algebra),
        "detailed_algebra_cells": len(examples),
        "all_algebraic_bases_and_telescopes_pass": True,
        "finite_actual_orders": [min(ACTUAL_ORDERS), max(ACTUAL_ORDERS)],
        "finite_actual_groups": len(actual),
        "finite_actual_records": sum(len(row["records"]) for row in actual),
        "finite_actual_shift_cells": len(shifts),
        "residual_digest_records": residual["records"],
        "arbitrary_order_residual_table_proved": True,
        "arbitrary_order_actual_vanishing_proved": True,
        "arbitrary_order_actual_a_shift_proved": True,
        "algebraic_zero_mark_is_not_nested_record": True,
        "general_delta_stratified_vanishing_proved": False,
        "general_fixed_numeric_mark_vanishing_proved": False,
        "general_fixed_middle_word_vanishing_proved": False,
        "general_component_defect_vanishing_proved": False,
        "component_defect_four_or_above_proved": False,
        "global_vanishing_proved": False,
        "common_target_value_proved": False,
        "original_problem_solved": False,
    }
    raw = {
        "round": ROUND,
        "section": SECTION,
        "parameters": {
            "algebra_orders_n": list(ALGEBRA_ORDERS),
            "detailed_algebra_orders_n": list(DETAILED_ORDERS),
            "actual_orders_m": list(ACTUAL_ORDERS),
            "residual_digest_orders_m": list(RESIDUAL_ORDERS),
            "groups": list(GROUPS),
        },
        "exact_formula": {
            "domain": "m=n+3>=5; actual marks 1<=a<n; algebraic extension 0<=a<n",
            "cut_defect": "h=binomial(m,2)-U(D)+r(D,m-3,a)",
            "residual_table": {
                "star": "3a",
                "single_1100_at_t": "2a-1_(t<=a)",
                "single_110100_at_s": "a-2*1_(s<=a)",
                "single_111000_at_s": "a-3*1_(s<=a)",
                "double_1100_at_p_q": "a-1_(q<=a)-1_(p<=a)*1_(q<n)",
                "primitive_E0_E1_E2_E3_at_s": "-3*1_(s<=a)",
                "primitive_E4_at_s": "-2*1_(s<=a)",
                "mixed_A_u_C_v": ("-2*1_(u<=a)-1_(v<=a)+2*1_(v=n)*1_(u<=a)"
                                   "+2*1_(u=n)*1_(v<=a)"),
                "ordered_C_p_B_q": "-1_(p<=a)-2*1_(q<=a)+1_(q=n)*1_(p<=a)",
                "ordered_B_p_C_q": "-2*1_(p<=a)-1_(q<=a)+1_(q=n)*1_(p<=a)",
                "triple_C_p_q_r": ("-1_(p<=a)-1_(q<=a)-1_(r<=a)"
                                    "+1_(r=n)*(1_(p<=a)+1_(q<=a))"),
            },
            "algebraic_zero_extension": ("the displayed formulas extend to a=0; every indicator is zero, "
                                          "so H_(n,0)=sum_D q^ell=K_(n+3); no Psi^(2)(D,n,0) is asserted"),
            "block_groups": {
                "X": "star + single_1100",
                "Y": "single_110100 + single_11010100 + mixed_110100_1100",
                "Z": "single_111000 + single_11011000 + single_11100100",
                "U": "single_11101000 + single_11110000",
                "V": "double_1100 + both ordered_1100_111000 families + triple_1100",
            },
            "telescope_convention": "Delta F=F_(n,a+1)-F_(n,a)=(q-1)Q_F; [0]_q=0",
            "telescope_quotients": {
                "X": "q^(2a)(1+q)[n+3]_q",
                "Y": "q^(2n+a)[3]_q-q^(2a)(1+q)[n]_q",
                "Z": "q^(n+a)[a]_q+q^(n+2a+4)[n-a]_q-q^(n+2a)(1+q)^3",
                "U": "-q^(2n+a)(1+q+2q^2+q^3)",
                "V": ("-q^(n+a)[a]_q+q^(n+2a+1)(1+q)"
                       "-q^(n+2a+4)[n-a-2]_q"),
            },
            "telescope_sum": "Q_X+Q_Y+Q_Z+Q_U+Q_V=0 for 0<=a<n-1",
            "closed_polynomial": ("H_(n,a)=K_(n+3)(q)={n+4 choose 3}_q"
                                   "+q^(n+2){n+3 choose 2}_q-q^(3n+3)(1+q)"),
            "actual_slice": ("T_(m,m-3,a)=V_(m,m-3,a)=x^(binomial(m,2)+m-3+a)"
                              "K_m(x^(-1)) for every m>=5 and 1<=a<m-3"),
            "actual_shift": "V_(m,m-3,a+1)=x V_(m,m-3,a) for 1<=a<m-4",
            "term_count": "K_m(1)=m(m-1)(m+4)/6-2",
            "general_fixed_numeric_mark_vanishing_proved": False,
            "general_fixed_middle_word_vanishing_proved": False,
            "global_vanishing_proved": False,
            "common_target_value_proved": False,
        },
        "algebra_replay": algebra,
        "algebra_examples": examples,
        "algebra_rows_sha256": algebra_digest,
        "finite_actual_replay": actual,
        "finite_actual_a_shift_replay": shifts,
        "residual_formula_replay": residual,
        "verification_summary": summary,
        "scope_boundary": (
            "Arbitrary-order closure is proved for the real actual slice at j=m-3 and "
            "component defect three, together with its adjacent-a aggregate shift. The "
            "proof uses the exact fourteen-orbit residual table, five grouped telescopes, "
            "and the algebraic a=0 source base; a=0 is not a nested-cycle record. Real "
            "nested images and all finite algebra cells are cross-checks, not the proof "
            "premise. This does not prove general fixed-(j,a) or fixed-(j,a,S) vanishing, "
            "general Delta-U stratified lifting, component defect four or above, global "
            "vanishing, P_m=Q_(m,1)+Q_(m,2), candidates 234.A-B, the arbitrary-k kernel, "
            "the four-branch recurrence, general marginals, a natural area partner, or "
            "the original problem. Round 250 and earlier witnesses are unchanged. No "
            "package, upload, full-repository test run, or round 252 is claimed."
        ),
    }
    return json.loads(canonical_bytes(raw))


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
    args = parser.parse_args(argv)
    require(not (args.write and args.verify), "choose only one of --write/--verify")
    result = build_analysis()
    if args.write:
        write_new(result)
    elif args.verify:
        verify_witness()
    sys.stdout.buffer.write(canonical_bytes(result))


if __name__ == "__main__":
    main()
